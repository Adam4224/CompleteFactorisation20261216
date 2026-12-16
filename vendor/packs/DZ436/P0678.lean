-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0670
public import DZ436.P0673
public import DZ436.P0672
public import DZ436.P0645
public import DZ436.P0674
public import DZ436.P0434

@[expose] public section

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.MaskedIdentification
section







namespace DedekindZetaZeroFree.Quantitative.RawHeckeIdentification31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation
open DedekindZetaZeroFree.Quantitative.RawFixed
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

theorem pkg_bridge :
    RawFrequencyPublicBridge.Bridge D (FixedData.pkg D).U (FixedData.pkg D).P
      (FixedData.pkg D).M (FixedData.pkg D).plus (FixedData.pkg D).minus where
  raw_u := (FixedData.pkg D).U_u
  finite := (FixedData.pkg D).deletion_finite
  plus_coeff := (FixedData.pkg D).plus_mask
  minus_coeff := (FixedData.pkg D).minus_mask
  plus_nonprincipal := fun u hu => ((FixedData.pkg D).nonprincipal u hu).1
  minus_nonprincipal := fun u hu => ((FixedData.pkg D).nonprincipal u hu).2
  plus_diff := fun u hu => (FixedData.pkg D).plus_diff u (((FixedData.pkg D).nonprincipal u hu).1)
  minus_diff := fun u hu => (FixedData.pkg D).minus_diff u (((FixedData.pkg D).nonprincipal u hu).2)
  plus_series := (FixedData.pkg D).plus_eq
  minus_series := (FixedData.pkg D).minus_eq

theorem plus_eq_hecke_mul_mask (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (w : ℂ) (hw : 0 < w.re) :
    (FixedData.pkg D).plus u w =
      (RowHeckeBridge.hecke D.recipe.A (FixedData.primPlus D u)
          ((FixedData.pkg D).nonprincipal u hu).1).L w *
        Detector.finiteEulerDeletionMask F
          (RawHeckeRows.rawDeletionSet (FixedData.rawFrequency D u))
          (fun v => (FixedData.primPlus D u).character v.asIdeal) w :=
  (pkg_bridge D).plus_eq_hecke_mul_mask u hu w hw

theorem minus_eq_hecke_mul_mask (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (w : ℂ) (hw : 0 < w.re) :
    (FixedData.pkg D).minus u w =
      (RowHeckeBridge.hecke D.recipe.A (FixedData.primMinus D u)
          ((FixedData.pkg D).nonprincipal u hu).2).L w *
        Detector.finiteEulerDeletionMask F
          (RawHeckeRows.rawDeletionSet (FixedData.rawFrequency D u))
          (fun v => (FixedData.primMinus D u).character v.asIdeal) w :=
  (pkg_bridge D).minus_eq_hecke_mul_mask u hu w hw

theorem plus_conductor_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Frequency D.recipe,
      1 + (Ideal.absNorm (FixedData.primPlus D u).conductor : ℝ) ≤
        C * frequencyNorm D.recipe u :=
  (pkg_bridge D).plus_conductor_bound

theorem minus_conductor_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Frequency D.recipe,
      (Ideal.absNorm (FixedData.primMinus D u).conductor : ℝ) ≤ c * frequencyNorm D.recipe u := by
  obtain ⟨c, hc, h⟩ := DetectorDyads.actual_raw_minus_inducer_conductor_bound D.recipe
  exact ⟨c, hc, fun u => h u (FixedData.rawFrequency D u) (FixedData.rawFrequency_u D u)
    (FixedData.primMinus D u)
    ((FixedData.pkg D).minus_mask u)⟩

end

end DedekindZetaZeroFree.Quantitative.RawHeckeIdentification31

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.PrimitiveGrowth
section








namespace DedekindZetaZeroFree.Quantitative.RawPrimitiveGrowth31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

theorem euler_bound (σ0 : ℝ) (hσ0 : 1 < σ0) :
    ∃ B : ℝ, 0 < B ∧ ∀ (m : Ideal (𝓞 F)) (_ : m ≠ ⊥) (ω : RayClassCharacter F m) (s : ℂ),
      σ0 ≤ s.re → ‖Detector.idealLSeries F ω s‖ ≤ B := by
  obtain ⟨hsum, hnn, hpos, -⟩ := idealAbsoluteSum_converges F σ0 hσ0
  refine ⟨idealAbsoluteSum F σ0, hpos, fun m hm ω s hs => ?_⟩
  have hs1 : 1 < s.re := lt_of_lt_of_le hσ0 hs
  obtain ⟨hsum', hnn', -, -⟩ := idealAbsoluteSum_converges F s.re hs1
  have hterm : ∀ I : Ideal (𝓞 F),
      ‖(if I ≠ ⊥ then ω I * (Ideal.absNorm I : ℂ) ^ (-s) else 0)‖ ≤ idealAbsoluteWeight F σ0 I := by
    intro I
    by_cases hI : I = ⊥
    · simp [hI, idealAbsoluteWeight]
    · simp only [hI, ne_eq, not_false_eq_true, if_true, norm_mul, idealAbsoluteWeight]
      have hN : 0 < (Ideal.absNorm I : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hI)
      have hN1 : (1 : ℝ) ≤ Ideal.absNorm I := by
        exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hI)
      have h1 := AbelianQuotient.rayCharacter_norm_le_one F m hm ω I
      have h2 : ‖(Ideal.absNorm I : ℂ) ^ (-s)‖ = (Ideal.absNorm I : ℝ) ^ (-s.re) := by
        rw [show ((Ideal.absNorm I : ℕ) : ℂ) = (((Ideal.absNorm I : ℕ) : ℝ) : ℂ) by simp,
          Complex.norm_cpow_eq_rpow_re_of_pos hN]
        simp
      rw [h2]
      refine le_trans (b := (Ideal.absNorm I : ℝ) ^ (-σ0)) ?_ (by simp)
      calc ‖ω I‖ * (Ideal.absNorm I : ℝ) ^ (-s.re) ≤ 1 * (Ideal.absNorm I : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (Ideal.absNorm I : ℝ) ^ (-σ0) := by
            rw [one_mul]
            exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  unfold Detector.idealLSeries
  calc ‖∑' I : Ideal (𝓞 F), (if I ≠ ⊥ then ω I * (Ideal.absNorm I : ℂ) ^ (-s) else 0)‖
      ≤ ∑' I : Ideal (𝓞 F),
          ‖(if I ≠ ⊥ then ω I * (Ideal.absNorm I : ℂ) ^ (-s) else 0)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum)
    _ ≤ idealAbsoluteSum F σ0 :=
        Summable.tsum_le_tsum hterm
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum) hsum

def heckeData (hF : NumberField.IsTotallyComplex F) (ν : Detector.PrimitiveFrequencyCharacter F)
    (hν : ¬ ν.character.IsPrincipal) : NonprincipalRayHeckeData F ν.conductor ν.character :=
  nonprincipalRayHeckeData F hF ν.conductor ν.conductor_ne_zero ν.character ν.primitive hν

theorem heckeData_eq (hF : NumberField.IsTotallyComplex F)
    (ν : Detector.PrimitiveFrequencyCharacter F) (hν : ¬ ν.character.IsPrincipal)
    (s : ℂ) (hs : 1 < s.re) :
    (heckeData hF ν hν).L s = Detector.idealLSeries F ν.character s := by
  rw [← ((heckeData hF ν hν).series s hs).tsum_eq]
  unfold Detector.idealLSeries
  refine tsum_congr fun I => ?_
  by_cases h : I = ⊥
  · subst h
    simp [(ν.character.eq_zero_iff' ⊥).mpr (Or.inl rfl)]
  · simp [h]

theorem entire_eq_continuation (hF : NumberField.IsTotallyComplex F)
    (ν : Detector.PrimitiveFrequencyCharacter F) (hν : ¬ ν.character.IsPrincipal)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : ∀ s : ℂ, 1 < s.re → g s = Detector.idealLSeries F ν.character s) :
    g = nonprincipalHeckeEntireContinuation F ν.conductor ν.character (heckeData hF ν hν) := by
  refine RowHeckeBridge.entire_eq_of_eq_right hg
    (nonprincipalHeckeEntireContinuation_differentiable F hF ν.conductor ν.conductor_ne_zero
      ν.character (heckeData hF ν hν)) fun s hs => ?_
  rw [h s hs, nonprincipalHeckeEntireContinuation_eq F hF ν.conductor ν.conductor_ne_zero
    ν.character (heckeData hF ν hν) s (by linarith), heckeData_eq hF ν hν s hs]

theorem convex_core (hF : NumberField.IsTotallyComplex F) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ d : ℝ, 0 < d → d ≤ 1 / 10 → ∃ C : ℝ, 0 < C ∧
      ∀ (ν : Detector.PrimitiveFrequencyCharacter F) (_ : ¬ ν.character.IsPrincipal)
        (g : ℂ → ℂ), Differentiable ℂ g →
        (∀ s : ℂ, 1 < s.re → g s = Detector.idealLSeries F ν.character s) →
        ∀ s : ℂ, -d ≤ s.re → s.re ≤ 1 + d →
          ‖g s‖ ≤ C * (1 + (Ideal.absNorm ν.conductor : ℝ)) ^ ((1 + d - s.re) / 2) *
            (2 + |s.im|) ^ A := by
  obtain ⟨A, hA, H⟩ := DedekindZetaZeroFree.Quantitative.convex_normalized F hF
  refine ⟨A, hA, fun d hd hd1 => ?_⟩
  obtain ⟨C, hC, HC⟩ := H d hd hd1
  refine ⟨C, hC, fun ν hν g hg h s h1 h2 => ?_⟩
  have hge := entire_eq_continuation hF ν hν hg h
  rw [hge]
  exact HC ν.conductor ν.conductor_ne_zero ν.character ν.primitive hν (heckeData hF ν hν) s h1 h2

theorem rpow_scale {Q U c e : ℝ} (hc : 0 < c) (hU : 1 ≤ U) (hQ1 : 1 ≤ Q) (hQ : Q ≤ c * U)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) : Q ^ e ≤ max 1 c * U ^ e := by
  have hU0 : 0 < U := by linarith
  have hQ0 : 0 < Q := by linarith
  have h1 : Q ^ e ≤ (c * U) ^ e := Real.rpow_le_rpow hQ0.le hQ he0
  rw [Real.mul_rpow hc.le hU0.le] at h1
  have h2 : c ^ e ≤ max 1 c := by
    calc c ^ e ≤ (max 1 c) ^ e := Real.rpow_le_rpow hc.le (le_max_right _ _) he0
      _ ≤ (max 1 c) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) he1
      _ = max 1 c := Real.rpow_one _
  calc Q ^ e ≤ c ^ e * U ^ e := h1
    _ ≤ max 1 c * U ^ e := mul_le_mul_of_nonneg_right h2 (by positivity)

theorem primitive_growth (hF : NumberField.IsTotallyComplex F) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
      ∀ (ν : Detector.PrimitiveFrequencyCharacter F) (_ : ¬ ν.character.IsPrincipal)
        (U : ℝ), 1 ≤ U → 1 + (Ideal.absNorm ν.conductor : ℝ) ≤ c * U →
        ∀ g : ℂ → ℂ, Differentiable ℂ g →
        (∀ s : ℂ, 1 < s.re → g s = Detector.idealLSeries F ν.character s) →
        ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ∀ t : ℝ,
          ‖g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * U ^ ((1 - σ) / 2 + ε) * (2 + |t|) ^ A := by
  obtain ⟨A, hA, H⟩ := convex_core hF
  refine ⟨A, hA, fun ε hε c hc => ?_⟩
  have hd : 0 < min ε (1 / 10) := lt_min hε (by norm_num)
  have hd1 : min ε (1 / 10) ≤ 1 / 10 := min_le_right _ _
  have hdε : min ε (1 / 10) ≤ ε := min_le_left _ _
  obtain ⟨C0, hC0, HC⟩ := H (min ε (1 / 10)) hd hd1
  refine ⟨C0 * max 1 c, by positivity, fun ν hν U hU hNU g hg h σ h0 h1 t => ?_⟩
  have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  have key := HC ν hν g hg h ((σ : ℂ) + (t : ℂ) * Complex.I) (by rw [hre]; linarith)
    (by rw [hre]; linarith)
  rw [hre, him] at key
  have hQ1 : (1 : ℝ) ≤ 1 + (Ideal.absNorm ν.conductor : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) (Ideal.absNorm ν.conductor)
    linarith
  have hQe := rpow_scale hc hU hQ1 hNU
    (e := (1 + min ε (1 / 10) - σ) / 2) (by linarith) (by linarith)
  have hUe : U ^ ((1 + min ε (1 / 10) - σ) / 2) ≤ U ^ ((1 - σ) / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  have hX : 0 ≤ (2 + |t|) ^ A := by positivity
  calc ‖g ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ C0 * (1 + (Ideal.absNorm ν.conductor : ℝ)) ^ ((1 + min ε (1 / 10) - σ) / 2) *
          (2 + |t|) ^ A := key
    _ ≤ C0 * (max 1 c * U ^ ((1 - σ) / 2 + ε)) * (2 + |t|) ^ A := by
        have h3 : (1 + (Ideal.absNorm ν.conductor : ℝ)) ^ ((1 + min ε (1 / 10) - σ) / 2) ≤
            max 1 c * U ^ ((1 - σ) / 2 + ε) :=
          hQe.trans (mul_le_mul_of_nonneg_left hUe (by positivity))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC0.le) hX
    _ = C0 * max 1 c * U ^ ((1 - σ) / 2 + ε) * (2 + |t|) ^ A := by ring

theorem primitive_strip_growth (hF : NumberField.IsTotallyComplex F) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
      ∀ (ν : Detector.PrimitiveFrequencyCharacter F) (_ : ¬ ν.character.IsPrincipal)
        (U : ℝ), 1 ≤ U → 1 + (Ideal.absNorm ν.conductor : ℝ) ≤ c * U →
        ∀ g : ℂ → ℂ, Differentiable ℂ g →
        (∀ s : ℂ, 1 < s.re → g s = Detector.idealLSeries F ν.character s) →
        ∀ σ : ℝ, 4 / 5 ≤ σ → σ ≤ 4 → ∀ t : ℝ,
          ‖g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * U ^ ((1 : ℝ) / 10 + ε) * (2 + |t|) ^ A := by
  obtain ⟨A, hA, H⟩ := convex_core hF
  refine ⟨A, hA, fun ε hε c hc => ?_⟩
  have hd : 0 < min ε (1 / 10) := lt_min hε (by norm_num)
  have hd1 : min ε (1 / 10) ≤ 1 / 10 := min_le_right _ _
  have hdε : min ε (1 / 10) ≤ ε := min_le_left _ _
  obtain ⟨C0, hC0, HC⟩ := H (min ε (1 / 10)) hd hd1
  obtain ⟨B, hB, HB⟩ := euler_bound (F := F) (1 + min ε (1 / 10)) (by linarith)
  refine ⟨C0 * max 1 c + B, by positivity, fun ν hν U hU hNU g hg h σ h0 h1 t => ?_⟩
  have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  have hX : 0 ≤ (2 + |t|) ^ A := by positivity
  have hX1 : 1 ≤ (2 + |t|) ^ A :=
    Real.one_le_rpow (by linarith [abs_nonneg t]) hA
  have hU1 : 1 ≤ U ^ ((1 : ℝ) / 10 + ε) := Real.one_le_rpow hU (by linarith)
  have hUX : 0 ≤ U ^ ((1 : ℝ) / 10 + ε) * (2 + |t|) ^ A := by positivity
  have hsplit : (C0 * max 1 c + B) * U ^ ((1 : ℝ) / 10 + ε) * (2 + |t|) ^ A =
      C0 * max 1 c * U ^ ((1 : ℝ) / 10 + ε) * (2 + |t|) ^ A +
        B * (U ^ ((1 : ℝ) / 10 + ε) * (2 + |t|) ^ A) := by ring
  by_cases hσ : σ ≤ 1 + min ε (1 / 10)
  · have key := HC ν hν g hg h ((σ : ℂ) + (t : ℂ) * Complex.I) (by rw [hre]; linarith)
      (by rw [hre]; exact hσ)
    rw [hre, him] at key
    have hQ1 : (1 : ℝ) ≤ 1 + (Ideal.absNorm ν.conductor : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) (Ideal.absNorm ν.conductor)
      linarith
    have hQe := rpow_scale hc hU hQ1 hNU
      (e := (1 + min ε (1 / 10) - σ) / 2) (by linarith) (by linarith)
    have hUe : U ^ ((1 + min ε (1 / 10) - σ) / 2) ≤ U ^ ((1 : ℝ) / 10 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hU (by linarith)
    have h3 : (1 + (Ideal.absNorm ν.conductor : ℝ)) ^ ((1 + min ε (1 / 10) - σ) / 2) ≤
        max 1 c * U ^ ((1 : ℝ) / 10 + ε) :=
      hQe.trans (mul_le_mul_of_nonneg_left hUe (by positivity))
    have h4 : C0 * (1 + (Ideal.absNorm ν.conductor : ℝ)) ^ ((1 + min ε (1 / 10) - σ) / 2) *
          (2 + |t|) ^ A ≤ C0 * max 1 c * U ^ ((1 : ℝ) / 10 + ε) * (2 + |t|) ^ A := by
      calc _ ≤ C0 * (max 1 c * U ^ ((1 : ℝ) / 10 + ε)) * (2 + |t|) ^ A :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC0.le) hX
        _ = _ := by ring
    have h5 := mul_nonneg hB.le hUX
    linarith
  · push_neg at hσ
    have hgs : g ((σ : ℂ) + (t : ℂ) * Complex.I) =
        Detector.idealLSeries F ν.character ((σ : ℂ) + (t : ℂ) * Complex.I) :=
      h _ (by rw [hre]; linarith [hd])
    have hE := HB ν.conductor ν.conductor_ne_zero ν.character
      ((σ : ℂ) + (t : ℂ) * Complex.I) (by rw [hre]; exact hσ.le)
    rw [← hgs] at hE
    have h5 : B ≤ B * (U ^ ((1 : ℝ) / 10 + ε) * (2 + |t|) ^ A) := by
      have := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hU1 hX1) hB.le
      simpa using this
    have h6 : 0 ≤ C0 * max 1 c * U ^ ((1 : ℝ) / 10 + ε) * (2 + |t|) ^ A := by positivity
    linarith

theorem primitive_fixed_strip (hF : NumberField.IsTotallyComplex F) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ (ν : Detector.PrimitiveFrequencyCharacter F) (_ : ¬ ν.character.IsPrincipal),
        ∃ C : ℝ, 0 < C ∧ ∀ g : ℂ → ℂ, Differentiable ℂ g →
        (∀ s : ℂ, 1 < s.re → g s = Detector.idealLSeries F ν.character s) →
        ∀ s : ℂ, -(1 / 10 : ℝ) ≤ s.re → ‖g s‖ ≤ C * (2 + |s.im|) ^ A := by
  obtain ⟨A, hA, H⟩ := convex_core hF
  obtain ⟨C0, hC0, HC⟩ := H (1 / 10) (by norm_num) le_rfl
  obtain ⟨B, hB, HB⟩ := euler_bound (F := F) (1 + 1 / 10) (by norm_num)
  refine ⟨A, hA, fun ν hν => ?_⟩
  have hQ1 : (1 : ℝ) ≤ 1 + (Ideal.absNorm ν.conductor : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) (Ideal.absNorm ν.conductor)
    linarith
  refine ⟨C0 * (1 + (Ideal.absNorm ν.conductor : ℝ)) ^ ((3 : ℝ) / 5) + B, by positivity,
    fun g hg h s hs => ?_⟩
  have hX : 0 ≤ (2 + |s.im|) ^ A := by positivity
  have hX1 : 1 ≤ (2 + |s.im|) ^ A :=
    Real.one_le_rpow (by linarith [abs_nonneg s.im]) hA
  have hsplit : (C0 * (1 + (Ideal.absNorm ν.conductor : ℝ)) ^ ((3 : ℝ) / 5) + B) *
      (2 + |s.im|) ^ A = C0 * (1 + (Ideal.absNorm ν.conductor : ℝ)) ^ ((3 : ℝ) / 5) *
        (2 + |s.im|) ^ A + B * (2 + |s.im|) ^ A := by ring
  have hQp : 0 < (1 + (Ideal.absNorm ν.conductor : ℝ)) ^ ((3 : ℝ) / 5) := by positivity
  by_cases hσ : s.re ≤ 1 + 1 / 10
  · have key := HC ν hν g hg h s (by linarith) hσ
    have h3 : (1 + (Ideal.absNorm ν.conductor : ℝ)) ^ ((1 + 1 / 10 - s.re) / 2) ≤
        (1 + (Ideal.absNorm ν.conductor : ℝ)) ^ ((3 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
    have h4 : C0 * (1 + (Ideal.absNorm ν.conductor : ℝ)) ^ ((1 + 1 / 10 - s.re) / 2) *
        (2 + |s.im|) ^ A ≤
        C0 * (1 + (Ideal.absNorm ν.conductor : ℝ)) ^ ((3 : ℝ) / 5) * (2 + |s.im|) ^ A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC0.le) hX
    have h5 := mul_nonneg hB.le hX
    linarith
  · push_neg at hσ
    have hgs : g s = Detector.idealLSeries F ν.character s := h s (by linarith)
    have hE := HB ν.conductor ν.conductor_ne_zero ν.character s hσ.le
    rw [← hgs] at hE
    have h5 : B ≤ B * (2 + |s.im|) ^ A := by
      have := mul_le_mul_of_nonneg_left hX1 hB.le
      simpa using this
    have h6 : 0 ≤ C0 * (1 + (Ideal.absNorm ν.conductor : ℝ)) ^ ((3 : ℝ) / 5) *
        (2 + |s.im|) ^ A := by positivity
    linarith

section Fixed

variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

include D in
theorem totallyComplex : NumberField.IsTotallyComplex F :=
  primitive12_totallyComplex F D.recipe.A.zeta12 D.recipe.A.primitive_zeta12

theorem primPlus_growth :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
        ∀ U : ℝ, 1 ≤ U → frequencyNorm D.recipe u < 2 * U →
        ∀ g : ℂ → ℂ, Differentiable ℂ g →
          (∀ s : ℂ, 1 < s.re →
            g s = Detector.idealLSeries F (RawFixed.FixedData.primPlus D u).character s) →
          ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ∀ t : ℝ,
            ‖g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              C * U ^ ((1 - σ) / 2 + ε) * (2 + |t|) ^ A := by
  obtain ⟨c, hc, hcond⟩ := RawHeckeIdentification31.plus_conductor_bound D
  obtain ⟨A, hA, H⟩ := primitive_growth (totallyComplex D)
  refine ⟨A, hA, fun ε hε => ?_⟩
  obtain ⟨C, hC, HC⟩ := H ε hε (2 * c) (by positivity)
  refine ⟨C, hC, fun u hu U hU hq g hg h σ h0 h1 t => ?_⟩
  refine HC (RawFixed.FixedData.primPlus D u) ((RawFixed.FixedData.pkg D).nonprincipal u hu).1
    U hU ?_ g hg h σ h0 h1 t
  have h2 := hcond u
  have h3 := mul_le_mul_of_nonneg_left hq.le hc.le
  linarith

theorem primMinus_growth :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
        ∀ U : ℝ, 1 ≤ U → frequencyNorm D.recipe u < 2 * U →
        ∀ g : ℂ → ℂ, Differentiable ℂ g →
          (∀ s : ℂ, 1 < s.re →
            g s = Detector.idealLSeries F (RawFixed.FixedData.primMinus D u).character s) →
          ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ∀ t : ℝ,
            ‖g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              C * U ^ ((1 - σ) / 2 + ε) * (2 + |t|) ^ A := by
  obtain ⟨c, hc, hcond⟩ := RawHeckeIdentification31.minus_conductor_bound D
  obtain ⟨A, hA, H⟩ := primitive_growth (totallyComplex D)
  refine ⟨A, hA, fun ε hε => ?_⟩
  obtain ⟨C, hC, HC⟩ := H ε hε (1 + 2 * c) (by positivity)
  refine ⟨C, hC, fun u hu U hU hq g hg h σ h0 h1 t => ?_⟩
  refine HC (RawFixed.FixedData.primMinus D u) ((RawFixed.FixedData.pkg D).nonprincipal u hu).2
    U hU ?_ g hg h σ h0 h1 t
  have h2 := hcond u
  have h3 := mul_le_mul_of_nonneg_left hq.le hc.le
  nlinarith

theorem primPlus_strip_growth :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
        ∀ U : ℝ, 1 ≤ U → frequencyNorm D.recipe u < 2 * U →
        ∀ g : ℂ → ℂ, Differentiable ℂ g →
          (∀ s : ℂ, 1 < s.re →
            g s = Detector.idealLSeries F (RawFixed.FixedData.primPlus D u).character s) →
          ∀ σ : ℝ, 4 / 5 ≤ σ → σ ≤ 4 → ∀ t : ℝ,
            ‖g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              C * U ^ ((1 : ℝ) / 10 + ε) * (2 + |t|) ^ A := by
  obtain ⟨c, hc, hcond⟩ := RawHeckeIdentification31.plus_conductor_bound D
  obtain ⟨A, hA, H⟩ := primitive_strip_growth (totallyComplex D)
  refine ⟨A, hA, fun ε hε => ?_⟩
  obtain ⟨C, hC, HC⟩ := H ε hε (2 * c) (by positivity)
  refine ⟨C, hC, fun u hu U hU hq g hg h σ h0 h1 t => ?_⟩
  refine HC (RawFixed.FixedData.primPlus D u) ((RawFixed.FixedData.pkg D).nonprincipal u hu).1
    U hU ?_ g hg h σ h0 h1 t
  have h2 := hcond u
  have h3 := mul_le_mul_of_nonneg_left hq.le hc.le
  linarith

theorem primMinus_strip_growth :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
        ∀ U : ℝ, 1 ≤ U → frequencyNorm D.recipe u < 2 * U →
        ∀ g : ℂ → ℂ, Differentiable ℂ g →
          (∀ s : ℂ, 1 < s.re →
            g s = Detector.idealLSeries F (RawFixed.FixedData.primMinus D u).character s) →
          ∀ σ : ℝ, 4 / 5 ≤ σ → σ ≤ 4 → ∀ t : ℝ,
            ‖g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              C * U ^ ((1 : ℝ) / 10 + ε) * (2 + |t|) ^ A := by
  obtain ⟨c, hc, hcond⟩ := RawHeckeIdentification31.minus_conductor_bound D
  obtain ⟨A, hA, H⟩ := primitive_strip_growth (totallyComplex D)
  refine ⟨A, hA, fun ε hε => ?_⟩
  obtain ⟨C, hC, HC⟩ := H ε hε (1 + 2 * c) (by positivity)
  refine ⟨C, hC, fun u hu U hU hq g hg h σ h0 h1 t => ?_⟩
  refine HC (RawFixed.FixedData.primMinus D u) ((RawFixed.FixedData.pkg D).nonprincipal u hu).2
    U hU ?_ g hg h σ h0 h1 t
  have h2 := hcond u
  have h3 := mul_le_mul_of_nonneg_left hq.le hc.le
  nlinarith

theorem primPlus_fixed_strip (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧ ∀ g : ℂ → ℂ, Differentiable ℂ g →
      (∀ s : ℂ, 1 < s.re →
        g s = Detector.idealLSeries F (RawFixed.FixedData.primPlus D u).character s) →
      ∀ s : ℂ, -(1 / 10 : ℝ) ≤ s.re → ‖g s‖ ≤ C * (2 + |s.im|) ^ A := by
  obtain ⟨A, hA, H⟩ := primitive_fixed_strip (totallyComplex D)
  obtain ⟨C, hC, HC⟩ := H (RawFixed.FixedData.primPlus D u)
    ((RawFixed.FixedData.pkg D).nonprincipal u hu).1
  exact ⟨A, C, hA, hC, HC⟩

theorem primMinus_fixed_strip (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧ ∀ g : ℂ → ℂ, Differentiable ℂ g →
      (∀ s : ℂ, 1 < s.re →
        g s = Detector.idealLSeries F (RawFixed.FixedData.primMinus D u).character s) →
      ∀ s : ℂ, -(1 / 10 : ℝ) ≤ s.re → ‖g s‖ ≤ C * (2 + |s.im|) ^ A := by
  obtain ⟨A, hA, H⟩ := primitive_fixed_strip (totallyComplex D)
  obtain ⟨C, hC, HC⟩ := H (RawFixed.FixedData.primMinus D u)
    ((RawFixed.FixedData.pkg D).nonprincipal u hu).2
  exact ⟨A, C, hA, hC, HC⟩

end Fixed

end

end DedekindZetaZeroFree.Quantitative.RawPrimitiveGrowth31

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.RightBounds
section







namespace DedekindZetaZeroFree.Quantitative.RightHeckeBounds

open DedekindZetaZeroFree NumberField
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

section Helpers

open scoped Classical NumberField Topology
open IsDedekindDomain Filter

private theorem fpd_hasSum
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
  have hdel := fpd_hasSum F W hW0 hWmul _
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

end Helpers

section Euler

open scoped Classical NumberField

theorem euler_data {cS : Ideal (𝓞 F)} (a : ExteriorIdeal cS → ℂ)
    (ha : ExteriorIdealEuler.IsCoefficient a) (σ : ℝ) (hσ : 1 < σ) (s : ℂ) (hs : σ ≤ s.re) :
    (∑' I : ExteriorIdeal cS, ExteriorIdealEuler.summand a s I) ≠ 0 ∧
    ‖∑' I : ExteriorIdeal cS, ExteriorIdealEuler.summand a s I‖ ≤
      Real.exp ((3 / 2 : ℝ) * ∑' I : NonzeroIdeal F, (idealNorm I.val) ^ (-σ)) ∧
    ‖(∑' I : ExteriorIdeal cS, ExteriorIdealEuler.summand a s I)⁻¹‖ ≤
      Real.exp ((3 / 2 : ℝ) * ∑' I : NonzeroIdeal F, (idealNorm I.val) ^ (-σ)) := by
  have hs1 : 1 < s.re := lt_of_lt_of_le hσ hs
  have h := HeckeLogProof.exp_eulerLog a ha s hs1
  have hL := HeckeLogProof.eulerLog_norm_le a ha σ hσ s hs
  rw [← h]
  refine ⟨Complex.exp_ne_zero _, ?_, ?_⟩
  · rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hL)
  · rw [← Complex.exp_neg, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_neg]
    exact hL

variable {A : SArithmeticData F} {σ : F →+* ℂ} {η' : RayClassCharacter F A.modulus}
  {hS : A.ContainsTraceBadPlaces} {C : A.GeneralArithmeticContext σ η' hS}

theorem incompleteL_plus_eq (U : CorrectionFactors.Frequency C) (s : ℂ) :
    MaskedHeckeMeromorphic.incompleteL U MaskedHeckeMeromorphic.Row.plus s =
      ∑' I : A.Exterior, ExteriorIdealEuler.summand
        (FrequencyCharacterMasks.plusExteriorCoefficient U) s I := by
  have hsupport : Function.support (fun I : Ideal (𝓞 F) =>
      MaskedHeckeMeromorphic.coefficient U MaskedHeckeMeromorphic.Row.plus I *
        (Ideal.absNorm I : ℂ) ^ (-s)) ⊆ {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I ⊔ A.cS = ⊤} := by
    intro I hI
    by_contra hn
    change ¬ (I ≠ ⊥ ∧ I ⊔ A.cS = ⊤) at hn
    apply hI
    simp [MaskedHeckeMeromorphic.coefficient, FrequencyCharacterMasks.plusCoefficient, hn]
  have he := (tsum_subtype_eq_of_support_subset hsupport).symm
  unfold MaskedHeckeMeromorphic.incompleteL
  rw [he]
  apply tsum_congr
  intro I
  simp [MaskedHeckeMeromorphic.coefficient, FrequencyCharacterMasks.plusCoefficient,
    I.property.1, I.property.2, ExteriorIdealEuler.summand]

theorem incompleteL_minus_eq (U : CorrectionFactors.Frequency C) (s : ℂ) :
    MaskedHeckeMeromorphic.incompleteL U MaskedHeckeMeromorphic.Row.minus s =
      ∑' I : A.Exterior, ExteriorIdealEuler.summand
        (FrequencyCharacterMasks.minusExteriorCoefficient U) s I := by
  have hsupport : Function.support (fun I : Ideal (𝓞 F) =>
      MaskedHeckeMeromorphic.coefficient U MaskedHeckeMeromorphic.Row.minus I *
        (Ideal.absNorm I : ℂ) ^ (-s)) ⊆ {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I ⊔ A.cS = ⊤} := by
    intro I hI
    by_contra hn
    change ¬ (I ≠ ⊥ ∧ I ⊔ A.cS = ⊤) at hn
    apply hI
    simp [MaskedHeckeMeromorphic.coefficient, FrequencyCharacterMasks.plusCoefficient,
      FrequencyCharacterMasks.minusCoefficient, hn]
  have he := (tsum_subtype_eq_of_support_subset hsupport).symm
  unfold MaskedHeckeMeromorphic.incompleteL
  rw [he]
  apply tsum_congr
  intro I
  simp [MaskedHeckeMeromorphic.coefficient, FrequencyCharacterMasks.plusCoefficient,
    FrequencyCharacterMasks.minusCoefficient, FrequencyCharacterMasks.minusExteriorCoefficient,
    I.property.1, I.property.2, ExteriorIdealEuler.summand]

theorem Lpsi_eq_tsum (u : D.Row) (s : ℂ) (hs : 1 < s.re) :
    D.Lpsi u s = ∑' I : D.recipe.A.Exterior, ExteriorIdealEuler.summand
      (FrequencyCharacterMasks.plusExteriorCoefficient u.toFrequency) s I := by
  rw [D.Lpsi_eq_raw u s hs]
  exact incompleteL_plus_eq u.toFrequency s

theorem Llam_eq_tsum (u : D.Row) (s : ℂ) (hs : 1 < s.re) :
    D.Llam u s = ∑' I : D.recipe.A.Exterior, ExteriorIdealEuler.summand
      (FrequencyCharacterMasks.minusExteriorCoefficient u.toFrequency) s I := by
  rw [D.Llam_eq_raw u s hs]
  exact incompleteL_minus_eq u.toFrequency s

theorem zetaS_eq_tsum (s : ℂ) :
    D.zetaS s = ∑' I : D.recipe.A.Exterior,
      ExteriorIdealEuler.summand (fun _ => (1 : ℂ)) s I := by
  unfold FixedData.zetaS InitialSeparatedEuler.zetaS
  exact tsum_congr (fun I => by simp [ExteriorIdealEuler.summand])

end Euler

theorem zetaSCont_eq_zetaS (s : ℂ) (hs : 1 < s.re) : D.zetaSCont s = D.zetaS s :=
  L_eq_zeta D.recipe s hs

theorem Lpsi_ne_zero_of_one_lt (u : D.Row) (s : ℂ) (hs : 1 < s.re) : D.Lpsi u s ≠ 0 := by
  rw [Lpsi_eq_tsum D u s hs]
  exact (euler_data _ (FrequencyCharacterMasks.actual_coefficients_multiplicative
    u.toFrequency).1 s.re hs s le_rfl).1

theorem Llam_ne_zero_of_one_lt (u : D.Row) (s : ℂ) (hs : 1 < s.re) : D.Llam u s ≠ 0 := by
  rw [Llam_eq_tsum D u s hs]
  exact (euler_data _ (FrequencyCharacterMasks.actual_coefficients_multiplicative
    u.toFrequency).2.1 s.re hs s le_rfl).1

theorem zetaSCont_ne_zero_of_one_lt (s : ℂ) (hs : 1 < s.re) : D.zetaSCont s ≠ 0 := by
  rw [zetaSCont_eq_zetaS D s hs, zetaS_eq_tsum D s]
  exact (euler_data _ (ExteriorIdealEuler.constant_one_isCoefficient D.recipe.A.cS)
    s.re hs s le_rfl).1

theorem Lpsi_norm_le_right (a : ℝ) (ha : 1 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : D.Row) (s : ℂ), a ≤ s.re → ‖D.Lpsi u s‖ ≤ C := by
  refine ⟨Real.exp ((3 / 2 : ℝ) * ∑' I : NonzeroIdeal F, (idealNorm I.val) ^ (-a)),
    Real.exp_pos _, fun u s hs => ?_⟩
  rw [Lpsi_eq_tsum D u s (lt_of_lt_of_le ha hs)]
  exact (euler_data _ (FrequencyCharacterMasks.actual_coefficients_multiplicative
    u.toFrequency).1 a ha s hs).2.1

theorem Llam_inv_norm_le_right (a : ℝ) (ha : 1 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : D.Row) (s : ℂ), a ≤ s.re → ‖(D.Llam u s)⁻¹‖ ≤ C := by
  refine ⟨Real.exp ((3 / 2 : ℝ) * ∑' I : NonzeroIdeal F, (idealNorm I.val) ^ (-a)),
    Real.exp_pos _, fun u s hs => ?_⟩
  rw [Llam_eq_tsum D u s (lt_of_lt_of_le ha hs)]
  exact (euler_data _ (FrequencyCharacterMasks.actual_coefficients_multiplicative
    u.toFrequency).2.1 a ha s hs).2.2

theorem zetaSCont_norm_le_right (a : ℝ) (ha : 1 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, a ≤ s.re → ‖D.zetaSCont s‖ ≤ C := by
  obtain ⟨B, hB, h⟩ := PrincipalNumerator.rightHalfPlane_bound D.recipe a ha
  exact ⟨B, hB, fun s hs => h s hs⟩

theorem zetaSCont_inv_norm_le_right (a : ℝ) (ha : 1 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, a ≤ s.re → ‖(D.zetaSCont s)⁻¹‖ ≤ C := by
  obtain ⟨B, hB, h⟩ := PrincipalNumerator.rightHalfPlane_reciprocal_bound D.recipe a ha
  exact ⟨B, hB, fun s hs => h s hs⟩

theorem zetaSCont_analyticOnNhd :
    AnalyticOnNhd ℂ D.zetaSCont ({s : ℂ | 0 < s.re} \ {1}) := by
  have hopen : IsOpen ({s : ℂ | 0 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hL : DifferentiableOn ℂ D.recipe.continuation.L ({s : ℂ | 0 < s.re} \ {1}) := by
    refine D.recipe.continuation.L_holo.mono ?_
    intro s hs
    exact ⟨hs.1, hs.2⟩
  have hLa := hL.analyticOnNhd hopen
  intro s hs
  have h1 : AnalyticAt ℂ D.recipe.continuation.L s := hLa s hs
  have h2 : AnalyticAt ℂ (fun z : ℂ => ∏ v ∈ D.recipe.A.Sf,
      (1 - D.recipe.target v.asIdeal *
        comparisonRealPower (idealNorm v.asIdeal) (-z))) s := by
    apply Finset.analyticAt_fun_prod
    intro v _
    refine analyticAt_const.sub (analyticAt_const.mul ?_)
    unfold comparisonRealPower
    exact ((analyticAt_id.neg).mul analyticAt_const).cexp
  exact h1.mul h2

theorem Lpsi_analyticOnNhd_of_nonprincipal (u : D.Row)
    (hnp : ¬ (D.inducers u).plus.character.IsPrincipal) :
    AnalyticOnNhd ℂ (D.Lpsi u) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hJ := (D.rowContinuation u .plus).J_holomorphic s hs
  have hB := (D.rowContinuation u .plus).B_holomorphic s hs
  have hδ : MaskedHeckeMeromorphic.poleIndicator (D.inducers u).plus = 0 := by
    unfold MaskedHeckeMeromorphic.poleIndicator
    exact if_neg hnp
  have h : D.Lpsi u = fun z => (D.rowContinuation u .plus).J z *
      MaskedHeckeMeromorphic.deletionProduct u.toFrequency (D.inducers u)
        MaskedHeckeMeromorphic.Row.plus z := by
    funext z
    rw [D.Lpsi_eq_J_mask u z, hδ, pow_zero, div_one] <;> rfl
  rw [h]
  exact hJ.mul hB

theorem Llam_analyticOnNhd_of_nonprincipal (u : D.Row)
    (hnp : ¬ (D.inducers u).minus.character.IsPrincipal) :
    AnalyticOnNhd ℂ (D.Llam u) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hJ := (D.rowContinuation u .minus).J_holomorphic s hs
  have hB := (D.rowContinuation u .minus).B_holomorphic s hs
  have hδ : MaskedHeckeMeromorphic.poleIndicator (D.omega u) = 0 := by
    unfold MaskedHeckeMeromorphic.poleIndicator
    exact if_neg hnp
  have h : D.Llam u = fun z => (D.rowContinuation u .minus).J z *
      MaskedHeckeMeromorphic.deletionProduct u.toFrequency (D.inducers u)
        MaskedHeckeMeromorphic.Row.minus z := by
    funext z
    rw [D.Llam_eq_J_mask u z, hδ, pow_zero, div_one] <;> rfl
  rw [h]
  exact hJ.mul hB

theorem Lpsi_polynomial_growth_principal (u : D.Row) (hu : u.u = 1) (σ0 σ1 : ℝ)
    (h0 : 0 < σ0) (h01 : σ0 ≤ σ1) (h1 : 1 ∉ Set.Icc σ0 σ1) :
    ∃ (C B : ℝ), 0 < C ∧ ∀ (σ : ℝ) (t : ℝ), σ ∈ Set.Icc σ0 σ1 →
      ‖D.Lpsi u ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ B := by
  obtain ⟨ρ, hρ, hρb⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ σ ∈ Set.Icc σ0 σ1, ρ ≤ |σ - 1| := by
    by_cases hlt : σ1 < 1
    · refine ⟨1 - σ1, by linarith, fun σ hσ => ?_⟩
      rw [abs_of_neg (by linarith [hσ.2])]
      linarith [hσ.2]
    · have hgt : 1 < σ0 := by
        by_contra hc
        exact h1 ⟨by linarith, by linarith⟩
      refine ⟨σ0 - 1, by linarith, fun σ hσ => ?_⟩
      rw [abs_of_pos (by linarith [hσ.1])]
      linarith [hσ.1]
  obtain ⟨B1, d, hB1, hd, hbd⟩ := PrincipalNumerator.stripNumerator_bound_away_pole D.recipe
    (min σ0 4) 4 ρ (lt_min h0 (by norm_num)) (min_le_right _ _) le_rfl hρ
  obtain ⟨K, hK, hKb⟩ := zetaSCont_norm_le_right D 4 (by norm_num)
  have h2d : 0 < (2 : ℝ) ^ d := by positivity
  refine ⟨B1 * 2 ^ d + K, d, by positivity, ?_⟩
  intro σ t hσ
  have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  have hpos : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by rw [hre]; linarith [hσ.1]
  have hne : ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
    intro h
    apply h1
    have hσ1 : σ = 1 := by
      have := congrArg Complex.re h
      rw [hre] at this
      simpa using this
    rw [← hσ1]
    exact hσ
  rw [PrincipalResidueFormulas.Lpsi_principal_eq D u hu _ hpos hne]
  have hp : 0 ≤ (1 + |t|) ^ d := Real.rpow_nonneg (by positivity) d
  have hone : (1 : ℝ) ≤ (1 + |t|) ^ d :=
    Real.one_le_rpow (by linarith [abs_nonneg t]) hd
  by_cases h4 : σ ≤ 4
  · have hsep : ρ ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) - 1‖ := by
      calc ρ ≤ |σ - 1| := hρb σ hσ
        _ = |(((σ : ℂ) + (t : ℂ) * Complex.I) - 1).re| := by simp
        _ ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) - 1‖ := Complex.abs_re_le_norm _
    have h : ‖D.zetaSCont ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        B1 * (2 + |((σ : ℂ) + (t : ℂ) * Complex.I).im|) ^ d :=
      hbd _ (by rw [hre]; exact (min_le_left _ _).trans hσ.1) (by rw [hre]; exact h4) hsep
    rw [him] at h
    have hrp : (2 + |t|) ^ d ≤ 2 ^ d * (1 + |t|) ^ d := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) hd
    calc ‖D.zetaSCont ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B1 * (2 + |t|) ^ d := h
      _ ≤ B1 * (2 ^ d * (1 + |t|) ^ d) := mul_le_mul_of_nonneg_left hrp hB1.le
      _ = B1 * 2 ^ d * (1 + |t|) ^ d := by ring
      _ ≤ (B1 * 2 ^ d + K) * (1 + |t|) ^ d := by nlinarith [mul_nonneg hK.le hp]
  · have h4' : 4 ≤ σ := (not_le.mp h4).le
    have h := hKb ((σ : ℂ) + (t : ℂ) * Complex.I) (by rw [hre]; exact h4')
    calc ‖D.zetaSCont ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K := h
      _ = K * 1 := (mul_one _).symm
      _ ≤ K * (1 + |t|) ^ d := mul_le_mul_of_nonneg_left hone hK.le
      _ ≤ (B1 * 2 ^ d + K) * (1 + |t|) ^ d := by
        nlinarith [mul_nonneg (mul_nonneg hB1.le h2d.le) hp]

end DedekindZetaZeroFree.Quantitative.RightHeckeBounds

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.FrequencyRightBounds
section







namespace DedekindZetaZeroFree.Quantitative.RawRightHecke31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem plus_right (σ : ℝ) (hσ : 1 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Frequency D.recipe) (w : ℂ), σ ≤ w.re →
      (RawFixed.FixedData.pkg D).plus u w ≠ 0 ∧
        ‖(RawFixed.FixedData.pkg D).plus u w‖ ≤ C ∧
        ‖((RawFixed.FixedData.pkg D).plus u w)⁻¹‖ ≤ C := by
  refine ⟨Real.exp ((3 / 2 : ℝ) * ∑' I : NonzeroIdeal F, (idealNorm I.val) ^ (-σ)),
    Real.exp_pos _, fun u w hw => ?_⟩
  rw [(RawFixed.FixedData.pkg D).plus_eq u w (by linarith)]
  exact RightHeckeBounds.euler_data _
    (AllRowEuler.InitialSeparation.raw_plus_isCoefficient (σ := D.recipe.σ)
      ((RawFixed.FixedData.pkg D).U u)) σ hσ w hw

theorem minus_right (σ : ℝ) (hσ : 1 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Frequency D.recipe) (ξ : ℂ), σ ≤ ξ.re →
      (RawFixed.FixedData.pkg D).minus u ξ ≠ 0 ∧
        ‖(RawFixed.FixedData.pkg D).minus u ξ‖ ≤ C ∧
        ‖((RawFixed.FixedData.pkg D).minus u ξ)⁻¹‖ ≤ C := by
  refine ⟨Real.exp ((3 / 2 : ℝ) * ∑' I : NonzeroIdeal F, (idealNorm I.val) ^ (-σ)),
    Real.exp_pos _, fun u ξ hξ => ?_⟩
  rw [(RawFixed.FixedData.pkg D).minus_eq u ξ (by linarith)]
  exact RightHeckeBounds.euler_data _
    (AllRowEuler.InitialSeparation.raw_minus_isCoefficient (σ := D.recipe.σ)
      (η := D.recipe.target) ((RawFixed.FixedData.pkg D).U u)) σ hσ ξ hξ

theorem recipe_L_eq_zetaS (s : ℂ) (hs : 1 < s.re) :
    D.recipe.L s = InitialSeparatedEuler.zetaS D.recipe.A s :=
  RightHeckeBounds.zetaSCont_eq_zetaS D s hs

theorem recipe_L_right (σ : ℝ) (hσ : 1 / 6 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, σ ≤ z.re →
      D.recipe.L (6 * z) ≠ 0 ∧ ‖D.recipe.L (6 * z)‖ ≤ C ∧ ‖(D.recipe.L (6 * z))⁻¹‖ ≤ C := by
  obtain ⟨C1, hC1, h1⟩ := RightHeckeBounds.zetaSCont_norm_le_right D (6 * σ) (by linarith)
  obtain ⟨C2, hC2, h2⟩ := RightHeckeBounds.zetaSCont_inv_norm_le_right D (6 * σ) (by linarith)
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, fun z hz => ?_⟩
  have hre : (6 * z).re = 6 * z.re := by simp
  have hz6 : 6 * σ ≤ (6 * z).re := by rw [hre]; linarith
  refine ⟨RightHeckeBounds.zetaSCont_ne_zero_of_one_lt D (6 * z) (by linarith),
    (h1 (6 * z) hz6).trans (le_max_left _ _), (h2 (6 * z) hz6).trans (le_max_right _ _)⟩

theorem plus_differentiableOn (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe) :
    DifferentiableOn ℂ ((RawFixed.FixedData.pkg D).plus u) {s : ℂ | 0 < s.re} :=
  (RawFixed.FixedData.pkg D).plus_diff u ((RawFixed.FixedData.pkg D).nonprincipal u hu).1

theorem minus_differentiableOn (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe) :
    DifferentiableOn ℂ ((RawFixed.FixedData.pkg D).minus u) {s : ℂ | 0 < s.re} :=
  (RawFixed.FixedData.pkg D).minus_diff u ((RawFixed.FixedData.pkg D).nonprincipal u hu).2

end

end DedekindZetaZeroFree.Quantitative.RawRightHecke31

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.AnalyticContinuation
section








namespace DedekindZetaZeroFree.Quantitative.RowAnalyticContinuation

noncomputable section

open DedekindZetaZeroFree NumberField
open scoped Classical NumberField

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem Lpsi_eq_J_mul_mask (u : D.Row)
    (hnp : ¬ (D.inducers u).plus.character.IsPrincipal) (s : ℂ) :
    D.Lpsi u s = (D.rowContinuation u .plus).J s *
      Detector.finiteEulerDeletionMask F (D.rowDeletionSet u .plus)
        (fun p => (D.inducers u).plus.character p.asIdeal) s := by
  rw [D.Lpsi_eq_J_mask u s]
  have h0 : MaskedHeckeMeromorphic.poleIndicator (D.inducers u).plus = 0 := by
    unfold MaskedHeckeMeromorphic.poleIndicator
    exact if_neg hnp
  rw [h0, pow_zero, div_one]

theorem Llam_eq_J_mul_mask (u : D.Row)
    (hnp : ¬ (D.omega u).character.IsPrincipal) (s : ℂ) :
    D.Llam u s = (D.rowContinuation u .minus).J s *
      Detector.finiteEulerDeletionMask F (D.rowDeletionSet u .minus)
        (fun p => (D.omega u).character p.asIdeal) s := by
  rw [D.Llam_eq_J_mask u s]
  have h0 : MaskedHeckeMeromorphic.poleIndicator (D.omega u) = 0 := by
    unfold MaskedHeckeMeromorphic.poleIndicator
    exact if_neg hnp
  rw [h0, pow_zero, div_one]

theorem Lpsi_analyticOnNhd (u : D.Row) (hu : u.u ≠ 1) :
    AnalyticOnNhd ℂ (D.Lpsi u) {s : ℂ | 0 < s.re} := by
  have hnp := (RowNonprincipal.inducers_nonprincipal D u hu).1
  intro s hs
  have hJ := (D.rowContinuation u .plus).J_holomorphic s hs
  have hB := (D.rowContinuation u .plus).B_holomorphic s hs
  have hfun : D.Lpsi u = fun s => (D.rowContinuation u .plus).J s *
      Detector.finiteEulerDeletionMask F (D.rowDeletionSet u .plus)
        (fun p => (D.inducers u).plus.character p.asIdeal) s :=
    funext (Lpsi_eq_J_mul_mask D u hnp)
  rw [hfun]
  exact hJ.mul hB

theorem Llam_analyticOnNhd (u : D.Row) (hu : u.u ≠ 1) :
    AnalyticOnNhd ℂ (D.Llam u) {s : ℂ | 0 < s.re} := by
  have hnp := (RowNonprincipal.inducers_nonprincipal D u hu).2
  intro s hs
  have hJ := (D.rowContinuation u .minus).J_holomorphic s hs
  have hB := (D.rowContinuation u .minus).B_holomorphic s hs
  have hfun : D.Llam u = fun s => (D.rowContinuation u .minus).J s *
      Detector.finiteEulerDeletionMask F (D.rowDeletionSet u .minus)
        (fun p => (D.omega u).character p.asIdeal) s :=
    funext (Llam_eq_J_mul_mask D u hnp)
  rw [hfun]
  exact hJ.mul hB

theorem exists_entire_numerator (u : D.Row) (hu : u.u ≠ 1) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s = D.Lpsi u s := by
  have hnp := (RowNonprincipal.inducers_nonprincipal D u hu).1
  obtain ⟨h, hh, hh'⟩ :=
    RowHeckeBridge.hecke_exists_entire D.recipe.A (D.inducers u).plus hnp
  refine ⟨fun s => Detector.finiteEulerDeletionMask F (RowHeckeBridge.deletionSet D u)
      (fun v => (D.inducers u).plus.character v.asIdeal) s * h s, ?_, ?_⟩
  · exact (RowHeckeBridge.mask_differentiable D.recipe.A (D.inducers u).plus hnp _
      (RowHeckeBridge.deletionSet_finite D u)).mul hh
  · intro s hs
    have h1 := RowHeckeBridge.Lpsi_eq_mask_mul D u hnp s hs
    have h2 := hh' s (by linarith)
    simp only [h1, h2]

theorem eq_Lpsi_of_analyticOn (u : D.Row) (hu : u.u ≠ 1) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re})
    (h : ∀ s : ℂ, 1 < s.re → g s = D.Lpsi u s) :
    ∀ s : ℂ, 0 < s.re → g s = D.Lpsi u s :=
  RowHeckeBridge.eqOn_halfPlane_of_eq_right hg (Lpsi_analyticOnNhd D u hu) h

theorem entire_eq_Lpsi (u : D.Row) (hu : u.u ≠ 1) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : ∀ s : ℂ, 1 < s.re → g s = D.Lpsi u s) :
    ∀ s : ℂ, 0 < s.re → g s = D.Lpsi u s :=
  eq_Lpsi_of_analyticOn D u hu (fun z _ => hg.analyticAt z) h

theorem Llam_eq_mask_mul_hecke (u : D.Row) (hu : u.u ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    D.Llam u s =
      Detector.finiteEulerDeletionMask F (RowHeckeBridge.deletionSet D u)
        (fun v => (D.omega u).character v.asIdeal) s *
      (RowHeckeBridge.heckeOmega D u (RowNonprincipal.inducers_nonprincipal D u hu).2).L s := by
  have hnp := (RowNonprincipal.inducers_nonprincipal D u hu).2
  refine RowHeckeBridge.eqOn_halfPlane_of_eq_right (Llam_analyticOnNhd D u hu) ?_
    (fun z hz => RowHeckeBridge.Llam_eq_mask_mul D u hnp z hz) s hs
  intro z hz
  exact ((RowHeckeBridge.mask_differentiable D.recipe.A (D.omega u) hnp _
    (RowHeckeBridge.deletionSet_finite D u)).analyticAt z).mul
    (RowHeckeBridge.hecke_analyticOn D.recipe.A (D.omega u) hnp z hz)

theorem Llam_ne_zero_of_not_exceptional (ρ U : ℝ) (u : D.Row) (hu : u.u ≠ 1)
    (hU1 : U ≤ D.q u) (hU2 : D.q u < 2 * U)
    (hexc : u ∉ DetectorDef.exceptionalSet D ρ U) (ξ : ℂ)
    (hre : DetectorDef.σ₀ ≤ ξ.re) (him : |ξ.im| ≤ 4 * U ^ ρ) : D.Llam u ξ ≠ 0 := by
  intro h0
  apply hexc
  have hnp := (RowNonprincipal.inducers_nonprincipal D u hu).2
  have hσ : (0 : ℝ) < DetectorDef.σ₀ := by
    unfold DetectorDef.σ₀
    norm_num
  have hpos : 0 < ξ.re := lt_of_lt_of_le hσ hre
  have hzero : (RowHeckeBridge.heckeOmega D u hnp).L ξ = 0 := by
    have e := Llam_eq_mask_mul_hecke D u hu ξ hpos
    rw [h0] at e
    exact (mul_eq_zero.mp e.symm).resolve_left
      (RowHeckeBridge.mask_ne_zero (D.omega u) _ (RowHeckeBridge.deletionSet_finite D u) ξ hpos)
  simp only [DetectorDef.exceptionalSet, Set.mem_setOf_eq]
  exact ⟨hu, hU1, hU2, ξ, ⟨hpos, (RowHeckeBridge.heckeOmega D u hnp).L,
    RowHeckeBridge.hecke_analyticOn D.recipe.A (D.omega u) hnp,
    fun z hz => RowHeckeBridge.hecke_eq_idealLSeries D.recipe.A (D.omega u) hnp z hz,
    hzero⟩, hre, him⟩

theorem Llam_ne_zero_central (ρ U : ℝ) (hU : 0 ≤ U) (u : D.Row) (hu : u.u ≠ 1)
    (hU1 : U ≤ D.q u) (hU2 : D.q u < 2 * U)
    (hexc : u ∉ DetectorDef.exceptionalSet D ρ U) (ξ : ℂ)
    (hx : Scales.goodLine ≤ ξ.re) (him : |ξ.im| ≤ U ^ ρ) : D.Llam u ξ ≠ 0 := by
  have hnn : 0 ≤ U ^ ρ := Real.rpow_nonneg hU ρ
  refine Llam_ne_zero_of_not_exceptional D ρ U u hu hU1 hU2 hexc ξ ?_ (by linarith)
  unfold DetectorDef.σ₀
  unfold Scales.goodLine at hx
  linarith

theorem W1Hat_differentiable : Differentiable ℂ D.W1Hat := by
  have hne : ∀ v, D.recipe.probe.finiteTrace v ≠ 1 := by
    intro v he
    obtain ⟨x, hx⟩ := D.recipe.probe.finiteTrace_ne_one D.recipe.A D.recipe.σ D.recipe.target
      D.recipe.traceBad v
    exact hx (by rw [he]; rfl)
  let w : NumberField.InfinitePlace F := Classical.choice inferInstance
  obtain ⟨dt, hdt, hdis, hsheet⟩ := probe_sheet_mellin_estimates F D.recipe.A
    D.recipe.probe.finiteTrace D.recipe.probe.continuousTrace D.recipe.probe.traceCompatible hne
    D.recipe.probe.additiveMeasure D.recipe.probe.multiplicativeMeasure
    D.recipe.probe.additiveHaar D.recipe.probe.multiplicativeHaar w
    D.recipe.probe.W0 D.recipe.probe.W1 D.recipe.probe.annular D.recipe.probe.compactSupport
    D.recipe.probe.supportUnits
  rcases hsheet with ⟨_, _, _, _, _, hW, _, _⟩
  exact hW

theorem mem_OmegaStar_of_re (ξ w z : ℂ) (h1 : Scales.goodLine - EulerDomain.pad ≤ ξ.re)
    (h2 : w.re = Scales.wLine) (h3 : z.re = Scales.zLine) :
    (ξ, w, z) ∈ EulerDomain.OmegaStar := by
  unfold Scales.goodLine EulerDomain.pad at h1
  unfold Scales.wLine at h2
  unfold Scales.zLine at h3
  show 0 < ξ.re ∧ 0 < w.re ∧ 0 < z.re ∧ 1 < 6 * z.re + w.re ∧ 1 < ξ.re + 6 * z.re ∧
    1 < ξ.re + w.re ∧ 2 < ξ.re + w.re + 6 * z.re ∧ 5 < 6 * ξ.re + 6 * z.re ∧ 1 / 2 < ξ.re ∧
    2 < 3 * ξ.re ∧ 5 / 2 < 3 * ξ.re + w.re
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem rowFactor_differentiableAt (u : D.Row) (hu : u.u ≠ 1) (ξ w z : ℂ)
    (hmem : (ξ, w, z) ∈ EulerDomain.OmegaStar) (hz1 : 6 * z ≠ 1) (hξ : D.Llam u ξ ≠ 0) :
    DifferentiableAt ℂ
      (fun p : ℂ × ℂ × ℂ => PoissonKernel.rowFactor D u p.1 p.2.1 p.2.2) (ξ, w, z) := by
  have hξ0 : 0 < ξ.re := hmem.1
  have hw0 : 0 < w.re := hmem.2.1
  have hz0 : 0 < z.re := hmem.2.2.1
  have hcomp : ∀ (g : ℂ → ℂ) (f : ℂ × ℂ × ℂ → ℂ), DifferentiableAt ℂ f (ξ, w, z) →
      DifferentiableAt ℂ g (f (ξ, w, z)) →
      DifferentiableAt ℂ (fun p => g (f p)) (ξ, w, z) :=
    fun g f hf hg => hg.comp (ξ, w, z) hf
  have h6 : (6 * z).re = 6 * z.re := by simp
  have hzeta : DifferentiableAt ℂ D.zetaSCont (6 * z) := by
    have hmemz : 6 * z ∈ ({s : ℂ | 0 < s.re} \ {1}) :=
      ⟨by show 0 < (6 * z).re; rw [h6]; linarith, hz1⟩
    exact (RightHeckeBounds.zetaSCont_analyticOnNhd D (6 * z) hmemz).differentiableAt
  have hLpsi : DifferentiableAt ℂ (D.Lpsi u) w :=
    (Lpsi_analyticOnNhd D u hu w hw0).differentiableAt
  have hLlam : DifferentiableAt ℂ (D.Llam u) ξ :=
    (Llam_analyticOnNhd D u hu ξ hξ0).differentiableAt
  have hHu : DifferentiableAt ℂ
      (fun p : ℂ × ℂ × ℂ => EulerDomain.Hu D u p.1 p.2.1 p.2.2) (ξ, w, z) :=
    (EulerDomain.Hu_normal_convergence D u).2.2.1.differentiableAt
      (EulerDomain.OmegaStar_isOpen.mem_nhds hmem)
  have e1 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => D.zetaSCont (6 * p.2.2)) (ξ, w, z) :=
    hcomp D.zetaSCont (fun p => 6 * p.2.2) (by fun_prop) hzeta
  have e2 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => D.Lpsi u p.2.1) (ξ, w, z) :=
    hcomp (D.Lpsi u) (fun p => p.2.1) (by fun_prop) hLpsi
  have e3 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => D.Llam u p.1) (ξ, w, z) :=
    hcomp (D.Llam u) (fun p => p.1) (by fun_prop) hLlam
  have e5 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => (D.Llam u p.1)⁻¹) (ξ, w, z) :=
    e3.inv hξ
  have e4 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ =>
      D.zetaSCont (6 * p.2.2) * D.Lpsi u p.2.1 * (D.Llam u p.1)⁻¹) (ξ, w, z) :=
    (e1.mul e2).mul e5
  unfold PoissonKernel.rowFactor
  simp only [div_eq_mul_inv]
  exact e4.mul hHu

theorem K_differentiableAt (u : D.Row) (hu : u.u ≠ 1) (hq : 0 < D.q u) (Z : ℝ) (hZ : 0 < Z)
    (ξ w z : ℂ) (hmem : (ξ, w, z) ∈ EulerDomain.OmegaStar) (hz1 : 6 * z ≠ 1)
    (hξ : D.Llam u ξ ≠ 0) :
    DifferentiableAt ℂ
      (fun p : ℂ × ℂ × ℂ => PoissonKernel.K D u p.1 p.2.1 p.2.2 Z) (ξ, w, z) := by
  have hz0 : 0 < z.re := hmem.2.2.1
  have hcomp : ∀ (g : ℂ → ℂ) (f : ℂ × ℂ × ℂ → ℂ), DifferentiableAt ℂ f (ξ, w, z) →
      DifferentiableAt ℂ g (f (ξ, w, z)) →
      DifferentiableAt ℂ (fun p => g (f p)) (ξ, w, z) :=
    fun g f hf hg => hg.comp (ξ, w, z) hf
  have hZ0 : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hq0 : (D.q u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have a1 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ =>
      (Z : ℂ) ^ (((Scales.xExponent / 2 : ℝ) : ℂ) + p.1 - 1 + (Scales.smoothingExponent : ℂ) * p.2.2 +
        (Scales.yExponent : ℂ) * (p.2.1 - 1))) (ξ, w, z) :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hZ0)
  have a2 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => Complex.exp ((p.1 + p.2.2 - 1) ^ 2))
      (ξ, w, z) :=
    DifferentiableAt.cexp (by fun_prop)
  have hMd : DifferentiableAt ℂ D.M z :=
    D.M_differentiableOn.differentiableAt ((RowHeckeBridge.isOpen_re_gt 0).mem_nhds hz0)
  have a3 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => D.M p.2.2) (ξ, w, z) :=
    hcomp D.M (fun p => p.2.2) (by fun_prop) hMd
  have a4 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => D.W1Hat p.2.1) (ξ, w, z) :=
    hcomp D.W1Hat (fun p => p.2.1) (by fun_prop) ((W1Hat_differentiable D) w)
  have a5 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => (D.q u : ℂ) ^ (-p.2.2)) (ξ, w, z) :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hq0)
  have a6 := rowFactor_differentiableAt D u hu ξ w z hmem hz1 hξ
  unfold PoissonKernel.K PoissonKernel.kernelWith
  exact (((((a1.mul a2).mul a3).mul a4).mul a5).mul a6)

theorem K_differentiableAt_xi (u : D.Row) (hu : u.u ≠ 1) (hq : 0 < D.q u) (Z : ℝ) (hZ : 0 < Z)
    (ξ w z : ℂ) (hmem : (ξ, w, z) ∈ EulerDomain.OmegaStar) (hz1 : 6 * z ≠ 1)
    (hξ : D.Llam u ξ ≠ 0) :
    DifferentiableAt ℂ (fun x : ℂ => PoissonKernel.K D u x w z Z) ξ := by
  have h := K_differentiableAt D u hu hq Z hZ ξ w z hmem hz1 hξ
  have hc : DifferentiableAt ℂ (fun x : ℂ => ((x, w, z) : ℂ × ℂ × ℂ)) ξ := by fun_prop
  exact h.comp ξ hc

theorem K_continuous_heights (u : D.Row) (hu : u.u ≠ 1) (hq : 0 < D.q u) (Z : ℝ) (hZ : 0 < Z)
    (ξ : ℂ) (hx : Scales.goodLine - EulerDomain.pad ≤ ξ.re) (hξ : D.Llam u ξ ≠ 0) :
    Continuous (fun p : ℝ × ℝ => PoissonKernel.K D u ξ
      ((Scales.wLine : ℂ) + (p.1 : ℂ) * Complex.I) ((Scales.zLine : ℂ) + (p.2 : ℂ) * Complex.I) Z) := by
  have hdiff : ∀ s t : ℝ, DifferentiableAt ℂ
      (fun p : ℂ × ℂ × ℂ => PoissonKernel.K D u p.1 p.2.1 p.2.2 Z)
      (ξ, (Scales.wLine : ℂ) + (s : ℂ) * Complex.I, (Scales.zLine : ℂ) + (t : ℂ) * Complex.I) := by
    intro s t
    have hw : ((Scales.wLine : ℂ) + (s : ℂ) * Complex.I).re = Scales.wLine := by simp
    have hz : ((Scales.zLine : ℂ) + (t : ℂ) * Complex.I).re = Scales.zLine := by simp
    refine K_differentiableAt D u hu hq Z hZ ξ _ _ (mem_OmegaStar_of_re ξ _ _ hx hw hz) ?_ hξ
    intro h
    have := congrArg Complex.re h
    have h6 : (6 * ((Scales.zLine : ℂ) + (t : ℂ) * Complex.I)).re = 6 * Scales.zLine := by simp
    rw [h6] at this
    unfold Scales.zLine at this
    norm_num at this
  have hcont : Continuous (fun q : ℝ × ℝ => ((ξ, (Scales.wLine : ℂ) + (q.1 : ℂ) * Complex.I,
      (Scales.zLine : ℂ) + (q.2 : ℂ) * Complex.I) : ℂ × ℂ × ℂ)) := by fun_prop
  refine continuous_iff_continuousAt.2 fun q => ?_
  exact ContinuousAt.comp
    (f := fun q : ℝ × ℝ => ((ξ, (Scales.wLine : ℂ) + (q.1 : ℂ) * Complex.I,
      (Scales.zLine : ℂ) + (q.2 : ℂ) * Complex.I) : ℂ × ℂ × ℂ)) (x := q)
    (hdiff q.1 q.2).continuousAt hcont.continuousAt

theorem K_continuous_heights_good (ρ U : ℝ) (hU : 0 ≤ U) (u : D.Row) (hu : u.u ≠ 1)
    (hU1 : U ≤ D.q u) (hU2 : D.q u < 2 * U) (hq : 0 < D.q u)
    (hexc : u ∉ DetectorDef.exceptionalSet D ρ U) (Z : ℝ) (hZ : 0 < Z)
    (ξ : ℂ) (hx : Scales.goodLine ≤ ξ.re) (him : |ξ.im| ≤ U ^ ρ) :
    Continuous (fun p : ℝ × ℝ => PoissonKernel.K D u ξ
      ((Scales.wLine : ℂ) + (p.1 : ℂ) * Complex.I) ((Scales.zLine : ℂ) + (p.2 : ℂ) * Complex.I) Z) := by
  have hpad : (0 : ℝ) ≤ EulerDomain.pad := by
    unfold EulerDomain.pad
    norm_num
  exact K_continuous_heights D u hu hq Z hZ ξ (by linarith)
    (Llam_ne_zero_central D ρ U hU u hu hU1 hU2 hexc ξ hx him)

end

end DedekindZetaZeroFree.Quantitative.RowAnalyticContinuation

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.Poisson.MeromorphicFactorization
section






namespace DedekindZetaZeroFree.Quantitative.EulerContinuation

open DedekindZetaZeroFree.Quantitative.EulerDomain

noncomputable section

open DedekindZetaZeroFree NumberField

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def initialRegion : Set Coordinates :=
  {p | 4 < p.1.re ∧ 4 < p.2.1.re ∧ 2 < p.2.2.re}

def OmegaStarRegular : Set Coordinates :=
  {p | p ∈ OmegaStar ∧ p.1 ≠ 1 ∧ p.2.1 ≠ 1 ∧ 6 * p.2.2 ≠ 1}

theorem initialRegion_subset_OmegaStar : initialRegion ⊆ OmegaStar := by
  intro p hp
  simp only [initialRegion, Set.mem_setOf_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  simp only [OmegaStar, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem rowFactor_cross_multiplied_of_ne (u : D.Row) (p : Coordinates)
    (hL : D.Llam u p.1 ≠ 0) :
    PoissonKernel.rowFactor D u p.1 p.2.1 p.2.2 * D.Llam u p.1 =
      D.zetaSCont (6 * p.2.2) * D.Lpsi u p.2.1 * Hu D u p.1 p.2.1 p.2.2 := by
  unfold PoissonKernel.rowFactor
  calc D.zetaSCont (6 * p.2.2) * D.Lpsi u p.2.1 / D.Llam u p.1 * Hu D u p.1 p.2.1 p.2.2
        * D.Llam u p.1
      = (D.zetaSCont (6 * p.2.2) * D.Lpsi u p.2.1 * Hu D u p.1 p.2.1 p.2.2) *
          (D.Llam u p.1 * (D.Llam u p.1)⁻¹) := by ring
    _ = D.zetaSCont (6 * p.2.2) * D.Lpsi u p.2.1 * Hu D u p.1 p.2.1 p.2.2 := by
      rw [mul_inv_cancel₀ hL, mul_one]

theorem rowFactor_cross_multiplied (u : D.Row) :
    ∀ p ∈ initialRegion,
      PoissonKernel.rowFactor D u p.1 p.2.1 p.2.2 * D.Llam u p.1 =
        D.zetaSCont (6 * p.2.2) * D.Lpsi u p.2.1 * Hu D u p.1 p.2.1 p.2.2 := by
  intro p hp
  have hp1 : (1 : ℝ) < p.1.re := by
    simp only [initialRegion, Set.mem_setOf_eq] at hp
    linarith [hp.1]
  exact rowFactor_cross_multiplied_of_ne D u p
    (RightHeckeBounds.Llam_ne_zero_of_one_lt D u p.1 hp1)

theorem Hu_differentiableOn (u : D.Row) :
    DifferentiableOn ℂ (fun p : Coordinates => Hu D u p.1 p.2.1 p.2.2) OmegaStar :=
  (Hu_normal_convergence D u).2.2.1

theorem rowFactor_continuation (u : D.Row) :
    ∃ G : Coordinates → ℂ,
      (∀ p ∈ initialRegion, G p = PoissonKernel.rowFactor D u p.1 p.2.1 p.2.2) ∧
      (∀ p ∈ OmegaStarRegular, D.Llam u p.1 ≠ 0 →
        G p = D.zetaSCont (6 * p.2.2) * D.Lpsi u p.2.1 * Hu D u p.1 p.2.1 p.2.2 /
          D.Llam u p.1) ∧
      DifferentiableOn ℂ G {p | p ∈ OmegaStarRegular ∧ D.Llam u p.1 ≠ 0} := by
  refine ⟨fun p => PoissonKernel.rowFactor D u p.1 p.2.1 p.2.2, fun p _ => rfl, ?_, ?_⟩
  · intro p hp hL
    show PoissonKernel.rowFactor D u p.1 p.2.1 p.2.2 = _
    unfold PoissonKernel.rowFactor
    ring
  · intro p hp
    obtain ⟨⟨hOm, h1, h2, h3⟩, hL⟩ := hp
    have hOm' := hOm
    simp only [OmegaStar, Set.mem_setOf_eq] at hOm'
    obtain ⟨hx, hy, hv, -⟩ := hOm'
    have hz : DifferentiableAt ℂ D.zetaSCont (6 * p.2.2) :=
      (RightHeckeBounds.zetaSCont_analyticOnNhd D (6 * p.2.2)
        ⟨by
          show 0 < (6 * p.2.2).re
          have : (6 * p.2.2).re = 6 * p.2.2.re := by simp
          rw [this]; linarith, h3⟩).differentiableAt
    have hw : DifferentiableAt ℂ (D.Lpsi u) p.2.1 :=
      (D.Lpsi_analyticOnNhd u p.2.1 ⟨hy, h2⟩).differentiableAt
    have hl : DifferentiableAt ℂ (D.Llam u) p.1 :=
      (D.Llam_analyticOnNhd u p.1 ⟨hx, h1⟩).differentiableAt
    have hHu : DifferentiableAt ℂ (fun q : Coordinates => Hu D u q.1 q.2.1 q.2.2) p :=
      (Hu_differentiableOn D u).differentiableAt (OmegaStar_isOpen.mem_nhds hOm)
    have e1 : DifferentiableAt ℂ (fun q : Coordinates => D.zetaSCont (6 * q.2.2)) p :=
      DifferentiableAt.comp p (g := D.zetaSCont) (f := fun q : Coordinates => 6 * q.2.2) hz
        (by fun_prop)
    have e2 : DifferentiableAt ℂ (fun q : Coordinates => D.Lpsi u q.2.1) p :=
      DifferentiableAt.comp p (g := D.Lpsi u) (f := fun q : Coordinates => q.2.1) hw
        (by fun_prop)
    have e3 : DifferentiableAt ℂ (fun q : Coordinates => D.Llam u q.1) p :=
      DifferentiableAt.comp p (g := D.Llam u) (f := fun q : Coordinates => q.1) hl
        (by fun_prop)
    have hL' : (fun q : Coordinates => D.Llam u q.1) p ≠ 0 := hL
    have e3' : DifferentiableAt ℂ (fun q : Coordinates => (D.Llam u q.1)⁻¹) p :=
      DifferentiableAt.fun_inv e3 hL'
    have e5 : DifferentiableAt ℂ (fun q : Coordinates =>
        D.zetaSCont (6 * q.2.2) * D.Lpsi u q.2.1 * (D.Llam u q.1)⁻¹ *
          Hu D u q.1 q.2.1 q.2.2) p :=
      ((e1.mul e2).mul e3').mul hHu
    refine DifferentiableAt.differentiableWithinAt ?_
    simp only [PoissonKernel.rowFactor, div_eq_mul_inv]
    exact e5
end

end DedekindZetaZeroFree.Quantitative.EulerContinuation

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.ZetaStripGrowth
section






namespace DedekindZetaZeroFree.Quantitative.PrincipalZetaStripGrowth

open DedekindZetaZeroFree Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

private theorem strip_le_four (D : FixedData S η) (a ρ : ℝ) (ha : 0 < a) (ha4 : a ≤ 4)
    (hρ : 0 < ρ) :
    ∃ B d : ℝ, 0 < B ∧ 0 ≤ d ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ 4 → ρ ≤ ‖s - 1‖ →
      ‖D.zetaSCont s‖ ≤ B * (2 + |s.im|) ^ d :=
  PrincipalNumerator.stripNumerator_bound_away_pole D.recipe a 4 ρ ha ha4 le_rfl hρ

private theorem strip_poly (D : FixedData S η) (a b ρ : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hρ : 0 < ρ) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ρ ≤ ‖s - 1‖ →
      ‖D.zetaSCont s‖ ≤ C * (1 + |s.im|) ^ k := by
  obtain ⟨K, hK, hKb⟩ := RightHeckeBounds.zetaSCont_norm_le_right D 4 (by norm_num)
  by_cases ha4 : a ≤ 4
  · obtain ⟨B, d, hB, hd, hbd⟩ := strip_le_four D a ρ ha ha4 hρ
    refine ⟨B * 2 ^ d + K, d, by positivity, hd, ?_⟩
    intro s h1 h2 hsep
    have hp : 0 ≤ (1 + |s.im|) ^ d := Real.rpow_nonneg (by positivity) d
    have hone : (1 : ℝ) ≤ (1 + |s.im|) ^ d :=
      Real.one_le_rpow (by linarith [abs_nonneg s.im]) hd
    by_cases h4 : s.re ≤ 4
    · have h := hbd s h1 h4 hsep
      have hrp : (2 + |s.im|) ^ d ≤ 2 ^ d * (1 + |s.im|) ^ d := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg s.im]) hd
      have h3 : B * (2 + |s.im|) ^ d ≤ B * (2 ^ d * (1 + |s.im|) ^ d) :=
        mul_le_mul_of_nonneg_left hrp hB.le
      have h5 : (B * 2 ^ d + K) * (1 + |s.im|) ^ d
          = B * (2 ^ d * (1 + |s.im|) ^ d) + K * (1 + |s.im|) ^ d := by ring
      have h6 : 0 ≤ K * (1 + |s.im|) ^ d := mul_nonneg hK.le hp
      linarith
    · have h := hKb s (by linarith)
      have h7 : K ≤ K * (1 + |s.im|) ^ d := le_mul_of_one_le_right hK.le hone
      have h8 : 0 ≤ B * 2 ^ d * (1 + |s.im|) ^ d := by positivity
      nlinarith
  · refine ⟨K, 0, hK, le_rfl, ?_⟩
    intro s h1 _ _
    have h := hKb s (by linarith [not_le.mp ha4])
    simpa using h

theorem zetaSCont_strip_polynomial_bound (D : FixedData S η) (a b r : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hr : 0 < r) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → r ≤ ‖s - 1‖ →
      ‖D.zetaSCont s‖ ≤ C * (1 + |s.im|) ^ k :=
  strip_poly D a b r ha hab hr

theorem zetaSCont_high_height_bound (D : FixedData S η) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖D.zetaSCont s‖ ≤ C * |s.im| ^ k := by
  obtain ⟨C, k, hC, hk, h⟩ := strip_poly D a b 1 ha hab one_pos
  refine ⟨C * 2 ^ k, k, by positivity, hk, ?_⟩
  intro s h1 h2 him
  have hsep : 1 ≤ ‖s - 1‖ := by
    have : |(s - 1).im| ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
    linarith
  have hx : 0 ≤ |s.im| := abs_nonneg _
  have hle : (1 + |s.im|) ^ k ≤ (2 * |s.im|) ^ k :=
    Real.rpow_le_rpow (by linarith) (by linarith) hk
  rw [Real.mul_rpow (by norm_num) hx] at hle
  have hC' := h s h1 h2 hsep
  calc ‖D.zetaSCont s‖ ≤ C * (1 + |s.im|) ^ k := hC'
    _ ≤ C * (2 ^ k * |s.im| ^ k) := mul_le_mul_of_nonneg_left hle hC.le
    _ = C * 2 ^ k * |s.im| ^ k := by ring

theorem zetaSCont_bound_three_tenths_nine_tenths (D : FixedData S η) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∀ s : ℂ, (3 / 10 : ℝ) ≤ s.re → s.re ≤ 9 / 10 → 1 ≤ |s.im| →
      ‖D.zetaSCont s‖ ≤ C * |s.im| ^ k :=
  zetaSCont_high_height_bound D (3 / 10) (9 / 10) (by norm_num) (by norm_num)

theorem zetaSCont_regularized_holomorphic (D : FixedData S η) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s : ℂ | 0 < s.re} ∧ g 1 = Spectral.RS D ∧
      ∀ s : ℂ, 0 < s.re → s ≠ 1 → g s = (s - 1) * D.zetaSCont s := by
  refine ⟨PrincipalNumerator.finiteDeletionRegularization D.recipe, ?_, ?_, ?_⟩
  · unfold PrincipalNumerator.finiteDeletionRegularization
    apply D.recipe.continuation.R_holo.mul
    apply DifferentiableOn.fun_finsetProd
    intro v hv
    exact ((((differentiable_id.neg).mul_const
      (Real.log (idealNorm v.asIdeal) : ℂ)).cexp).const_mul
        (D.recipe.target v.asIdeal)).differentiableOn.const_sub 1
  · rfl
  · intro s hs hne
    exact PrincipalNumerator.finiteDeletionRegularization_eq D.recipe s hs hne

private theorem reg_right (D : FixedData S η) (b K : ℝ) (hb0 : 0 < b) (hK : 0 ≤ K)
    (hKb : ∀ s : ℂ, 4 ≤ s.re → ‖D.zetaSCont s‖ ≤ K) (s : ℂ) (h4 : 4 ≤ s.re)
    (hb : s.re ≤ b) :
    ‖(s - 1) * D.zetaSCont s‖ ≤ K * (b + 1) * (1 + |s.im|) := by
  have hnorm : ‖s - 1‖ ≤ (b + 1) * (1 + |s.im|) := by
    have hr : |(s - 1).re| ≤ b + 1 := by
      rw [abs_le]; simp only [Complex.sub_re, Complex.one_re]; constructor <;> linarith
    have h' := Complex.norm_le_abs_re_add_abs_im (s - 1)
    have hi : |(s - 1).im| = |s.im| := by simp
    rw [hi] at h'
    nlinarith [abs_nonneg s.im]
  rw [norm_mul]
  have hs1 : ‖s - 1‖ * ‖D.zetaSCont s‖ ≤ ((b + 1) * (1 + |s.im|)) * K :=
    mul_le_mul hnorm (hKb s h4) (norm_nonneg _) (by positivity)
  nlinarith

theorem zetaSCont_regularized_strip_bound (D : FixedData S η) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s ≠ 1 →
      ‖(s - 1) * D.zetaSCont s‖ ≤ C * (1 + |s.im|) ^ k := by
  obtain ⟨K, hK, hKb⟩ := RightHeckeBounds.zetaSCont_norm_le_right D 4 (by norm_num)
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have hbpos : 0 < b + 1 := by linarith
  by_cases ha4 : a ≤ 4
  · obtain ⟨B, d, hB, hd, hbd⟩ :=
      PrincipalNumerator.stripRegularization_bound D.recipe a 4 ha ha4 le_rfl
    refine ⟨B * 2 ^ d + K * (b + 1), d + 1, by positivity, by positivity, ?_⟩
    intro s h1 h2 hne
    have hre : 0 < s.re := lt_of_lt_of_le ha h1
    have hp : 0 ≤ (1 + |s.im|) ^ d := Real.rpow_nonneg (by positivity) d
    have hmono : (1 + |s.im|) ^ d ≤ (1 + |s.im|) ^ (d + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im]) (by linarith)
    have hp1 : 0 ≤ (1 + |s.im|) ^ (d + 1) := Real.rpow_nonneg (by positivity) _
    have hone : (1 : ℝ) ≤ (1 + |s.im|) ^ (d + 1) :=
      Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by linarith)
    have hK0 : 0 ≤ K * (b + 1) := by positivity
    by_cases h4 : s.re ≤ 4
    · have hfd := PrincipalNumerator.finiteDeletionRegularization_eq D.recipe s hre hne
      have h := hbd s h1 h4
      have heq : (s - 1) * D.zetaSCont s
          = PrincipalNumerator.finiteDeletionRegularization D.recipe s := hfd.symm
      rw [heq]
      have hrp : (2 + |s.im|) ^ d ≤ 2 ^ d * (1 + |s.im|) ^ d := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg s.im]) hd
      have h3 : B * (2 + |s.im|) ^ d ≤ B * (2 ^ d * (1 + |s.im|) ^ d) :=
        mul_le_mul_of_nonneg_left hrp hB.le
      have h4' : B * 2 ^ d * (1 + |s.im|) ^ d ≤ B * 2 ^ d * (1 + |s.im|) ^ (d + 1) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
      have h5 : (B * 2 ^ d + K * (b + 1)) * (1 + |s.im|) ^ (d + 1)
          = B * 2 ^ d * (1 + |s.im|) ^ (d + 1) + K * (b + 1) * (1 + |s.im|) ^ (d + 1) := by
        ring
      have h6 : 0 ≤ K * (b + 1) * (1 + |s.im|) ^ (d + 1) := mul_nonneg hK0 hp1
      nlinarith
    · have h := reg_right D b K hb0 hK.le (fun s hs => hKb s hs) s (by linarith [not_le.mp h4]) h2
      have hpow : (1 + |s.im|) ≤ (1 + |s.im|) ^ (d + 1) := by
        have := Real.rpow_le_rpow_of_exponent_le (x := 1 + |s.im|)
          (by linarith [abs_nonneg s.im]) (show (1 : ℝ) ≤ d + 1 by linarith)
        simpa using this
      have h7 : K * (b + 1) * (1 + |s.im|) ≤ K * (b + 1) * (1 + |s.im|) ^ (d + 1) :=
        mul_le_mul_of_nonneg_left hpow hK0
      have h8 : 0 ≤ B * 2 ^ d * (1 + |s.im|) ^ (d + 1) := by positivity
      have h9 : (B * 2 ^ d + K * (b + 1)) * (1 + |s.im|) ^ (d + 1)
          = B * 2 ^ d * (1 + |s.im|) ^ (d + 1) + K * (b + 1) * (1 + |s.im|) ^ (d + 1) := by
        ring
      nlinarith
  · refine ⟨K * (b + 1), 1, by positivity, by norm_num, ?_⟩
    intro s h1 h2 _
    have h := reg_right D b K hb0 hK.le (fun s hs => hKb s hs) s (by linarith [not_le.mp ha4]) h2
    rw [Real.rpow_one]
    exact h

end DedekindZetaZeroFree.Quantitative.PrincipalZetaStripGrowth

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.SecondBoxMajorant
section







namespace DedekindZetaZeroFree.Quantitative.PrincipalBox2Majorant

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel
  DedekindZetaZeroFree.Quantitative.PrincipalKernelDefinitions DedekindZetaZeroFree.Quantitative.EulerDomain MeasureTheory
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

private def hh (t : ℝ) : ℝ := (1 + |t|) ^ (-2 : ℝ)

private lemma hh_pos (t : ℝ) : 0 < hh t := Real.rpow_pos_of_pos (by positivity) _

private lemma hh_integrable : Integrable hh := by
  have := integrable_one_add_norm (E := ℝ) (μ := (volume : Measure ℝ)) (r := 2) (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [hh, Real.norm_eq_abs]

private lemma le_hh {f C t : ℝ} (h : (1 + |t|) ^ 2 * f ≤ C) : f ≤ |C| * hh t := by
  have hp : 0 < (1 + |t|) ^ 2 := by positivity
  have h1 : hh t = ((1 + |t|) ^ 2)⁻¹ := by
    unfold hh
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
  rw [h1, ← div_eq_mul_inv, le_div_iff₀ hp]
  linarith [le_abs_self C, mul_comm f ((1 + |t|) ^ 2)]

private def gaussShear (p : ℝ × ℝ) : ℝ := Real.exp (-(p.1 + p.2) ^ 2) * hh p.2

private lemma gaussShear_nonneg (p : ℝ × ℝ) : 0 ≤ gaussShear p :=
  mul_nonneg (Real.exp_pos _).le (hh_pos _).le

private lemma gaussShear_integrable : Integrable gaussShear := by
  have hg : Integrable (fun x : ℝ => Real.exp (-(x) ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have h1 : Integrable (fun p : ℝ × ℝ => hh p.1 * Real.exp (-(p.2) ^ 2)) :=
    hh_integrable.mul_prod hg
  have h2 := (measurePreserving_prod_add_swap (volume : Measure ℝ)
    (volume : Measure ℝ)).integrable_comp_of_integrable h1
  refine h2.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [Function.comp, gaussShear]
  rw [add_comm p.2 p.1, mul_comm]

private def tripleG (p : ℝ × ℝ × ℝ) : ℝ := gaussShear (p.1, p.2.2) * hh p.2.1

private lemma tripleG_nonneg (p : ℝ × ℝ × ℝ) : 0 ≤ tripleG p :=
  mul_nonneg (gaussShear_nonneg _) (hh_pos _).le

private lemma tripleG_integrable : Integrable tripleG := by
  have h : Integrable (fun q : (ℝ × ℝ) × ℝ => gaussShear q.1 * hh q.2) :=
    gaussShear_integrable.mul_prod hh_integrable
  have h1 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (Prod.swap : ℝ × ℝ → ℝ × ℝ))
      (volume : Measure (ℝ × ℝ × ℝ)) (volume : Measure (ℝ × ℝ × ℝ)) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod MeasureTheory.Measure.measurePreserving_swap
  have h2 := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ))
  have h3 := (h2.comp h1).integrable_comp_of_integrable h
  exact h3.congr (Filter.Eventually.of_forall fun p => rfl)

private lemma norm_kernel_principal (u : D.Row) (hq : D.q u = 1) (x y v Z : ℝ) (hZ : 0 < Z)
    (t : ℝ × ℝ × ℝ) :
    ‖kernelWith D (rowContLocal D) u ((x : ℂ) + (t.1 : ℂ) * Complex.I)
        ((y : ℂ) + (t.2.1 : ℂ) * Complex.I) ((v : ℂ) + (t.2.2 : ℂ) * Complex.I) Z‖ =
      Z ^ (Scales.kernelExponent x y v) * Real.exp ((x + v - 1) ^ 2) * Real.exp (-(t.1 + t.2.2) ^ 2) *
        ‖D.M ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ *
        ‖D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ *
        (‖D.zetaSCont (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))‖ *
          ‖D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ *
          ‖Hu D u ((x : ℂ) + (t.1 : ℂ) * Complex.I) ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)
            ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ *
          ‖D.Llam u ((x : ℂ) + (t.1 : ℂ) * Complex.I)‖⁻¹) := by
  have hqc : ((D.q u : ℝ) : ℂ) = 1 := by rw [hq]; simp
  have hZn : ‖(Z : ℂ) ^ (((Scales.xExponent / 2 : ℝ) : ℂ) + ((x : ℂ) + (t.1 : ℂ) * Complex.I) - 1 +
      (Scales.smoothingExponent : ℂ) * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I) +
      (Scales.yExponent : ℂ) * (((y : ℂ) + (t.2.1 : ℂ) * Complex.I) - 1))‖ = Z ^ (Scales.kernelExponent x y v) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hZ]
    congr 1
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.one_re, Complex.one_im]
    unfold Scales.kernelExponent
    ring
  have hEn : ‖Complex.exp ((((x : ℂ) + (t.1 : ℂ) * Complex.I) +
      ((v : ℂ) + (t.2.2 : ℂ) * Complex.I) - 1) ^ 2)‖ =
      Real.exp ((x + v - 1) ^ 2) * Real.exp (-(t.1 + t.2.2) ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.one_re, Complex.one_im]
    ring
  unfold kernelWith rowContLocal
  rw [hqc, Complex.one_cpow]
  simp only [norm_mul, norm_div, norm_one, hZn, hEn]
  rw [div_eq_mul_inv]
  ring

theorem kernel_majorant_paddedBox2 (u : D.Row) (hu : u.u = 1)
    (x₀ x₁ y₀ y₁ v₀ v₁ : ℝ)
    (hx : ∀ x ∈ Set.Icc x₀ x₁, Scales.rightLine - Scales.contourOffset / 2 ≤ x)
    (hy : ∀ y ∈ Set.Icc y₀ y₁, 9 / 10 - EulerDomain.pad ≤ y ∧ y ≠ 1)
    (hv : ∀ v ∈ Set.Icc v₀ v₁, 1 / 6 + Scales.contourOffset / 2 ≤ v) :
    ∃ g : ℝ × ℝ × ℝ → ℝ, Integrable g ∧ (∀ p, 0 ≤ g p) ∧
      ∀ x ∈ Set.Icc x₀ x₁, ∀ y ∈ Set.Icc y₀ y₁, ∀ v ∈ Set.Icc v₀ v₁, ∀ Z : ℝ, 2 ≤ Z →
        ∀ t : ℝ × ℝ × ℝ,
          ‖kernelWith D (rowContLocal D) u ((x : ℂ) + (t.1 : ℂ) * Complex.I)
              ((y : ℂ) + (t.2.1 : ℂ) * Complex.I) ((v : ℂ) + (t.2.2 : ℂ) * Complex.I) Z‖ ≤
            Z ^ (Scales.kernelExponent x y v) * g t := by
  have hq : D.q u = 1 := PrincipalResidueFormulas.q_principal D u hu
  have hd : Scales.contourOffset = 1 / 10000000 := rfl
  have hx1 : Scales.rightLine = 1 + Scales.contourOffset := rfl
  have hpad : EulerDomain.pad = 1 / 1000000 := rfl
  obtain ⟨Cz, hCz0, hCz⟩ := RightHeckeBounds.zetaSCont_norm_le_right D (1 + 3 * Scales.contourOffset)
    (by rw [hd]; norm_num)
  obtain ⟨Cl, hCl0, hCl⟩ := RightHeckeBounds.Llam_inv_norm_le_right D (1 + Scales.contourOffset / 2)
    (by rw [hd]; norm_num)
  obtain ⟨CH, hCH0, hCH⟩ := EulerSubpower.Hu_subpower D (1 / 100) (by norm_num) 1 one_pos
  obtain ⟨CM, hCM⟩ := D.M_vertical_decay (1 / 6) (max v₁ 1) (by norm_num)
    (le_trans (by norm_num) (le_max_right _ _)) 2
  obtain ⟨CL, B, hCL0, hCL⟩ : ∃ C B : ℝ, 0 < C ∧ ∀ σ t : ℝ, σ ∈ Set.Icc y₀ y₁ →
      ‖D.Lpsi u ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ B := by
    by_cases hyy : y₀ ≤ y₁
    · have h0 : 0 < y₀ := by
        have := (hy y₀ ⟨le_rfl, hyy⟩).1
        rw [hpad] at this
        linarith
      have h1 : (1 : ℝ) ∉ Set.Icc y₀ y₁ := fun h => (hy 1 h).2 rfl
      obtain ⟨C, B, hC, hb⟩ :=
        RightHeckeBounds.Lpsi_polynomial_growth_principal D u hu y₀ y₁ h0 hyy h1
      exact ⟨C, B, hC, fun σ t hσ => hb σ t hσ⟩
    · exact ⟨1, 0, one_pos, fun σ t hσ => absurd (le_trans hσ.1 hσ.2) hyy⟩
  obtain ⟨CW, hCW⟩ := D.W1Hat_vertical_decay (min y₀ 0) (max y₁ 0)
    (le_trans (min_le_right _ _) (le_max_right _ _)) (⌈B⌉₊ + 2)
  set K : ℝ := Real.exp ((|x₀| + |x₁| + |v₀| + |v₁| + 1) ^ 2) * |CM| * |CL * CW| *
    (Cz * CH * Cl) with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      (abs_nonneg _)) (mul_nonneg (mul_nonneg hCz0.le hCH0.le) hCl0.le)
  refine ⟨fun t => K * tripleG t, tripleG_integrable.const_mul _, fun t => ?_, ?_⟩
  · have := tripleG_nonneg t
    exact mul_nonneg hK0 this
  intro x hxI y hyI v hvI Z hZ2 t
  dsimp only
  have hZ0 : 0 < Z := by linarith
  have hx_lo : Scales.rightLine - Scales.contourOffset / 2 ≤ x := hx x hxI
  have hy_lo : 9 / 10 - EulerDomain.pad ≤ y := (hy y hyI).1
  have hv_lo : 1 / 6 + Scales.contourOffset / 2 ≤ v := hv v hvI
  have hxre : ((x : ℂ) + (t.1 : ℂ) * Complex.I).re = x := by simp
  have hyre : ((y : ℂ) + (t.2.1 : ℂ) * Complex.I).re = y := by simp
  have hvre : ((v : ℂ) + (t.2.2 : ℂ) * Complex.I).re = v := by simp
  have hyim : ((y : ℂ) + (t.2.1 : ℂ) * Complex.I).im = t.2.1 := by simp
  have hvim : ((v : ℂ) + (t.2.2 : ℂ) * Complex.I).im = t.2.2 := by simp
  have h6re : (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)).re = 6 * v := by simp
  have bZ : ‖D.zetaSCont (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))‖ ≤ Cz :=
    hCz _ (by rw [h6re]; rw [hd] at hv_lo ⊢; linarith)
  have bP : ‖D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ ≤ CL * (1 + |t.2.1|) ^ B :=
    hCL y t.2.1 hyI
  have bL : ‖D.Llam u ((x : ℂ) + (t.1 : ℂ) * Complex.I)‖⁻¹ ≤ Cl := by
    have := hCl u ((x : ℂ) + (t.1 : ℂ) * Complex.I) (by rw [hxre]; rw [hx1, hd] at hx_lo; linarith)
    rwa [norm_inv] at this
  have hmem : (((x : ℂ) + (t.1 : ℂ) * Complex.I, (y : ℂ) + (t.2.1 : ℂ) * Complex.I,
      (v : ℂ) + (t.2.2 : ℂ) * Complex.I) : Coordinates) ∈ OmegaStarMargin (1 / 100) := by
    simp only [OmegaStarMargin, Set.mem_setOf_eq]
    rw [hxre, hyre, hvre]
    rw [hx1, hd] at hx_lo
    rw [hpad] at hy_lo
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have bH : ‖Hu D u ((x : ℂ) + (t.1 : ℂ) * Complex.I) ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)
      ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ ≤ CH := by
    have := (hCH u _ hmem).2
    rwa [hq, Real.one_rpow, mul_one] at this
  have bM : ‖D.M ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ ≤ |CM| * hh t.2.2 := by
    have := hCM ((v : ℂ) + (t.2.2 : ℂ) * Complex.I) (by rw [hvre]; norm_num; linarith)
      (by rw [hvre]; exact le_trans hvI.2 (le_max_left _ _))
    rw [hvim] at this
    exact le_hh this
  have hWY : (1 + |t.2.1|) ^ (⌈B⌉₊ + 2) * ‖D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ ≤ CW := by
    have := hCW ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)
      (by rw [hyre]; exact le_trans (min_le_left _ _) hyI.1)
      (by rw [hyre]; exact le_trans hyI.2 (le_max_left _ _))
    rw [hyim] at this
    exact this
  have hLW : ‖D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ *
      ‖D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ ≤ |CL * CW| * hh t.2.1 := by
    have hp1 : (1 : ℝ) ≤ 1 + |t.2.1| := by linarith [abs_nonneg t.2.1]
    have hpB : (1 + |t.2.1|) ^ B ≤ (1 + |t.2.1|) ^ ⌈B⌉₊ := by
      calc (1 + |t.2.1|) ^ B ≤ (1 + |t.2.1|) ^ ((⌈B⌉₊ : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hp1 (Nat.le_ceil B)
        _ = _ := Real.rpow_natCast _ _
    have hL' : ‖D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ ≤
        CL * (1 + |t.2.1|) ^ ⌈B⌉₊ := bP.trans (mul_le_mul_of_nonneg_left hpB hCL0.le)
    have key : (1 + |t.2.1|) ^ 2 * (‖D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ *
        ‖D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖) ≤ CL * CW := by
      have h1 : ‖D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ *
          ‖D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ ≤
          CL * (1 + |t.2.1|) ^ ⌈B⌉₊ * ‖D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ :=
        mul_le_mul_of_nonneg_right hL' (norm_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 + |t.2.1|) ^ 2)
      have h3 : (1 + |t.2.1|) ^ 2 * (CL * (1 + |t.2.1|) ^ ⌈B⌉₊ *
          ‖D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖) =
          CL * ((1 + |t.2.1|) ^ (⌈B⌉₊ + 2) * ‖D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖) := by
        rw [pow_add]; ring
      have h4 := mul_le_mul_of_nonneg_left hWY hCL0.le
      linarith
    exact le_hh key
  have bE : Real.exp ((x + v - 1) ^ 2) ≤ Real.exp ((|x₀| + |x₁| + |v₀| + |v₁| + 1) ^ 2) := by
    apply Real.exp_le_exp.mpr
    have habs : -(|x₀| + |x₁| + |v₀| + |v₁| + 1) ≤ x + v - 1 ∧
        x + v - 1 ≤ |x₀| + |x₁| + |v₀| + |v₁| + 1 := by
      constructor <;> linarith [neg_abs_le x₀, neg_abs_le v₀, le_abs_self x₁, le_abs_self v₁,
        hxI.1, hxI.2, hvI.1, hvI.2, abs_nonneg x₀, abs_nonneg x₁, abs_nonneg v₀, abs_nonneg v₁]
    exact sq_le_sq' habs.1 habs.2
  have hZE : 0 ≤ Z ^ (Scales.kernelExponent x y v) := Real.rpow_nonneg hZ0.le _
  have hG0 : 0 ≤ Real.exp (-(t.1 + t.2.2) ^ 2) := (Real.exp_pos _).le
  have hP' : Z ^ (Scales.kernelExponent x y v) * Real.exp ((x + v - 1) ^ 2) * Real.exp (-(t.1 + t.2.2) ^ 2) ≤
      Z ^ (Scales.kernelExponent x y v) * Real.exp ((|x₀| + |x₁| + |v₀| + |v₁| + 1) ^ 2) *
        Real.exp (-(t.1 + t.2.2) ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bE hZE) hG0
  have hP'0 : 0 ≤ Z ^ (Scales.kernelExponent x y v) * Real.exp ((|x₀| + |x₁| + |v₀| + |v₁| + 1) ^ 2) *
      Real.exp (-(t.1 + t.2.2) ^ 2) :=
    mul_nonneg (mul_nonneg hZE (Real.exp_pos _).le) hG0
  have hPn : 0 ≤ Z ^ (Scales.kernelExponent x y v) * Real.exp ((x + v - 1) ^ 2) *
      Real.exp (-(t.1 + t.2.2) ^ 2) :=
    mul_nonneg (mul_nonneg hZE (Real.exp_pos _).le) hG0
  rw [norm_kernel_principal D u hq x y v Z hZ0 t]
  have hLc0 : 0 ≤ ‖D.Llam u ((x : ℂ) + (t.1 : ℂ) * Complex.I)‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
  have hA : (Z ^ (Scales.kernelExponent x y v) * Real.exp ((x + v - 1) ^ 2) * Real.exp (-(t.1 + t.2.2) ^ 2)) *
      ‖D.M ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ ≤
      (Z ^ (Scales.kernelExponent x y v) * Real.exp ((|x₀| + |x₁| + |v₀| + |v₁| + 1) ^ 2) *
        Real.exp (-(t.1 + t.2.2) ^ 2)) * (|CM| * hh t.2.2) :=
    (mul_le_mul_of_nonneg_right hP' (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left bM hP'0)
  have hC3 : ‖D.zetaSCont (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))‖ *
      ‖Hu D u ((x : ℂ) + (t.1 : ℂ) * Complex.I) ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)
        ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ * ‖D.Llam u ((x : ℂ) + (t.1 : ℂ) * Complex.I)‖⁻¹ ≤
      Cz * CH * Cl :=
    mul_le_mul (mul_le_mul bZ bH (norm_nonneg _) hCz0.le) bL hLc0
      (mul_nonneg hCz0.le hCH0.le)
  have hLn0 := norm_nonneg (D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I))
  have hWv0 := norm_nonneg (D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I))
  have hz0 := norm_nonneg (D.zetaSCont (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)))
  have hH0 := norm_nonneg (Hu D u ((x : ℂ) + (t.1 : ℂ) * Complex.I) ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)
        ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))
  have ha1 : 0 ≤ |CM| * hh t.2.2 := mul_nonneg (abs_nonneg _) (hh_pos _).le
  have ha2 : 0 ≤ |CL * CW| * hh t.2.1 := mul_nonneg (abs_nonneg _) (hh_pos _).le
  calc _ = (Z ^ (Scales.kernelExponent x y v) * Real.exp ((x + v - 1) ^ 2) * Real.exp (-(t.1 + t.2.2) ^ 2) *
        ‖D.M ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖) *
        (‖D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ *
          ‖D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖) *
        (‖D.zetaSCont (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))‖ *
          ‖Hu D u ((x : ℂ) + (t.1 : ℂ) * Complex.I) ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)
            ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ * ‖D.Llam u ((x : ℂ) + (t.1 : ℂ) * Complex.I)‖⁻¹) := by
        ring
    _ ≤ ((Z ^ (Scales.kernelExponent x y v) * Real.exp ((|x₀| + |x₁| + |v₀| + |v₁| + 1) ^ 2) *
          Real.exp (-(t.1 + t.2.2) ^ 2)) * (|CM| * hh t.2.2)) *
          (|CL * CW| * hh t.2.1) * (Cz * CH * Cl) :=
        mul_le_mul (mul_le_mul hA hLW (mul_nonneg hLn0 hWv0) (mul_nonneg hP'0 ha1)) hC3
          (mul_nonneg (mul_nonneg hz0 hH0) hLc0) (mul_nonneg (mul_nonneg hP'0 ha1) ha2)
    _ = Z ^ (Scales.kernelExponent x y v) * (K * tripleG t) := by
        rw [hK]
        simp only [tripleG, gaussShear]
        ring

end

end DedekindZetaZeroFree.Quantitative.PrincipalBox2Majorant

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.KernelHolomorphy
section










namespace DedekindZetaZeroFree.Quantitative.RowKernelHolomorphy

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory DedekindZetaZeroFree.Quantitative.PoissonKernel
  DedekindZetaZeroFree.Quantitative.DetectorHeight

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

private lemma exp_shift (x₀ δ r : ℝ) (h : |δ| ≤ r) :
    Real.exp (-(x₀ + δ) ^ 2) ≤
      Real.exp (r ^ 2) * (Real.exp (-(x₀ - r) ^ 2) + Real.exp (-(x₀ + r) ^ 2)) := by
  have h1 := abs_le.1 h
  rcases le_total 0 x₀ with hx | hx
  · have : -(x₀ + δ) ^ 2 ≤ r ^ 2 + -(x₀ - r) ^ 2 := by
      nlinarith [mul_nonneg hx (show 0 ≤ δ + r by linarith [h1.1]), sq_nonneg δ]
    calc Real.exp (-(x₀ + δ) ^ 2) ≤ Real.exp (r ^ 2 + -(x₀ - r) ^ 2) := Real.exp_le_exp.2 this
      _ = Real.exp (r ^ 2) * Real.exp (-(x₀ - r) ^ 2) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le
  · have : -(x₀ + δ) ^ 2 ≤ r ^ 2 + -(x₀ + r) ^ 2 := by
      nlinarith [mul_nonneg (neg_nonneg.2 hx) (show 0 ≤ r - δ by linarith [h1.2]), sq_nonneg δ]
    calc Real.exp (-(x₀ + δ) ^ 2) ≤ Real.exp (r ^ 2 + -(x₀ + r) ^ 2) := Real.exp_le_exp.2 this
      _ = Real.exp (r ^ 2) * Real.exp (-(x₀ + r) ^ 2) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (Real.exp_pos _).le) (Real.exp_pos _).le

private lemma pt_env (X X₀ a a₀ r' v s t1 t2 k : ℝ) (m w : ℂ) (hk : 0 ≤ k) (hr0 : 0 < r')
    (hr1 : r' ≤ 1) (hX : |X - X₀| ≤ 1) (ha : |a - a₀| ≤ r') :
    Real.exp ((X + v - 1) ^ 2 - (a + s) ^ 2) * ‖m‖ * ‖w‖ * (2 + |t1| + |t2| + |a|) ^ k ≤
      Real.exp ((|X₀| + |v| + 2) ^ 2 + 1) * 2 ^ k *
        (Real.exp ((X₀ + v - 1) ^ 2 - (a₀ + r' + s) ^ 2) * ‖m‖ * ‖w‖ *
            (2 + |t1| + |t2| + |a₀ + r'|) ^ k +
         Real.exp ((X₀ + v - 1) ^ 2 - (a₀ - r' + s) ^ 2) * ‖m‖ * ‖w‖ *
            (2 + |t1| + |t2| + |a₀ - r'|) ^ k) := by
  have ha' := abs_le.1 ha
  have hq : (X + v - 1) ^ 2 ≤ (|X₀| + |v| + 2) ^ 2 := by
    have h1 := abs_le.1 hX
    have h2 := neg_abs_le X₀
    have h3 := le_abs_self X₀
    have h4 := neg_abs_le v
    have h5 := le_abs_self v
    exact sq_le_sq' (by linarith) (by linarith)
  have hshift := exp_shift (a₀ + s) (a - a₀) r' ha
  have e1 : (a₀ + s) + (a - a₀) = a + s := by ring
  rw [e1] at hshift
  have hA : Real.exp (-((a₀ + s) - r') ^ 2) ≤ Real.exp ((X₀ + v - 1) ^ 2 - (a₀ - r' + s) ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg (X₀ + v - 1)])
  have hB : Real.exp (-((a₀ + s) + r') ^ 2) ≤ Real.exp ((X₀ + v - 1) ^ 2 - (a₀ + r' + s) ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg (X₀ + v - 1)])
  have hexp_r : Real.exp (r' ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by nlinarith)
  have h1 : Real.exp ((X + v - 1) ^ 2 - (a + s) ^ 2) ≤
      Real.exp ((|X₀| + |v| + 2) ^ 2 + 1) *
        (Real.exp ((X₀ + v - 1) ^ 2 - (a₀ + r' + s) ^ 2) +
          Real.exp ((X₀ + v - 1) ^ 2 - (a₀ - r' + s) ^ 2)) := by
    have hsum : Real.exp (-((a₀ + s) - r') ^ 2) + Real.exp (-((a₀ + s) + r') ^ 2) ≤
        Real.exp ((X₀ + v - 1) ^ 2 - (a₀ + r' + s) ^ 2) +
          Real.exp ((X₀ + v - 1) ^ 2 - (a₀ - r' + s) ^ 2) := by linarith
    calc Real.exp ((X + v - 1) ^ 2 - (a + s) ^ 2)
        = Real.exp ((X + v - 1) ^ 2) * Real.exp (-(a + s) ^ 2) := by
          rw [sub_eq_add_neg, Real.exp_add]
      _ ≤ Real.exp ((|X₀| + |v| + 2) ^ 2) * (Real.exp (r' ^ 2) *
            (Real.exp (-((a₀ + s) - r') ^ 2) + Real.exp (-((a₀ + s) + r') ^ 2))) :=
          mul_le_mul (Real.exp_le_exp.2 hq) hshift (Real.exp_pos _).le (Real.exp_pos _).le
      _ ≤ Real.exp ((|X₀| + |v| + 2) ^ 2) * (Real.exp (r' ^ 2) *
            (Real.exp ((X₀ + v - 1) ^ 2 - (a₀ + r' + s) ^ 2) +
              Real.exp ((X₀ + v - 1) ^ 2 - (a₀ - r' + s) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ ≤ Real.exp ((|X₀| + |v| + 2) ^ 2) * (Real.exp 1 *
            (Real.exp ((X₀ + v - 1) ^ 2 - (a₀ + r' + s) ^ 2) +
              Real.exp ((X₀ + v - 1) ^ 2 - (a₀ - r' + s) ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp_r
              (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) (Real.exp_pos _).le
      _ = _ := by rw [Real.exp_add]; ring
  have hPP : (2 + |t1| + |t2| + |a|) ^ k ≤ 2 ^ k * (2 + |t1| + |t2| + |a₀ + r'|) ^ k := by
    have hle : 2 + |t1| + |t2| + |a| ≤ 2 * (2 + |t1| + |t2| + |a₀ + r'|) := by
      have : |a| ≤ |a₀ + r'| + 2 :=
        abs_le.2 ⟨by linarith [neg_le_abs (a₀ + r')], by linarith [le_abs_self (a₀ + r')]⟩
      linarith [abs_nonneg t1, abs_nonneg t2, abs_nonneg (a₀ + r')]
    calc (2 + |t1| + |t2| + |a|) ^ k ≤ (2 * (2 + |t1| + |t2| + |a₀ + r'|)) ^ k :=
          Real.rpow_le_rpow (by positivity) hle hk
      _ = 2 ^ k * (2 + |t1| + |t2| + |a₀ + r'|) ^ k := Real.mul_rpow (by norm_num) (by positivity)
  have hPM : (2 + |t1| + |t2| + |a|) ^ k ≤ 2 ^ k * (2 + |t1| + |t2| + |a₀ - r'|) ^ k := by
    have hle : 2 + |t1| + |t2| + |a| ≤ 2 * (2 + |t1| + |t2| + |a₀ - r'|) := by
      have : |a| ≤ |a₀ - r'| + 2 :=
        abs_le.2 ⟨by linarith [neg_le_abs (a₀ - r')], by linarith [le_abs_self (a₀ - r')]⟩
      linarith [abs_nonneg t1, abs_nonneg t2, abs_nonneg (a₀ - r')]
    calc (2 + |t1| + |t2| + |a|) ^ k ≤ (2 * (2 + |t1| + |t2| + |a₀ - r'|)) ^ k :=
          Real.rpow_le_rpow (by positivity) hle hk
      _ = 2 ^ k * (2 + |t1| + |t2| + |a₀ - r'|) ^ k := Real.mul_rpow (by norm_num) (by positivity)
  have hK : 0 ≤ ‖m‖ * ‖w‖ := by positivity
  have heP : 0 ≤ Real.exp ((X₀ + v - 1) ^ 2 - (a₀ + r' + s) ^ 2) := (Real.exp_pos _).le
  have heM : 0 ≤ Real.exp ((X₀ + v - 1) ^ 2 - (a₀ - r' + s) ^ 2) := (Real.exp_pos _).le
  have hE : 0 ≤ Real.exp ((|X₀| + |v| + 2) ^ 2 + 1) := (Real.exp_pos _).le
  have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPP hK) heP
  have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPM hK) heM
  have hKP : 0 ≤ ‖m‖ * ‖w‖ * (2 + |t1| + |t2| + |a|) ^ k := by positivity
  calc Real.exp ((X + v - 1) ^ 2 - (a + s) ^ 2) * ‖m‖ * ‖w‖ * (2 + |t1| + |t2| + |a|) ^ k
      = Real.exp ((X + v - 1) ^ 2 - (a + s) ^ 2) *
          (‖m‖ * ‖w‖ * (2 + |t1| + |t2| + |a|) ^ k) := by ring
    _ ≤ (Real.exp ((|X₀| + |v| + 2) ^ 2 + 1) *
        (Real.exp ((X₀ + v - 1) ^ 2 - (a₀ + r' + s) ^ 2) +
          Real.exp ((X₀ + v - 1) ^ 2 - (a₀ - r' + s) ^ 2))) *
          (‖m‖ * ‖w‖ * (2 + |t1| + |t2| + |a|) ^ k) := mul_le_mul_of_nonneg_right h1 hKP
    _ = Real.exp ((|X₀| + |v| + 2) ^ 2 + 1) *
        (Real.exp ((X₀ + v - 1) ^ 2 - (a₀ + r' + s) ^ 2) * (‖m‖ * ‖w‖ * (2 + |t1| + |t2| + |a|) ^ k) +
         Real.exp ((X₀ + v - 1) ^ 2 - (a₀ - r' + s) ^ 2) * (‖m‖ * ‖w‖ * (2 + |t1| + |t2| + |a|) ^ k)) := by
          ring
    _ ≤ Real.exp ((|X₀| + |v| + 2) ^ 2 + 1) *
        (Real.exp ((X₀ + v - 1) ^ 2 - (a₀ + r' + s) ^ 2) *
            (‖m‖ * ‖w‖ * (2 ^ k * (2 + |t1| + |t2| + |a₀ + r'|) ^ k)) +
         Real.exp ((X₀ + v - 1) ^ 2 - (a₀ - r' + s) ^ 2) *
            (‖m‖ * ‖w‖ * (2 ^ k * (2 + |t1| + |t2| + |a₀ - r'|) ^ k))) := by
          apply mul_le_mul_of_nonneg_left _ hE
          linarith [a1, a2]
    _ = _ := by ring

private lemma wM_eq (η : ℂ) (v y : ℝ) (p : ℝ × ℝ) :
    WeightConvolution.weightModulus D η v y p =
      Real.exp ((η.re + v - 1) ^ 2 - (η.im + p.1) ^ 2) *
        ‖D.M ((v : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
        ‖D.W1Hat ((y : ℂ) + (p.2 : ℂ) * Complex.I)‖ := by
  unfold WeightConvolution.weightModulus
  rw [norm_mul, norm_mul, Complex.norm_exp]
  have hre : ((η + ((v : ℂ) + (p.1 : ℂ) * Complex.I) - 1) ^ 2).re =
      (η.re + v - 1) ^ 2 - (η.im + p.1) ^ 2 := by
    simp [pow_two] <;> ring
  rw [hre]

theorem differentiableOn_nested_integral (V : Set ℂ) (hV : IsOpen V) (G : ℂ → ℂ → ℂ → ℂ)
    (y v : ℝ) (hv : 0 < v)
    (hdiff : ∀ ξ ∈ V, ∀ s t : ℝ, DifferentiableAt ℂ
      (fun x : ℂ => G x ((y : ℂ) + (s : ℂ) * Complex.I) ((v : ℂ) + (t : ℂ) * Complex.I)) ξ)
    (hcont : ∀ ξ ∈ V, Continuous (fun p : ℝ × ℝ =>
      G ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I) ((v : ℂ) + (p.1 : ℂ) * Complex.I)))
    (hmaj : ∀ ξ₀ ∈ V, ∃ r : ℝ, 0 < r ∧ Metric.ball ξ₀ r ⊆ V ∧ ∃ C k : ℝ, 0 ≤ C ∧ 0 ≤ k ∧
      ∀ ξ ∈ Metric.ball ξ₀ r, ∀ p : ℝ × ℝ,
        ‖G ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I) ((v : ℂ) + (p.1 : ℂ) * Complex.I)‖ ≤
          C * WeightConvolution.weightModulus D ξ v y p *
            (2 + |p.1| + |p.2| + |ξ.im|) ^ k) :
    DifferentiableOn ℂ (fun ξ => comparisonVerticalIntegral y (fun w =>
      comparisonVerticalIntegral v (fun z => G ξ w z))) V := by
  classical
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℝ × ℝ → ℂ, ∀ ξ p, H ξ p =
      G ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I) ((v : ℂ) + (p.1 : ℂ) * Complex.I) :=
    ⟨fun ξ p => G ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I) ((v : ℂ) + (p.1 : ℂ) * Complex.I),
      fun _ _ => rfl⟩
  have hHf : ∀ ξ, H ξ = fun p : ℝ × ℝ =>
      G ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I) ((v : ℂ) + (p.1 : ℂ) * Complex.I) :=
    fun ξ => funext (hH ξ)
  have hdom : ∀ ξ₀ ∈ V, ∃ r : ℝ, 0 < r ∧ Metric.ball ξ₀ r ⊆ V ∧
      ∃ g : ℝ × ℝ → ℝ, Integrable g ∧ ∀ ξ ∈ Metric.ball ξ₀ r, ∀ p, ‖H ξ p‖ ≤ g p := by
    intro ξ₀ hξ₀
    obtain ⟨r, hr, hball, C, k, hC, hk, hb⟩ := hmaj ξ₀ hξ₀
    obtain ⟨C', -, hC'⟩ := WeightConvolution.weight_kernel_decay D v v y y ξ₀.re ξ₀.re hv
      le_rfl le_rfl le_rfl 1 k one_pos hk
    have hr' : 0 < min r 1 := lt_min hr one_pos
    obtain ⟨ξp, hpre, hpim⟩ : ∃ ξp : ℂ, ξp.re = ξ₀.re ∧ ξp.im = ξ₀.im + min r 1 :=
      ⟨⟨ξ₀.re, ξ₀.im + min r 1⟩, rfl, rfl⟩
    obtain ⟨ξm, hmre, hmim⟩ : ∃ ξm : ℂ, ξm.re = ξ₀.re ∧ ξm.im = ξ₀.im - min r 1 :=
      ⟨⟨ξ₀.re, ξ₀.im - min r 1⟩, rfl, rfl⟩
    have hIp := (hC' ξp hpre.ge hpre.le v y le_rfl le_rfl le_rfl le_rfl).1
    have hIm := (hC' ξm hmre.ge hmre.le v y le_rfl le_rfl le_rfl le_rfl).1
    refine ⟨min r 1, hr', (Metric.ball_subset_ball (min_le_left _ _)).trans hball,
      fun p => C * Real.exp ((|ξ₀.re| + |v| + 2) ^ 2 + 1) * 2 ^ k *
        (WeightConvolution.weightModulus D ξp v y p * (2 + |p.1| + |p.2| + |ξp.im|) ^ k +
         WeightConvolution.weightModulus D ξm v y p * (2 + |p.1| + |p.2| + |ξm.im|) ^ k),
      (hIp.add hIm).const_mul _, ?_⟩
    intro ξ hξ p
    have hd : ‖ξ - ξ₀‖ < min r 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hξ
    have hX : |ξ.re - ξ₀.re| ≤ 1 := by
      have := Complex.abs_re_le_norm (ξ - ξ₀)
      rw [Complex.sub_re] at this
      linarith [min_le_right r 1]
    have ha : |ξ.im - ξ₀.im| ≤ min r 1 := by
      have := Complex.abs_im_le_norm (ξ - ξ₀)
      rw [Complex.sub_im] at this
      linarith
    have hb' := hb ξ (Metric.ball_subset_ball (min_le_left _ _) hξ) p
    have hb'' : ‖H ξ p‖ ≤ C * WeightConvolution.weightModulus D ξ v y p *
        (2 + |p.1| + |p.2| + |ξ.im|) ^ k := by rw [hH]; exact hb'
    refine hb''.trans ?_
    beta_reduce
    have key := pt_env ξ.re ξ₀.re ξ.im ξ₀.im (min r 1) v p.1 p.1 p.2 k
      (D.M ((v : ℂ) + (p.1 : ℂ) * Complex.I)) (D.W1Hat ((y : ℂ) + (p.2 : ℂ) * Complex.I))
      hk hr' (min_le_right _ _) hX ha
    have key2 := mul_le_mul_of_nonneg_left key hC
    rw [wM_eq D ξ v y p, wM_eq D ξp v y p, wM_eq D ξm v y p, hpre, hpim, hmre, hmim]
    calc C * (Real.exp ((ξ.re + v - 1) ^ 2 - (ξ.im + p.1) ^ 2) *
          ‖D.M ((v : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
          ‖D.W1Hat ((y : ℂ) + (p.2 : ℂ) * Complex.I)‖) * (2 + |p.1| + |p.2| + |ξ.im|) ^ k
        = C * (Real.exp ((ξ.re + v - 1) ^ 2 - (ξ.im + p.1) ^ 2) *
          ‖D.M ((v : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
          ‖D.W1Hat ((y : ℂ) + (p.2 : ℂ) * Complex.I)‖ * (2 + |p.1| + |p.2| + |ξ.im|) ^ k) := by
          ring
      _ ≤ _ := key2
      _ = _ := by ring
  have hmeas : ∀ ξ ∈ V, AEStronglyMeasurable (H ξ) (volume : Measure (ℝ × ℝ)) := by
    intro ξ hξ
    rw [hHf ξ]
    exact (hcont ξ hξ).aestronglyMeasurable
  have hdiffp : ∀ p, DifferentiableOn ℂ (fun ξ => H ξ p) V := by
    intro p ξ hξ
    simp only [hH]
    exact (hdiff ξ hξ p.2 p.1).differentiableWithinAt
  have h2 := HolomorphicDominatedIntegral.differentiableOn_integral_prod_real hV hmeas hdiffp hdom
  have heq : ∀ ξ ∈ V, comparisonVerticalIntegral y (fun w =>
      comparisonVerticalIntegral v (fun z => G ξ w z)) =
        ((2 * (Real.pi : ℂ))⁻¹) ^ 2 * ∫ p, H ξ p := by
    intro ξ hξ
    have hint : Integrable (H ξ) :=
      HolomorphicDominatedIntegral.integrable_of_locally_dominated (μ := volume) hmeas hdom hξ
    have e0 : ∫ p, H ξ p = ∫ s : ℝ, ∫ t : ℝ, H ξ (t, s) := integral_prod_symm (H ξ) hint
    have e1 : ∫ s : ℝ, ∫ t : ℝ, H ξ (t, s) = ∫ s : ℝ, ∫ t : ℝ,
        G ξ ((y : ℂ) + (s : ℂ) * Complex.I) ((v : ℂ) + (t : ℂ) * Complex.I) := by
      simp only [hH]
    show (2 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, ((2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ,
      G ξ ((y : ℂ) + (s : ℂ) * Complex.I) ((v : ℂ) + (t : ℂ) * Complex.I)) = _
    rw [integral_const_mul, e0, e1]
    ring
  exact (h2.const_mul (((2 * (Real.pi : ℂ))⁻¹) ^ 2)).congr (fun ξ hξ => heq ξ hξ)

private lemma zpow_bound (Z : ℝ) (hZ : 0 < Z) (c x x₀ : ℝ) (hx : |x - x₀| ≤ 1) :
    Z ^ (c + x) ≤ Real.exp (|Real.log Z| * (|c| + |x₀| + 1)) := by
  rw [Real.rpow_def_of_pos hZ]
  apply Real.exp_le_exp.2
  calc Real.log Z * (c + x) ≤ |Real.log Z * (c + x)| := le_abs_self _
    _ = |Real.log Z| * |c + x| := abs_mul _ _
    _ ≤ |Real.log Z| * (|c| + |x₀| + 1) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have h1 := abs_add_le c x
        have h2 := abs_sub_abs_le_abs_sub x x₀
        linarith

private lemma K_norm_eq' (u : D.Row) (hq : 0 < D.q u) (ξ : ℂ) (v y : ℝ) (p : ℝ × ℝ) (Z : ℝ)
    (hZ : 0 < Z) :
    ‖K D u ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I) ((v : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ =
      Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * v + Scales.yExponent * (y - 1)) * D.q u ^ (-v) *
        WeightConvolution.weightModulus D ξ v y p *
        ‖rowFactor D u ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I)
          ((v : ℂ) + (p.1 : ℂ) * Complex.I)‖ := by
  unfold K kernelWith
  have hZc : (0 : ℝ) < Z := hZ
  have hqc : (0 : ℝ) < D.q u := hq
  have hre : ∀ A B C X E R : ℂ, A * B * C * X * E * R = A * E * (B * C * X) * R := by
    intro A B C X E R; ring
  have hkey : ∀ A E X R : ℂ, ‖A * E * X * R‖ = ‖A‖ * ‖E‖ * ‖X‖ * ‖R‖ := by
    intro A E X R; simp only [norm_mul]
  rw [hre, hkey]
  unfold WeightConvolution.weightModulus
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hZc, Complex.norm_cpow_eq_rpow_re_of_pos hqc]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im,
    Complex.natCast_re, Complex.natCast_im, Complex.ofReal_natCast]
  simp only [zero_mul, mul_zero, sub_zero, add_zero, zero_add, zero_sub]
  try ring_nf

theorem K_local_majorant (A_F : ℝ) (hconv : ConvexityExponent D A_F) (u : D.Row)
    (hu1 : u.toFrequency.u ≠ 1) (hq2 : 2 ≤ D.q u)
    (hent : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s = D.Lpsi u s)
    (Z : ℝ) (hZ : 0 < Z) (ξ₀ : ℂ) (h₀ : Scales.goodLine - EulerDomain.pad < ξ₀.re)
    (hL : D.Llam u ξ₀ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      (∀ ξ ∈ Metric.ball ξ₀ r, Scales.goodLine - EulerDomain.pad < ξ.re ∧ D.Llam u ξ ≠ 0) ∧
      ∃ C k : ℝ, 0 ≤ C ∧ 0 ≤ k ∧ ∀ ξ ∈ Metric.ball ξ₀ r, ∀ p : ℝ × ℝ,
        ‖K D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
            ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
          C * WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
            (2 + |p.1| + |p.2| + |ξ.im|) ^ k := by
  have hq0 : 0 < D.q u := by linarith
  have hxg0 : 0 < Scales.goodLine - EulerDomain.pad := by
    unfold Scales.goodLine EulerDomain.pad; norm_num
  have hy : Scales.wLine = 3 / 25 := by unfold Scales.wLine; norm_num
  have hLc : ContinuousAt (D.Llam u) ξ₀ :=
    (RowAnalyticContinuation.Llam_analyticOnNhd D u hu1 ξ₀ (by
      show 0 < ξ₀.re
      linarith)).continuousAt
  have hnorm : 0 < ‖D.Llam u ξ₀‖ := norm_pos_iff.2 hL
  obtain ⟨r₁, hr₁, hball₁⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ξ : ℂ, dist ξ ξ₀ < r₁ →
      ‖D.Llam u ξ₀‖ / 2 < ‖D.Llam u ξ‖ := by
    have := hLc.norm.eventually (lt_mem_nhds (show ‖D.Llam u ξ₀‖ / 2 < ‖D.Llam u ξ₀‖ by linarith))
    obtain ⟨e, he, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨e, he, fun ξ hξ => h hξ⟩
  have hr : 0 < min (min r₁ 1) (ξ₀.re - (Scales.goodLine - EulerDomain.pad)) :=
    lt_min (lt_min hr₁ one_pos) (by linarith)
  obtain ⟨C1, hC1, h1⟩ := RightHeckeBounds.zetaSCont_norm_le_right D (12 / 5) (by norm_num)
  obtain ⟨C2, hC2, h2⟩ := hconv.1 1 one_pos
  obtain ⟨C3, hC3, h3⟩ := EulerSubpower.Hu_subpower_paddedBoxes D 1 one_pos
  have hLpsi : ∀ w : ℂ, w.re = Scales.wLine →
      ‖D.Lpsi u w‖ ≤ C2 * D.q u ^ ((11 / 25 : ℝ) + 1) * (2 + |w.im|) ^ A_F := by
    intro w hw
    obtain ⟨g, hg, hgeq⟩ := hent
    have hw0 : 0 < w.re := by rw [hw, hy]; norm_num
    have e : D.Lpsi u w = g w :=
      (RowAnalyticContinuation.entire_eq_Lpsi D u hu1 hg hgeq w hw0).symm
    have hwe : w = ((Scales.wLine : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hw]
    have key := h2 u hu1 (D.q u) hq2 le_rfl (by linarith) g hg hgeq w.im
    calc ‖D.Lpsi u w‖ = ‖g (((Scales.wLine : ℝ) : ℂ) + (w.im : ℂ) * Complex.I)‖ := by
          rw [e, ← hwe]
      _ ≤ C2 * D.q u ^ ((11 / 25 : ℝ) + 1) * (2 + |w.im|) ^ A_F := by
          rw [hy]; exact key
  set c0 : ℝ := Scales.xExponent / 2 - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1) with hc0
  set Zbd : ℝ := Real.exp (|Real.log Z| * (|c0| + |ξ₀.re| + 1)) with hZbd
  set Cinv : ℝ := (‖D.Llam u ξ₀‖ / 2)⁻¹ with hCinv
  have hCinv0 : 0 < Cinv := inv_pos.2 (by linarith)
  have hZbd0 : 0 < Zbd := Real.exp_pos _
  refine ⟨min (min r₁ 1) (ξ₀.re - (Scales.goodLine - EulerDomain.pad)), hr, ?_,
    Zbd * D.q u ^ (-Scales.zLine) * (C1 * (C2 * D.q u ^ ((11 / 25 : ℝ) + 1)) * Cinv *
      (C3 * D.q u ^ (1 : ℝ))), max A_F 0, ?_, le_max_right _ _, ?_⟩
  · intro ξ hξ
    have hd : dist ξ ξ₀ < min (min r₁ 1) (ξ₀.re - (Scales.goodLine - EulerDomain.pad)) := hξ
    have h1' : dist ξ ξ₀ < r₁ := hd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hre : |ξ.re - ξ₀.re| ≤ dist ξ ξ₀ := by
      rw [dist_eq_norm]
      have := Complex.abs_re_le_norm (ξ - ξ₀)
      rwa [Complex.sub_re] at this
    have hr2 := min_le_right (min r₁ 1) (ξ₀.re - (Scales.goodLine - EulerDomain.pad))
    have hlt := (abs_le.1 hre).1
    refine ⟨by linarith, ?_⟩
    intro h0
    have := hball₁ ξ h1'
    rw [h0, norm_zero] at this
    linarith
  · positivity
  · intro ξ hξ p
    have hd : dist ξ ξ₀ < min (min r₁ 1) (ξ₀.re - (Scales.goodLine - EulerDomain.pad)) := hξ
    have h1' : dist ξ ξ₀ < r₁ := hd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h1'' : dist ξ ξ₀ < 1 := hd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hr2 := min_le_right (min r₁ 1) (ξ₀.re - (Scales.goodLine - EulerDomain.pad))
    have hre : |ξ.re - ξ₀.re| ≤ dist ξ ξ₀ := by
      rw [dist_eq_norm]
      have := Complex.abs_re_le_norm (ξ - ξ₀)
      rwa [Complex.sub_re] at this
    have hlt := (abs_le.1 hre).1
    have hxg : Scales.goodLine - EulerDomain.pad ≤ ξ.re := by linarith
    have hLξ : ‖(D.Llam u ξ)⁻¹‖ ≤ Cinv := by
      rw [norm_inv]
      exact inv_anti₀ (by linarith) (hball₁ ξ h1').le
    have hw : (((Scales.wLine : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I).re = Scales.wLine := by simp
    have hz : (((Scales.zLine : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I).re = Scales.zLine := by simp
    have him : (((Scales.wLine : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I).im = p.2 := by simp
    set w : ℂ := ((Scales.wLine : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I with hwdef
    set z : ℂ := ((Scales.zLine : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I with hzdef
    have hz1 : ‖D.zetaSCont (6 * z)‖ ≤ C1 := by
      apply h1
      have h6 : (6 * z).re = 6 * z.re := by simp [Complex.mul_re]
      rw [h6, hz]
      norm_num [Scales.zLine]
    have hmem : ((ξ, w, z) : EulerDomain.Coordinates) ∈ EulerDomain.paddedBoxes := by
      refine Or.inl (Or.inl ?_)
      refine ⟨hxg, ?_, ?_⟩
      · show 3 / 25 - EulerDomain.pad ≤ w.re
        rw [hw, hy]; unfold EulerDomain.pad; norm_num
      · show 2 / 5 - EulerDomain.pad ≤ z.re
        rw [hz]; unfold Scales.zLine EulerDomain.pad; norm_num
    have hHu : ‖EulerDomain.Hu D u ξ w z‖ ≤ C3 * D.q u ^ (1 : ℝ) := (h3 u _ hmem).2
    have hLp := hLpsi w hw
    rw [him] at hLp
    have e : ‖rowFactor D u ξ w z‖ =
        ‖D.zetaSCont (6 * z)‖ * ‖D.Lpsi u w‖ * ‖(D.Llam u ξ)⁻¹‖ * ‖EulerDomain.Hu D u ξ w z‖ := by
      unfold rowFactor
      simp only [div_eq_mul_inv, norm_mul]
    have hP : 0 ≤ (2 + |p.2|) ^ A_F := by positivity
    have hRb : ‖rowFactor D u ξ w z‖ ≤
        C1 * (C2 * D.q u ^ ((11 / 25 : ℝ) + 1) * (2 + |p.2|) ^ A_F) * Cinv *
          (C3 * D.q u ^ (1 : ℝ)) := by
      rw [e]
      have hA : 0 ≤ C1 * (C2 * D.q u ^ ((11 / 25 : ℝ) + 1) * (2 + |p.2|) ^ A_F) := by positivity
      have hB : 0 ≤ C1 * (C2 * D.q u ^ ((11 / 25 : ℝ) + 1) * (2 + |p.2|) ^ A_F) * Cinv := by
        positivity
      exact mul_le_mul (mul_le_mul (mul_le_mul hz1 hLp (norm_nonneg _) hC1.le) hLξ
        (norm_nonneg _) hA) hHu (norm_nonneg _) hB
    have hZe : Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1)) ≤
        Zbd := by
      have : Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1) =
          c0 + ξ.re := by rw [hc0]; ring
      rw [this]
      exact zpow_bound Z hZ c0 ξ.re ξ₀.re (hre.trans h1''.le)
    have hKn : ‖K D u ξ w z Z‖ =
        Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1)) *
          D.q u ^ (-Scales.zLine) * WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
          ‖rowFactor D u ξ w z‖ := K_norm_eq' D u hq0 ξ Scales.zLine Scales.wLine p Z hZ
    have hWn : 0 ≤ WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p := by
      unfold WeightConvolution.weightModulus; exact norm_nonneg _
    have hpoly : (2 + |p.2|) ^ A_F ≤ (2 + |p.1| + |p.2| + |ξ.im|) ^ (max A_F 0) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p.2]) (le_max_left _ _)).trans
        (Real.rpow_le_rpow (by positivity)
          (by linarith [abs_nonneg p.1, abs_nonneg ξ.im]) (le_max_right _ _))
    have hZ0 : 0 ≤ Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine +
        Scales.yExponent * (Scales.wLine - 1)) := Real.rpow_nonneg hZ.le _
    have hqz0 : 0 ≤ D.q u ^ (-Scales.zLine) := Real.rpow_nonneg hq0.le _
    have hR0 : 0 ≤ ‖rowFactor D u ξ w z‖ := norm_nonneg _
    have hCf : 0 ≤ C1 * (C2 * D.q u ^ ((11 / 25 : ℝ) + 1)) * Cinv * (C3 * D.q u ^ (1 : ℝ)) := by
      positivity
    rw [hKn]
    calc Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1)) *
          D.q u ^ (-Scales.zLine) * WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
          ‖rowFactor D u ξ w z‖
        ≤ Zbd * D.q u ^ (-Scales.zLine) * WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
          (C1 * (C2 * D.q u ^ ((11 / 25 : ℝ) + 1) * (2 + |p.2|) ^ A_F) * Cinv *
            (C3 * D.q u ^ (1 : ℝ))) := by
          apply mul_le_mul _ hRb hR0 (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZe hqz0) hWn
      _ = (Zbd * D.q u ^ (-Scales.zLine) * (C1 * (C2 * D.q u ^ ((11 / 25 : ℝ) + 1)) * Cinv *
            (C3 * D.q u ^ (1 : ℝ)))) *
          WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p * (2 + |p.2|) ^ A_F := by
          ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left hpoly
          positivity

end

end DedekindZetaZeroFree.Quantitative.RowKernelHolomorphy

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.DeletionMaskBounds
section







namespace DedekindZetaZeroFree.Quantitative.RawDeletionMask31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation
open DedekindZetaZeroFree.Quantitative.RawFixed
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem rawDeletionSet_subset (R : PrincipalMellin.ActualRecipe S η)
    (U : AllRowEuler.InitialSeparation.RawFrequency R.A) :
    RawHeckeRows.rawDeletionSet U ⊆
      (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) ∪
        Detector.exteriorFrequencyPrimeSupport F
          (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) U.u := by
  intro v hv
  by_cases hvS : v ∈ R.A.Sf
  · exact Or.inl (Finset.mem_coe.mpr hvS)
  · have hv' : U.ideal.val ≤ v.asIdeal := by
      rcases hv with h | h
      · exact absurd (Finset.mem_coe.mp h) hvS
      · exact h
    refine Or.inr ⟨by simpa only [Finset.mem_coe] using hvS, ?_⟩
    let M : Ideal R.A.R :=
      { carrier := {x | v.valuation F (x : F) < 1}
        zero_mem' := by simp
        add_mem' := by
          intro x y hx hy
          refine lt_of_le_of_lt (by
            simpa only [Subalgebra.coe_add] using
              Valuation.map_add (v.valuation F) (x : F) (y : F)) (max_lt hx hy)
        smul_mem' := by
          intro x y hy
          show v.valuation F ((x * y : R.A.R) : F) < 1
          have hx : v.valuation F (x : F) ≤ 1 := x.property v hvS
          have hxy : v.valuation F ((x * y : R.A.R) : F) =
              v.valuation F (x : F) * v.valuation F (y : F) := by
            rw [show ((x * y : R.A.R) : F) = (x : F) * (y : F) from by
              simp only [Subalgebra.coe_mul], map_mul]
          rw [hxy]
          exact (mul_le_of_le_one_left' hx).trans_lt hy }
    have hmapM : Ideal.map (algebraMap (𝓞 F) R.A.R) v.asIdeal ≤ M := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      change v.valuation F (((algebraMap (𝓞 F) R.A.R) x : R.A.R) : F) < 1
      rw [show (((algebraMap (𝓞 F) R.A.R) x : R.A.R) : F) = (x : F) from by
        simp only [Subalgebra.coe_algebraMap]]
      exact (v.valuation_lt_one_iff_mem (K := F) x).mpr hx
    have hspan : U.u ∈ R.A.extendIdeal U.ideal := by
      rw [← U.generates.2]
      exact Ideal.mem_span_singleton_self _
    have hmem : U.u ∈ Ideal.map (algebraMap (𝓞 F) R.A.R) v.asIdeal :=
      Ideal.map_mono hv' (by simpa [SArithmeticData.extendIdeal] using hspan)
    exact hmapM hmem

variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

theorem deletion_mask_subpower (σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Frequency D.recipe)
      (a : IsDedekindDomain.HeightOneSpectrum (𝓞 F) → ℂ),
      (∀ v ∈ RawHeckeRows.rawDeletionSet (FixedData.rawFrequency D u), ‖a v‖ ≤ 1) →
      ∀ s : ℂ, σ ≤ s.re →
        Detector.finiteEulerDeletionMask F
          (RawHeckeRows.rawDeletionSet (FixedData.rawFrequency D u)) a s ≠ 0 ∧
        ‖Detector.finiteEulerDeletionMask F
          (RawHeckeRows.rawDeletionSet (FixedData.rawFrequency D u)) a s‖ ≤
            C * frequencyNorm D.recipe u ^ ε ∧
        ‖(Detector.finiteEulerDeletionMask F
          (RawHeckeRows.rawDeletionSet (FixedData.rawFrequency D u)) a s)⁻¹‖ ≤
            C * frequencyNorm D.recipe u ^ ε := by
  obtain ⟨C, hC, hb⟩ := Detector.frequency_finite_euler_masks_subpower F
    (D.recipe.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    D.recipe.A.Sf.finite_toSet σ ε hσ hε
  refine ⟨C, hC, ?_⟩
  intro u a ha s hs
  have hu : (FixedData.rawFrequency D u).u ≠ 0 := (FixedData.rawFrequency D u).generates.1
  have hfreq : (Detector.frequencyNorm F
      (D.recipe.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
      (FixedData.rawFrequency D u).u : ℝ) = frequencyNorm D.recipe u := by
    rw [frequencyNorm, Detector.frequencyNorm, FixedData.rawFrequency_u D u]
    rfl
  obtain ⟨-, -, h⟩ := hb ((FixedData.rawFrequency D u).u) hu
  obtain ⟨hne, hnorm, hinv⟩ := h (RawHeckeRows.rawDeletionSet (FixedData.rawFrequency D u))
    (rawDeletionSet_subset D.recipe (FixedData.rawFrequency D u)) a s ha hs
  rw [hfreq] at hnorm hinv
  exact ⟨hne, hnorm, hinv⟩

theorem plus_mask_subpower (σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Frequency D.recipe) (s : ℂ), σ ≤ s.re →
      Detector.finiteEulerDeletionMask F
          (RawHeckeRows.rawDeletionSet (FixedData.rawFrequency D u))
          (fun v => (FixedData.primPlus D u).character v.asIdeal) s ≠ 0 ∧
        ‖Detector.finiteEulerDeletionMask F
          (RawHeckeRows.rawDeletionSet (FixedData.rawFrequency D u))
          (fun v => (FixedData.primPlus D u).character v.asIdeal) s‖ ≤
            C * frequencyNorm D.recipe u ^ ε ∧
        ‖(Detector.finiteEulerDeletionMask F
          (RawHeckeRows.rawDeletionSet (FixedData.rawFrequency D u))
          (fun v => (FixedData.primPlus D u).character v.asIdeal) s)⁻¹‖ ≤
            C * frequencyNorm D.recipe u ^ ε := by
  obtain ⟨C, hC, h⟩ := deletion_mask_subpower D σ ε hσ hε
  exact ⟨C, hC, fun u s hs => h u _ (fun v _ =>
    RayUnitary.ray_character_norm_le_one F (FixedData.primPlus D u).conductor
      (FixedData.primPlus D u).conductor_ne_zero (FixedData.primPlus D u).character
      v.asIdeal) s hs⟩

theorem minus_mask_subpower (σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Frequency D.recipe) (s : ℂ), σ ≤ s.re →
      Detector.finiteEulerDeletionMask F
          (RawHeckeRows.rawDeletionSet (FixedData.rawFrequency D u))
          (fun v => (FixedData.primMinus D u).character v.asIdeal) s ≠ 0 ∧
        ‖Detector.finiteEulerDeletionMask F
          (RawHeckeRows.rawDeletionSet (FixedData.rawFrequency D u))
          (fun v => (FixedData.primMinus D u).character v.asIdeal) s‖ ≤
            C * frequencyNorm D.recipe u ^ ε ∧
        ‖(Detector.finiteEulerDeletionMask F
          (RawHeckeRows.rawDeletionSet (FixedData.rawFrequency D u))
          (fun v => (FixedData.primMinus D u).character v.asIdeal) s)⁻¹‖ ≤
            C * frequencyNorm D.recipe u ^ ε := by
  obtain ⟨C, hC, h⟩ := deletion_mask_subpower D σ ε hσ hε
  exact ⟨C, hC, fun u s hs => h u _ (fun v _ =>
    RayUnitary.ray_character_norm_le_one F (FixedData.primMinus D u).conductor
      (FixedData.primMinus D u).conductor_ne_zero (FixedData.primMinus D u).character
      v.asIdeal) s hs⟩

end

end DedekindZetaZeroFree.Quantitative.RawDeletionMask31

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.FrequencyConvexity
section








namespace DedekindZetaZeroFree.Quantitative.RawSharpConvexity31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem plus_sharp_convexity :
    ∃ A_F : ℝ, 0 ≤ A_F ∧ ∀ σmin : ℝ, 0 < σmin → σmin ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
      ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
        ∀ σ : ℝ, σmin ≤ σ → σ ≤ 1 → ∀ t : ℝ,
          ‖(RawFixed.FixedData.pkg D).plus u ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * (frequencyNorm D.recipe u) ^ ((1 - σ) / 2 + ε) * (2 + |t|) ^ A_F := by
  obtain ⟨A, hA, H⟩ := RawPrimitiveGrowth31.primPlus_growth D
  refine ⟨A, hA, fun σmin hσmin hσmin1 ε hε => ?_⟩
  obtain ⟨C1, hC1, H1⟩ := H (ε / 2) (by linarith)
  obtain ⟨C2, hC2, H2⟩ := RawDeletionMask31.plus_mask_subpower D σmin (ε / 2) hσmin (by linarith)
  refine ⟨C1 * C2, mul_pos hC1 hC2, fun u hu σ hσ0 hσ1 t => ?_⟩
  have hq1 : (1 : ℝ) ≤ frequencyNorm D.recipe u :=
    RawFrequencyCount.one_le_frequencyNorm D.recipe u
  have hq0 : (0 : ℝ) < frequencyNorm D.recipe u := by linarith
  obtain ⟨g, hg, hgL⟩ := RowHeckeBridge.hecke_exists_entire D.recipe.A
    (RawFixed.FixedData.primPlus D u) ((RawFixed.FixedData.pkg D).nonprincipal u hu).1
  have hgI : ∀ s : ℂ, 1 < s.re →
      g s = Detector.idealLSeries F (RawFixed.FixedData.primPlus D u).character s := by
    intro s hs
    rw [hgL s (by linarith [hs]),
      RowHeckeBridge.hecke_eq_idealLSeries D.recipe.A (RawFixed.FixedData.primPlus D u)
        ((RawFixed.FixedData.pkg D).nonprincipal u hu).1 s hs]
  have hwre : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp; linarith
  have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  have hg1 := H1 u hu (frequencyNorm D.recipe u) hq1 (by linarith) g hg hgI σ (by linarith) hσ1 t
  have hm := (H2 u ((σ : ℂ) + (t : ℂ) * Complex.I) (by rw [hre]; exact hσ0)).2.1
  rw [RawHeckeIdentification31.plus_eq_hecke_mul_mask D u hu _ hwre, ← hgL _ hwre, norm_mul]
  have hpow : frequencyNorm D.recipe u ^ ((1 - σ) / 2 + ε / 2) *
      frequencyNorm D.recipe u ^ (ε / 2) = frequencyNorm D.recipe u ^ ((1 - σ) / 2 + ε) := by
    rw [← Real.rpow_add hq0]; congr 1; ring
  have hB : (0 : ℝ) ≤ (2 + |t|) ^ A := by positivity
  refine le_trans (mul_le_mul hg1 hm (norm_nonneg _)
    (mul_nonneg (mul_nonneg hC1.le (Real.rpow_nonneg hq0.le _)) hB)) (le_of_eq ?_)
  rw [← hpow]; ring

theorem plus_sharp_convexity_dyad :
    ∃ A_F : ℝ, 0 ≤ A_F ∧ ∀ σmin : ℝ, 0 < σmin → σmin ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
      ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
        ∀ U : ℝ, 2 ≤ U → U ≤ frequencyNorm D.recipe u → frequencyNorm D.recipe u < 2 * U →
        ∀ σ : ℝ, σmin ≤ σ → σ ≤ 1 → ∀ t : ℝ,
          ‖(RawFixed.FixedData.pkg D).plus u ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * U ^ ((1 - σ) / 2 + ε) * (2 + |t|) ^ A_F := by
  obtain ⟨A, hA, H⟩ := plus_sharp_convexity D
  refine ⟨A, hA, fun σmin hσmin hσmin1 ε hε => ?_⟩
  obtain ⟨C, hC, HC⟩ := H σmin hσmin hσmin1 ε hε
  refine ⟨C * 2 ^ (1 + ε), by positivity, fun u hu U hU hUq hq2 σ hσ0 hσ1 t => ?_⟩
  have hq0 : (0 : ℝ) < frequencyNorm D.recipe u := by linarith
  have hU0 : (0 : ℝ) ≤ U := by linarith
  have hexp0 : (0 : ℝ) ≤ (1 - σ) / 2 + ε := by linarith
  have hb := HC u hu σ hσ0 hσ1 t
  have h1 : frequencyNorm D.recipe u ^ ((1 - σ) / 2 + ε) ≤
      2 ^ (1 + ε) * U ^ ((1 - σ) / 2 + ε) := by
    calc frequencyNorm D.recipe u ^ ((1 - σ) / 2 + ε)
        ≤ (2 * U) ^ ((1 - σ) / 2 + ε) :=
          Real.rpow_le_rpow hq0.le (by linarith) hexp0
      _ = 2 ^ ((1 - σ) / 2 + ε) * U ^ ((1 - σ) / 2 + ε) :=
          Real.mul_rpow (by norm_num) hU0
      _ ≤ 2 ^ (1 + ε) * U ^ ((1 - σ) / 2 + ε) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hU0 _)
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hB : (0 : ℝ) ≤ (2 + |t|) ^ A := by positivity
  calc ‖(RawFixed.FixedData.pkg D).plus u ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ C * frequencyNorm D.recipe u ^ ((1 - σ) / 2 + ε) * (2 + |t|) ^ A := hb
    _ ≤ C * (2 ^ (1 + ε) * U ^ ((1 - σ) / 2 + ε)) * (2 + |t|) ^ A := by
        apply mul_le_mul_of_nonneg_right _ hB
        exact mul_le_mul_of_nonneg_left h1 hC.le
    _ = C * 2 ^ (1 + ε) * U ^ ((1 - σ) / 2 + ε) * (2 + |t|) ^ A := by ring

theorem minus_detector_line :
    ∃ A_F : ℝ, 0 ≤ A_F ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
        ∀ U : ℝ, 2 ≤ U → U ≤ frequencyNorm D.recipe u → frequencyNorm D.recipe u < 2 * U →
        ∀ g : ℂ → ℂ, Differentiable ℂ g →
          (∀ s : ℂ, 1 < s.re →
            g s = Detector.idealLSeries F (RawFixed.FixedData.primMinus D u).character s) →
          ∀ t : ℝ, ‖g (((1 / 100 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * U ^ ((99 / 200 : ℝ) + ε) * (2 + |t|) ^ A_F := by
  obtain ⟨A, hA, H⟩ := RawPrimitiveGrowth31.primMinus_growth D
  refine ⟨A, hA, fun ε hε => ?_⟩
  obtain ⟨C, hC, HC⟩ := H ε hε
  refine ⟨C, hC, fun u hu U hU hUq hq2 g hg h t => ?_⟩
  have hb := HC u hu U (by linarith) hq2 g hg h (1 / 100) (by norm_num) (by norm_num) t
  have e : (1 - (1 / 100 : ℝ)) / 2 = 99 / 200 := by norm_num
  rw [e] at hb
  exact hb

theorem minus_primitive_strip :
    ∃ A_F : ℝ, 0 ≤ A_F ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
        ∀ U : ℝ, 2 ≤ U → U ≤ frequencyNorm D.recipe u → frequencyNorm D.recipe u < 2 * U →
        ∀ g : ℂ → ℂ, Differentiable ℂ g →
          (∀ s : ℂ, 1 < s.re →
            g s = Detector.idealLSeries F (RawFixed.FixedData.primMinus D u).character s) →
          ∀ σ : ℝ, 4 / 5 ≤ σ → σ ≤ 4 → ∀ t : ℝ,
            ‖g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              C * U ^ ((1 : ℝ) / 10 + ε) * (2 + |t|) ^ A_F := by
  obtain ⟨A, hA, H⟩ := RawPrimitiveGrowth31.primMinus_strip_growth D
  refine ⟨A, hA, fun ε hε => ?_⟩
  obtain ⟨C, hC, HC⟩ := H ε hε
  refine ⟨C, hC, fun u hu U hU hUq hq2 g hg h σ h0 h1 t => ?_⟩
  exact HC u hu U (by linarith) hq2 g hg h σ h0 h1 t

theorem plus_strip_growth (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧ ∀ w : ℂ, Scales.wLine - EulerDomain.pad / 2 ≤ w.re →
      w.re ≤ 4 + EulerDomain.pad / 2 →
      ‖(RawFixed.FixedData.pkg D).plus u w‖ ≤ C * (2 + |w.im|) ^ A := by
  obtain ⟨A, C1, hA, hC1, H1⟩ := RawPrimitiveGrowth31.primPlus_fixed_strip D u hu
  have hq1 : (1 : ℝ) ≤ frequencyNorm D.recipe u :=
    RawFrequencyCount.one_le_frequencyNorm D.recipe u
  have hpos : (0 : ℝ) < Scales.wLine - EulerDomain.pad / 2 := by
    simp only [Scales.wLine, EulerDomain.pad]; norm_num
  obtain ⟨C2, hC2, H2⟩ := RawDeletionMask31.plus_mask_subpower D
    (Scales.wLine - EulerDomain.pad / 2) 1 hpos one_pos
  obtain ⟨g, hg, hgL⟩ := RowHeckeBridge.hecke_exists_entire D.recipe.A
    (RawFixed.FixedData.primPlus D u) ((RawFixed.FixedData.pkg D).nonprincipal u hu).1
  have hgI : ∀ s : ℂ, 1 < s.re →
      g s = Detector.idealLSeries F (RawFixed.FixedData.primPlus D u).character s := by
    intro s hs
    rw [hgL s (by linarith [hs]),
      RowHeckeBridge.hecke_eq_idealLSeries D.recipe.A (RawFixed.FixedData.primPlus D u)
        ((RawFixed.FixedData.pkg D).nonprincipal u hu).1 s hs]
  refine ⟨A, C1 * (C2 * frequencyNorm D.recipe u ^ (1 : ℝ)), hA,
    mul_pos hC1 (mul_pos hC2 (Real.rpow_pos_of_pos (by linarith) _)), fun w hw1 hw2 => ?_⟩
  have hwre : 0 < w.re := by linarith
  have hg1 := H1 g hg hgI w (by linarith)
  have hm := (H2 u w (by linarith)).2.1
  rw [RawHeckeIdentification31.plus_eq_hecke_mul_mask D u hu w hwre, ← hgL w hwre, norm_mul]
  refine le_trans (mul_le_mul hg1 hm (norm_nonneg _)
    (mul_nonneg hC1.le (by positivity))) (le_of_eq ?_)
  ring

end

end DedekindZetaZeroFree.Quantitative.RawSharpConvexity31

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.Poisson.FrequencyGammaShift
section







namespace DedekindZetaZeroFree.Quantitative.RawDetectorShift31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open scoped Classical
open Set Filter MeasureTheory Complex
open scoped Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

private lemma detector_entire_bounded (F : Type) [Field F] [NumberField F] (U : ℝ)
    (ω : Detector.PrimitiveFrequencyCharacter F) :
    Differentiable ℂ (DetectorDef.D F U ω.character) ∧
    ∃ N : ℝ, 0 < N ∧ ∀ z : ℂ, 0 ≤ z.re → ‖DetectorDef.D F U ω.character z‖ ≤ N := by
  let X : ℝ := U ^ DetectorDef.qExp
  let T := (Detector.ideals_bounded_norm_finite F X).toFinset
  have he (z : ℂ) : DetectorDef.D F U ω.character z = ∑ d ∈ T,
      (if d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ X then
        (Detector.idealMoebius F d : ℂ) * ω.character d *
          (Ideal.absNorm d : ℂ) ^ (-z) else 0) := by
    unfold DetectorDef.D
    apply finsum_eq_sum_of_support_subset
    intro d hd
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hn
    exact hd (if_neg hn)
  have hdiff : Differentiable ℂ (DetectorDef.D F U ω.character) := by
    have : DetectorDef.D F U ω.character = fun z => ∑ d ∈ T,
      (if d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ X then
        (Detector.idealMoebius F d : ℂ) * ω.character d *
          (Ideal.absNorm d : ℂ) ^ (-z) else 0) := funext he
    rw [this]
    apply Differentiable.fun_sum
    intro d hd
    by_cases hn : d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ X
    · simp only [if_pos hn]
      apply Differentiable.const_mul
      apply Differentiable.const_cpow differentiable_id.neg
      left
      exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr hn.1
    · simp only [if_neg hn]
      exact differentiable_const _
  refine ⟨hdiff, (T.card : ℝ) + 1, by positivity, fun z hz => ?_⟩
  rw [he z]
  calc ‖∑ d ∈ T, (if d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ X then
        (Detector.idealMoebius F d : ℂ) * ω.character d *
          (Ideal.absNorm d : ℂ) ^ (-z) else 0)‖
      ≤ ∑ d ∈ T, ‖(if d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ X then
        (Detector.idealMoebius F d : ℂ) * ω.character d *
          (Ideal.absNorm d : ℂ) ^ (-z) else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ T, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d _
        by_cases hn : d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ X
        · rw [if_pos hn]
          have hnpos : 0 < Ideal.absNorm d :=
            Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hn.1)
          have hn1 : (1 : ℝ) ≤ (Ideal.absNorm d : ℝ) := by exact_mod_cast hnpos
          have hμ : ‖(Detector.idealMoebius F d : ℂ)‖ ≤ 1 := by
            unfold Detector.idealMoebius UniqueFactorizationMonoid.moebius
            split <;> simp [Int.cast_pow]
          have hω := RayUnitary.ray_character_norm_le_one F _ ω.conductor_ne_zero ω.character d
          have hpow : ‖(Ideal.absNorm d : ℂ) ^ (-z)‖ ≤ 1 := by
            rw [Complex.norm_natCast_cpow_of_pos hnpos]
            simp only [Complex.neg_re]
            exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
          rw [norm_mul, norm_mul]
          have h := mul_le_mul (mul_le_mul hμ hω (norm_nonneg _) zero_le_one) hpow
            (norm_nonneg _) (by norm_num)
          simpa using h
        · rw [if_neg hn]
          simp
    _ = T.card := by simp
    _ ≤ (T.card : ℝ) + 1 := by linarith

private theorem contour_core
    (AD : SArithmeticData F) (ω : Detector.PrimitiveFrequencyCharacter F)
    (hnp : ¬ ω.character.IsPrincipal)
    (U : ℝ) (hU : 2 ≤ U)
    (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hgs : ∀ z : ℂ, 1 < z.re →
      g z = Detector.idealLSeries F ω.character z)
    (β γ : ℝ) (hβ : DetectorDef.σ₀ ≤ β) (hβ1 : β ≤ 1)
    (hz : DetectorDef.IsLZero (ω) ((β : ℂ) + (γ : ℂ) * Complex.I)) :
    let s : ℂ := (β : ℂ) + (γ : ℂ) * Complex.I
    let f : ℂ → ℂ := fun v =>
      g (s + v) * DetectorDef.D F U ω.character (s + v)
    let X : ℝ := U ^ DetectorDef.r
    let a : ℝ := DetectorDef.c - β
    MeasureTheory.Integrable (fun t : ℝ =>
      Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) *
        f ((a : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)) ∧
    MeasureTheory.Integrable (fun t : ℝ =>
      Complex.Gamma (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        f (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ∧
    (∫ t : ℝ, Complex.Gamma (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        f (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
    (∫ t : ℝ, Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) *
        f ((a : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨C0, hC0, hnorm⟩ : ∃ C0 : ℝ, 0 < C0 ∧
      (Ideal.absNorm ω.conductor : ℝ) ≤ C0 * U :=
    ⟨(Ideal.absNorm ω.conductor : ℝ) + 1, by positivity, by
      have := Nat.cast_nonneg (α := ℝ) (Ideal.absNorm ω.conductor)
      nlinarith⟩
  obtain ⟨A, hA, hbridge⟩ := detector_convexity_bridge F
    (primitive12_totallyComplex F AD.zeta12 AD.primitive_zeta12)
    C0 hC0
  obtain ⟨K, hK, hKb⟩ := hbridge 1 one_pos
  intro s f X a
  have hsre : s.re = β := by simp [s]
  have hsim : s.im = γ := by simp [s]
  have hc : DetectorDef.c = 1 / 100 := rfl
  have hσ : DetectorDef.σ₀ = 22 / 25 := rfl
  have ha1 : -1 < a := by simp only [a]; rw [hc]; linarith
  have ha0 : a < 0 := by simp only [a]; rw [hc]; rw [hσ] at hβ; linarith
  have hUp : 0 < U := by linarith
  have hXp : 0 < X := Real.rpow_pos_of_pos hUp _
  obtain ⟨hdiff, Nd, hNd, hNdb⟩ := detector_entire_bounded F U ω
  have hgL : ∀ w : ℂ, 0 < w.re → g w = (RowHeckeBridge.hecke AD ω hnp).L w :=
    RowHeckeBridge.entire_eq_hecke AD ω hnp hg hgs
  have hg0 : g s = 0 := by
    obtain ⟨hre, g', hg'an, hg'ser, hg's⟩ := hz
    have h1 := RowHeckeBridge.eq_hecke_of_analyticOn AD ω hnp hg'an hg'ser s hre
    rw [hgL s hre, ← h1]
    exact hg's
  have hf0 : f 0 = 0 := by
    show g (s + 0) * DetectorDef.D F U ω.character (s + 0) = 0
    rw [add_zero, hg0, zero_mul]
  have hfd : Differentiable ℂ f :=
    (hg.comp ((differentiable_const s).add differentiable_id)).mul
      (hdiff.comp ((differentiable_const s).add differentiable_id))
  have hbound (σ : ℝ) (hσ' : σ ∈ Set.Icc a (2:ℝ)) (t : ℝ) :
      ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (K * U ^ ((1 : ℝ) / 2 + 1) * Nd) * (2 + |γ + t|) ^ A := by
    have hre : (s + ((σ : ℂ) + (t : ℂ) * Complex.I)).re = β + σ := by simp [hsre]
    have him : (s + ((σ : ℂ) + (t : ℂ) * Complex.I)).im = γ + t := by simp [hsim]
    have hr1 : (3 / 1000 : ℝ) ≤ β + σ := by
      have := hσ'.1
      simp only [a] at this
      rw [hc] at this
      linarith
    have hr2 : β + σ ≤ 4 := by linarith [hσ'.2]
    have hkl := (hKb U hU ω.conductor ω.conductor_ne_zero
      ω.character ω.primitive hnorm
      (s + ((σ : ℂ) + (t : ℂ) * Complex.I)) (by rw [hre]; exact hr1)
      (by rw [hre]; exact hr2)).1 hnp (RowHeckeBridge.hecke AD ω hnp)
    rw [him] at hkl
    have hkl' : ‖g (s + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        K * U ^ ((1 : ℝ) / 2 + 1) * (2 + |γ + t|) ^ A := by
      rw [hgL _ (by rw [hre]; linarith)]
      exact hkl
    have hdl := hNdb (s + ((σ : ℂ) + (t : ℂ) * Complex.I)) (by rw [hre]; linarith)
    calc ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        = ‖g (s + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ *
          ‖DetectorDef.D F U ω.character (s + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ :=
          norm_mul _ _
      _ ≤ (K * U ^ ((1 : ℝ) / 2 + 1) * (2 + |γ + t|) ^ A) * Nd :=
          mul_le_mul hkl' hdl (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hGrowth : ∃ M B : ℝ, 0 < M ∧ 0 ≤ B ∧
      ∀ σ : ℝ, σ ∈ Set.Icc a (2:ℝ) → ∀ t : ℝ,
        ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * (2 + |t|) ^ B := by
    refine ⟨K * U ^ ((1 : ℝ) / 2 + 1) * Nd * (2 + |γ|) ^ A, A, by positivity, hA, ?_⟩
    intro σ hσ' t
    have ht : 2 + |γ + t| ≤ (2 + |γ|) * (2 + |t|) := by
      nlinarith [abs_add_le γ t, abs_nonneg γ, abs_nonneg t,
        mul_nonneg (abs_nonneg γ) (abs_nonneg t)]
    calc
      _ ≤ (K * U ^ ((1 : ℝ) / 2 + 1) * Nd) * (2 + |γ + t|) ^ A := hbound σ hσ' t
      _ ≤ (K * U ^ ((1 : ℝ) / 2 + 1) * Nd) * ((2 + |γ|) * (2 + |t|)) ^ A := by
        gcongr
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  exact GammaZeroContour.gamma_zero_contour_generic a (2:ℝ) X f ha1 ha0 (by linarith) hXp hfd.differentiableOn
    hf0 hGrowth

theorem gamma_zero_contour_raw
    (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (U : ℝ) (hU : 2 ≤ U) (hUq : U ≤ frequencyNorm D.recipe u)
    (hUq2 : frequencyNorm D.recipe u < 2 * U)
    (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hgs : ∀ z : ℂ, 1 < z.re →
      g z = Detector.idealLSeries F (RawFixed.FixedData.primMinus D u).character z)
    (β γ : ℝ) (hβ : DetectorDef.σ₀ ≤ β) (hβ1 : β ≤ 1)
    (hz : DetectorDef.IsLZero (RawFixed.FixedData.primMinus D u) ((β : ℂ) + (γ : ℂ) * Complex.I)) :
    let s : ℂ := (β : ℂ) + (γ : ℂ) * Complex.I
    let f : ℂ → ℂ := fun v =>
      g (s + v) * DetectorDef.D F U (RawFixed.FixedData.primMinus D u).character (s + v)
    let X : ℝ := U ^ DetectorDef.r
    let a : ℝ := DetectorDef.c - β
    MeasureTheory.Integrable (fun t : ℝ =>
      Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) *
        f ((a : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)) ∧
    MeasureTheory.Integrable (fun t : ℝ =>
      Complex.Gamma (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        f (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ∧
    (∫ t : ℝ, Complex.Gamma (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        f (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
    (∫ t : ℝ, Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) *
        f ((a : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  exact contour_core D.recipe.A (RawFixed.FixedData.primMinus D u)
    (RawFixed.FixedData.prim_nonprincipal D u hu).2 U hU g hg hgs β γ hβ hβ1 hz

theorem shifted_gamma_norm :
    ∃ A_F : ℝ, 0 ≤ A_F ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
        ∀ U : ℝ, 2 ≤ U → U ≤ frequencyNorm D.recipe u → frequencyNorm D.recipe u < 2 * U →
        ∀ g : ℂ → ℂ, Differentiable ℂ g →
        (∀ z : ℂ, 1 < z.re →
          g z = Detector.idealLSeries F (RawFixed.FixedData.primMinus D u).character z) →
        ∀ β γ : ℝ, DetectorDef.σ₀ ≤ β → β ≤ 1 →
          ‖∫ t : ℝ,
              Complex.Gamma (((DetectorDef.c - β : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              (g (((β : ℂ) + (γ : ℂ) * Complex.I) +
                    (((DetectorDef.c - β : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
                DetectorDef.D F U (RawFixed.FixedData.primMinus D u).character
                  (((β : ℂ) + (γ : ℂ) * Complex.I) +
                    (((DetectorDef.c - β : ℝ) : ℂ) + (t : ℂ) * Complex.I))) *
              ((U ^ DetectorDef.r : ℝ) : ℂ) ^
                (((DetectorDef.c - β : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * U ^ (DetectorDef.qExp * (1 - DetectorDef.c) + (1 - DetectorDef.c) / 2 +
                DetectorDef.r * (DetectorDef.c - β) + ε) * (2 + |γ|) ^ A_F := by
  obtain ⟨A, hA, hconv⟩ := RawSharpConvexity31.minus_detector_line D
  obtain ⟨Ci, hCi, hinv⟩ := DetectorInverseBound.detector_inverse_bound F
  obtain ⟨CA, hCA, hmom⟩ := GammaShiftNorm.gamma_moment_shift A hA
  refine ⟨A, hA, fun ε hε => ?_⟩
  obtain ⟨Cc, hCc, hc⟩ := hconv ε hε
  refine ⟨Ci * Cc * CA, by positivity, ?_⟩
  intro u hu U hU hUq hUq2 g hg hgs β γ hβ hβ1
  have hcv : DetectorDef.c = 1 / 100 := rfl
  have hσ : DetectorDef.σ₀ = 22 / 25 := rfl
  rw [hσ] at hβ
  have hU0 : 0 < U := by linarith
  set a : ℝ := DetectorDef.c - β with ha
  have haI : a ∈ Set.Icc (-(99 / 100 : ℝ)) (-(87 / 100 : ℝ)) := by
    rw [ha, hcv]; constructor <;> linarith
  obtain ⟨hint, hle⟩ := hmom a haI γ
  set E : ℝ := DetectorDef.qExp * (1 - DetectorDef.c)
  have hpt : ∀ t : ℝ, ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) *
      (g (((β : ℂ) + (γ : ℂ) * Complex.I) + ((a : ℂ) + (t : ℂ) * Complex.I)) *
        DetectorDef.D F U (RawFixed.FixedData.primMinus D u).character (((β : ℂ) + (γ : ℂ) * Complex.I) +
          ((a : ℂ) + (t : ℂ) * Complex.I))) *
      ((U ^ DetectorDef.r : ℝ) : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (Ci * Cc * U ^ (E + (1 - DetectorDef.c) / 2 + DetectorDef.r * a + ε)) *
        (‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |γ + t|) ^ A) := by
    intro t
    have hs : ((β : ℂ) + (γ : ℂ) * Complex.I) + ((a : ℂ) + (t : ℂ) * Complex.I) =
        ((1 / 100 : ℝ) : ℂ) + ((γ + t : ℝ) : ℂ) * Complex.I := by
      rw [ha, hcv]; push_cast; ring
    have hs' : ((β : ℂ) + (γ : ℂ) * Complex.I) + ((a : ℂ) + (t : ℂ) * Complex.I) =
        ((DetectorDef.c : ℝ) : ℂ) + ((γ + t : ℝ) : ℂ) * Complex.I := by
      rw [hs, hcv]
    rw [hs']
    have h1 := hc u hu U hU hUq hUq2 g hg hgs (γ + t)
    rw [← hcv] at h1
    have h2 := hinv U hU (γ + t) (RawFixed.FixedData.primMinus D u)
    have hX : ‖((U ^ DetectorDef.r : ℝ) : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)‖ =
        U ^ (DetectorDef.r * a) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (Real.rpow_pos_of_pos hU0 _)]
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_self,
        add_zero]
      rw [← Real.rpow_mul hU0.le]
    have hexp : U ^ (E + (1 - DetectorDef.c) / 2 + DetectorDef.r * a + ε) =
        U ^ E * U ^ ((99 / 200 : ℝ) + ε) * U ^ (DetectorDef.r * a) := by
      rw [← Real.rpow_add hU0, ← Real.rpow_add hU0]
      congr 1
      rw [hcv]; ring
    rw [hexp, norm_mul, norm_mul, norm_mul, hX]
    have hG := norm_nonneg (Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I))
    have hP : 0 ≤ (2 + |γ + t|) ^ A := by positivity
    have hX0 : 0 ≤ U ^ (DetectorDef.r * a) := by positivity
    calc _ ≤ ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ *
          ((Cc * U ^ ((99 / 200 : ℝ) + ε) * (2 + |γ + t|) ^ A) * (Ci * U ^ E)) *
          U ^ (DetectorDef.r * a) := by
          gcongr
      _ = _ := by ring
  have hmeas : Integrable (fun t : ℝ =>
      (Ci * Cc * U ^ (E + (1 - DetectorDef.c) / 2 + DetectorDef.r * a + ε)) *
        (‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |γ + t|) ^ A)) :=
    hint.const_mul _
  refine (norm_integral_le_of_norm_le hmeas (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_const_mul]
  have hK : 0 ≤ Ci * Cc * U ^ (E + (1 - DetectorDef.c) / 2 + DetectorDef.r * a + ε) := by
    positivity
  calc _ ≤ (Ci * Cc * U ^ (E + (1 - DetectorDef.c) / 2 + DetectorDef.r * a + ε)) *
        (CA * (2 + |γ|) ^ A) := mul_le_mul_of_nonneg_left hle hK
    _ = _ := by ring

theorem detector_shift :
    ∃ A_F : ℝ, 0 ≤ A_F ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
        ∀ U : ℝ, 2 ≤ U → U ≤ frequencyNorm D.recipe u → frequencyNorm D.recipe u < 2 * U →
        ∀ β γ : ℝ, DetectorDef.σ₀ ≤ β → β ≤ 1 →
          DetectorDef.IsLZero (RawFixed.FixedData.primMinus D u)
            ((β : ℂ) + (γ : ℂ) * Complex.I) →
          ‖DetectorShift.smoothedSum F U β γ (RawFixed.FixedData.primMinus D u)‖ ≤
            C * U ^ (-(3 / 1250 : ℝ) + ε) * (2 + |γ|) ^ A_F := by
  obtain ⟨A, hA, hshift⟩ := shifted_gamma_norm D
  refine ⟨A, hA, fun ε hε => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hshift ε hε
  refine ⟨C, hC, ?_⟩
  intro u hu U hU hUq hUq2 β γ hβ hβ1 hz0
  have hz1 := hz0
  have hnp : ¬ (RawFixed.FixedData.primMinus D u).character.IsPrincipal :=
    (RawFixed.FixedData.prim_nonprincipal D u hu).2
  have hσ : DetectorDef.σ₀ = (22 / 25 : ℝ) := rfl
  have hβ22 : (22 / 25 : ℝ) ≤ β := by
    have h := hβ
    rw [hσ] at h
    exact h
  have hU0 : (0 : ℝ) < U := by linarith
  have hU1 : (1 : ℝ) ≤ U := by linarith

  obtain ⟨G, hGdiff, hGL⟩ := RowHeckeBridge.hecke_exists_entire D.recipe.A (RawFixed.FixedData.primMinus D u) hnp
  have hGs : ∀ z : ℂ, 1 < z.re →
      G z = Detector.idealLSeries F (RawFixed.FixedData.primMinus D u).character z := by
    intro z hz
    rw [hGL z (by linarith), RowHeckeBridge.hecke_eq_idealLSeries D.recipe.A (RawFixed.FixedData.primMinus D u) hnp z hz]
  obtain ⟨hre, g, hgan, hgs, hg0⟩ := hz0
  have hre' : 0 < ((β : ℂ) + (γ : ℂ) * Complex.I).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]
    linarith
  have hGz : G ((β : ℂ) + (γ : ℂ) * Complex.I) = 0 := by
    rw [hGL _ hre', ← RowHeckeBridge.eq_hecke_of_analyticOn D.recipe.A (RawFixed.FixedData.primMinus D u) hnp hgan
      hgs _ hre', hg0]

  have hzc := gamma_zero_contour_raw D u hu U hU hUq hUq2 G hGdiff hGs β γ hβ hβ1 hz1
  have hbnd := hbound u hu U hU hUq hUq2 G hGdiff hGs β γ hβ hβ1

  obtain ⟨_, _, hid⟩ := DetectorMellin.detector_mellin_identity F U hU (RawFixed.FixedData.primMinus D u) hnp β
    ⟨hβ, hβ1⟩ γ 2 (by norm_num)
  have hS : DetectorShift.smoothedSum F U β γ (RawFixed.FixedData.primMinus D u) =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, DetectorMellin.mellinIntegrand F U (RawFixed.FixedData.primMinus D u) β γ
        (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := hid

  have hcp : ∀ v : ℂ, (U : ℂ) ^ ((DetectorDef.r : ℂ) * v) =
      (((U ^ DetectorDef.r : ℝ)) : ℂ) ^ v := by
    intro v
    rw [Complex.ofReal_cpow hU0.le, ← Complex.cpow_mul]
    all_goals
      rw [← Complex.ofReal_log hU0.le, ← Complex.ofReal_mul, Complex.ofReal_im]
      linarith [Real.pi_pos]
  have hpt : ∀ v : ℂ, 1 < ((β : ℂ) + (γ : ℂ) * Complex.I + v).re →
      DetectorMellin.mellinIntegrand F U (RawFixed.FixedData.primMinus D u) β γ v =
        Complex.Gamma v * (G ((β : ℂ) + (γ : ℂ) * Complex.I + v) *
          DetectorDef.D F U (RawFixed.FixedData.primMinus D u).character ((β : ℂ) + (γ : ℂ) * Complex.I + v)) *
          (((U ^ DetectorDef.r : ℝ)) : ℂ) ^ v := by
    intro v hv
    unfold DetectorMellin.mellinIntegrand
    rw [hGs _ hv, hcp v]
    ring
  have hint_eq : (∫ t : ℝ, DetectorMellin.mellinIntegrand F U (RawFixed.FixedData.primMinus D u) β γ
        (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ, Complex.Gamma (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        (G ((β : ℂ) + (γ : ℂ) * Complex.I + (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
          DetectorDef.D F U (RawFixed.FixedData.primMinus D u).character
            ((β : ℂ) + (γ : ℂ) * Complex.I + (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) *
        (((U ^ DetectorDef.r : ℝ)) : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    congr 1
    funext t
    apply hpt
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.mul_im]
    linarith

  have hE : DetectorDef.qExp * (1 - DetectorDef.c) + (1 - DetectorDef.c) / 2 +
      DetectorDef.r * (DetectorDef.c - β) ≤ -(3 / 1250 : ℝ) := by
    simp only [DetectorDef.qExp, DetectorDef.c, DetectorDef.r]
    linarith
  have hpow : U ^ (DetectorDef.qExp * (1 - DetectorDef.c) + (1 - DetectorDef.c) / 2 +
      DetectorDef.r * (DetectorDef.c - β) + ε) ≤ U ^ (-(3 / 1250 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)
  have hm : ‖∫ t : ℝ, DetectorMellin.mellinIntegrand F U (RawFixed.FixedData.primMinus D u) β γ
        (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      C * U ^ (-(3 / 1250 : ℝ) + ε) * (2 + |γ|) ^ A := by
    rw [hint_eq.trans hzc.2.2]
    exact (hbnd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow hC.le) (by positivity)))
  have hπ : (1 : ℝ) ≤ ‖(2 * (Real.pi : ℂ))‖ := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hinv : ‖(2 * (Real.pi : ℂ))⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hπ
  rw [hS, norm_mul]
  calc ‖(2 * (Real.pi : ℂ))⁻¹‖ * ‖∫ t : ℝ, DetectorMellin.mellinIntegrand F U (RawFixed.FixedData.primMinus D u) β γ
        (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ 1 * ‖∫ t : ℝ, DetectorMellin.mellinIntegrand F U (RawFixed.FixedData.primMinus D u) β γ
        (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
        mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact hm

end

end DedekindZetaZeroFree.Quantitative.RawDetectorShift31

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.Poisson.FrequencyHeightPrefix
section







namespace DedekindZetaZeroFree.Quantitative.RawDetectorHeightPrefix31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed
open scoped Classical
open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def RawConvexityExponent (A : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
        ∀ U : ℝ, 2 ≤ U → U ≤ frequencyNorm D.recipe u → frequencyNorm D.recipe u < 2 * U →
        ∀ t : ℝ,
          ‖(FixedData.pkg D).plus u (((Scales.wLine : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * U ^ ((11 / 25 : ℝ) + ε) * (2 + |t|) ^ A) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
        ∀ U : ℝ, 2 ≤ U → U ≤ frequencyNorm D.recipe u → frequencyNorm D.recipe u < 2 * U →
        ∀ g : ℂ → ℂ, Differentiable ℂ g →
          (∀ s : ℂ, 1 < s.re →
            g s = Detector.idealLSeries F (FixedData.primMinus D u).character s) →
          ∀ t : ℝ, ‖g (((1 / 100 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * U ^ ((99 / 200 : ℝ) + ε) * (2 + |t|) ^ A) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
        ∀ U : ℝ, 2 ≤ U → U ≤ frequencyNorm D.recipe u → frequencyNorm D.recipe u < 2 * U →
        ∀ g : ℂ → ℂ, Differentiable ℂ g →
          (∀ s : ℂ, 1 < s.re →
            g s = Detector.idealLSeries F (FixedData.primMinus D u).character s) →
          ∀ σ : ℝ, 4 / 5 ≤ σ → σ ≤ 4 → ∀ t : ℝ,
            ‖g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              C * U ^ ((1 : ℝ) / 10 + ε) * (2 + |t|) ^ A)

def HeightSpec (A ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 / 10000 ∧ ρ < 1 / (1000 * (A + 1)) ∧
  -3 / 1250 + A * ρ + 1 / 10000 < 0 ∧
  79 / 125 + ρ + 1 / 16000 + 1 / 10000 < 317 / 500 ∧
  ∀ e : ℝ, 0 < e → ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
    ∀ u ∈ FixedData.rawExceptionalSet D ρ U, ∀ s : ℂ,
      DetectorDef.IsLZero (FixedData.primMinus D u) s → DetectorDef.σ₀ ≤ s.re → s.re ≤ 1 →
      |s.im| ≤ 4 * U ^ ρ →
      ‖DetectorHeight.smoothedSum F U (FixedData.primMinus D u).character s.re s.im‖ ≤ e

private theorem smoothedSum_eq_shift (U β γ : ℝ)
    (ω : Detector.PrimitiveFrequencyCharacter F) :
    DetectorHeight.smoothedSum F U ω.character β γ = DetectorShift.smoothedSum F U β γ ω := by
  unfold DetectorHeight.smoothedSum DetectorShift.smoothedSum
  refine tsum_congr fun n => ?_
  by_cases hn : n = ⊥
  · subst hn
    have h0 : ω.character ⊥ = 0 := (ω.character.eq_zero_iff' ⊥).mpr (Or.inl rfl)
    simp [h0]
  · simp [hn]

private theorem pow_mono' (t A B : ℝ) (h : A ≤ B) : (2 + |t|) ^ A ≤ (2 + |t|) ^ B :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) h

theorem height_of_bound (A A' : ℝ) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hsh : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
        ∀ U : ℝ, 2 ≤ U → U ≤ frequencyNorm D.recipe u → frequencyNorm D.recipe u < 2 * U →
        ∀ β γ : ℝ, DetectorDef.σ₀ ≤ β → β ≤ 1 →
          DetectorDef.IsLZero (FixedData.primMinus D u) ((β : ℂ) + (γ : ℂ) * Complex.I) →
          ‖DetectorShift.smoothedSum F U β γ (FixedData.primMinus D u)‖ ≤
            C * U ^ (-(3 / 1250 : ℝ) + ε) * (2 + |γ|) ^ A') :
    ∃ ρ : ℝ, HeightSpec D A ρ := by
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = 1 / (10000 * (A + A' + 2)) := ⟨_, rfl⟩
  have hK : 0 < A + A' + 2 := by linarith
  have hρpos : 0 < ρ := by
    rw [hρdef]; exact div_pos one_pos (by linarith)
  have hρ1 : ρ < 1 / 10000 := by
    rw [hρdef, div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hρ2 : ρ < 1 / (1000 * (A + 1)) := by
    rw [hρdef, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hρ3 : ρ < 1 / (1000 * (A' + 1)) := by
    rw [hρdef, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have h3 : ρ * (1000 * (A' + 1)) < 1 := (lt_div_iff₀ (by linarith)).mp hρ3
  have hA'ρ : ρ * A' < 1 / 1000 := by nlinarith
  obtain ⟨n1, n2⟩ := DetectorHeight.detector_height_numerics A ρ hA hρpos hρ1 hρ2
  obtain ⟨C, hC, hbound⟩ := hsh (1 / 10000) (by norm_num)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 3 / 1250 - 1 / 10000 - ρ * A' := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; linarith
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = C * (6 : ℝ) ^ A' := ⟨_, rfl⟩
  have htend : Tendsto (fun U : ℝ => M * U ^ (-δ)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop hδ).const_mul M
    rw [mul_zero] at this
    exact this
  refine ⟨ρ, ?_⟩
  unfold HeightSpec
  refine ⟨hρpos, hρ1, hρ2, n1, n2, ?_⟩
  intro e he
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds he))
  refine ⟨max 2 N, le_max_left _ _, fun U hU u hu s hs0 hs1 hs2 hsim => ?_⟩
  have hU2 : 2 ≤ U := le_trans (le_max_left _ _) hU
  have hUN : N ≤ U := le_trans (le_max_right _ _) hU
  have hUpos : 0 < U := by linarith
  have hU1 : 1 ≤ U ^ ρ := Real.one_le_rpow (by linarith) hρpos.le
  obtain ⟨huu, hq1, hq2, -⟩ := hu
  have hL : DetectorDef.IsLZero (FixedData.primMinus D u)
      ((s.re : ℂ) + (s.im : ℂ) * Complex.I) := by
    rw [Complex.re_add_im]; exact hs0
  have hb := hbound u huu U hU2 hq1 hq2 s.re s.im hs1 hs2 hL
  rw [smoothedSum_eq_shift]
  have hle : 2 + |s.im| ≤ 6 * U ^ ρ := by linarith
  have hpos : 0 ≤ 2 + |s.im| := by positivity
  have hmono : (2 + |s.im|) ^ A' ≤ (6 * U ^ ρ) ^ A' :=
    Real.rpow_le_rpow hpos hle hA'
  have hC0 : 0 ≤ C * U ^ (-(3 / 1250 : ℝ) + 1 / 10000) :=
    mul_nonneg hC.le (Real.rpow_nonneg hUpos.le _)
  have hEq : C * U ^ (-(3 / 1250 : ℝ) + 1 / 10000) * (6 * U ^ ρ) ^ A' = M * U ^ (-δ) := by
    have hm : (6 * U ^ ρ) ^ A' = (6 : ℝ) ^ A' * U ^ (ρ * A') := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hUpos.le _), ← Real.rpow_mul hUpos.le]
    have hp : U ^ (-(3 / 1250 : ℝ) + 1 / 10000) * U ^ (ρ * A') = U ^ (-δ) := by
      rw [← Real.rpow_add hUpos]; congr 1; rw [hδdef]; ring
    rw [hm, hMdef, ← hp]; ring
  calc ‖DetectorShift.smoothedSum F U s.re s.im (FixedData.primMinus D u)‖
      ≤ C * U ^ (-(3 / 1250 : ℝ) + 1 / 10000) * (2 + |s.im|) ^ A' := hb
    _ ≤ C * U ^ (-(3 / 1250 : ℝ) + 1 / 10000) * (6 * U ^ ρ) ^ A' :=
        mul_le_mul_of_nonneg_left hmono hC0
    _ = M * U ^ (-δ) := hEq
    _ ≤ e := (hN U hUN).le

theorem height_exists :
    ∃ A ρ : ℝ, 0 ≤ A ∧ RawConvexityExponent D A ∧ HeightSpec D A ρ := by
  obtain ⟨A₁, h1, hp0⟩ := RawSharpConvexity31.plus_sharp_convexity_dyad (D := D)
  have hy0 : (0 : ℝ) < Scales.wLine := by unfold Scales.wLine; norm_num
  have hy1 : Scales.wLine ≤ 1 := by unfold Scales.wLine; norm_num
  have hp := hp0 Scales.wLine hy0 hy1
  obtain ⟨A₂, h2, hl⟩ := RawSharpConvexity31.minus_detector_line (D := D)
  obtain ⟨A₃, h3, hs⟩ := RawSharpConvexity31.minus_primitive_strip (D := D)
  obtain ⟨A', hA', hsh⟩ := RawDetectorShift31.detector_shift (D := D)
  have hle1 : A₁ ≤ max (max A₁ A₂) (max A₃ A') := le_max_of_le_left (le_max_left _ _)
  have hle2 : A₂ ≤ max (max A₁ A₂) (max A₃ A') := le_max_of_le_left (le_max_right _ _)
  have hle3 : A₃ ≤ max (max A₁ A₂) (max A₃ A') := le_max_of_le_right (le_max_left _ _)
  have hA : 0 ≤ max (max A₁ A₂) (max A₃ A') := le_trans h1 hle1
  have hconv : RawConvexityExponent D (max (max A₁ A₂) (max A₃ A')) := by
    refine ⟨fun ε hε => ?_, fun ε hε => ?_, fun ε hε => ?_⟩
    · obtain ⟨C, hC, hb⟩ := hp ε hε
      refine ⟨C, hC, fun u hu U hU2 hUq hUq2 t => ?_⟩
      have hexp : (1 - Scales.wLine) / 2 + ε = (11 / 25 : ℝ) + ε := by unfold Scales.wLine; norm_num
      have := hb u hu U hU2 hUq hUq2 Scales.wLine le_rfl hy1 t
      rw [hexp] at this
      exact this.trans
        (mul_le_mul_of_nonneg_left (pow_mono' t _ _ hle1)
          (mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _)))
    · obtain ⟨C, hC, hb⟩ := hl ε hε
      refine ⟨C, hC, fun u hu U hU2 hUq hUq2 g hg hgs t => ?_⟩
      exact (hb u hu U hU2 hUq hUq2 g hg hgs t).trans
        (mul_le_mul_of_nonneg_left (pow_mono' t _ _ hle2)
          (mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _)))
    · obtain ⟨C, hC, hb⟩ := hs ε hε
      refine ⟨C, hC, fun u hu U hU2 hUq hUq2 g hg hgs σ hσ0 hσ1 t => ?_⟩
      exact (hb u hu U hU2 hUq hUq2 g hg hgs σ hσ0 hσ1 t).trans
        (mul_le_mul_of_nonneg_left (pow_mono' t _ _ hle3)
          (mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _)))
  obtain ⟨ρ, hρ⟩ := height_of_bound D (max (max A₁ A₂) (max A₃ A')) A' hA hA' hsh
  exact ⟨_, ρ, hA, hconv, hρ⟩

theorem detector_prefix (A ρ : ℝ) (hρ : HeightSpec D A ρ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      ∀ u ∈ FixedData.rawExceptionalSet D ρ U, ∀ s : ℂ,
        DetectorDef.IsLZero (FixedData.primMinus D u) s → DetectorDef.σ₀ ≤ s.re → s.re ≤ 1 →
        |s.im| ≤ 4 * U ^ ρ →
        ∃ N y : ℝ, U ^ DetectorDef.qExp / 2 < N ∧ N ≤ U ^ DetectorDef.r' ∧ N ≤ y ∧
          y ≤ 2 * N ∧
          c₁ / Real.log U ≤ ‖DetectorPrefix.prefixSum F U (FixedData.primMinus D u).character
            s.im N y‖ := by
  obtain ⟨_, _, _, _, _, hspec⟩ := hρ
  obtain ⟨U₁, hU₁, hH⟩ := hspec (1 / 4) (by norm_num)
  obtain ⟨U₂, hU₂, hT⟩ := DetectorTail.smoothedTail_tendsto_zero (F := F) (1 / 10) (by norm_num)
  refine ⟨1 / 12, by norm_num, max (max U₁ U₂) 10, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro U hU u hu s hs hσ hs1 hγ
  have hUa : U₁ ≤ U := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hU
  have hUb : U₂ ≤ U := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hU
  have hUc : 10 ≤ U := le_trans (le_max_right _ _) hU
  exact DetectorPrefixCore.prefix_core U s.re s.im (FixedData.primMinus D u) hUc hσ
    (hH U hUa u hu s hs hσ hs1 hγ) (hT U s.re s.im (FixedData.primMinus D u) hUb hσ hs1)

end

end DedekindZetaZeroFree.Quantitative.RawDetectorHeightPrefix31

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.Reciprocals.FrequencyLogarithmicDisks
section







namespace DedekindZetaZeroFree.Quantitative.RawReciprocalLogDisk31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawDetectorHeightPrefix31
open DedekindZetaZeroFree.Quantitative.ReciprocalLogDisk DedekindZetaZeroFree.Quantitative.ReciprocalLogDiskAux
open DedekindZetaZeroFree.Quantitative.DetectorDef
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem nonvanishing_of_not_exceptional (ρ U : ℝ) (u : Frequency D.recipe)
    (hu : u ≠ principalFrequency D.recipe) (hUq : U ≤ frequencyNorm D.recipe u)
    (hUq2 : frequencyNorm D.recipe u < 2 * U) (hex : u ∉ FixedData.rawExceptionalSet D ρ U)
    (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hgL : ∀ s : ℂ, 1 < s.re →
      g s = Detector.idealLSeries F (FixedData.primMinus D u).character s)
    (s : ℂ) (h1 : σ₀ ≤ s.re) (h2 : |s.im| ≤ 4 * U ^ ρ) : g s ≠ 0 := by
  intro h0
  have hs0 : 0 < s.re := by
    have : (0 : ℝ) < σ₀ := by unfold σ₀; norm_num
    linarith
  exact hex ⟨hu, hUq, hUq2, s, ⟨hs0, g, fun z _ => hg.analyticAt z, hgL, h0⟩, h1, h2⟩

theorem zero_at_one (ρ U : ℝ) (hρ : 0 < ρ) (hU : 1 ≤ U) (u : Frequency D.recipe)
    (hu : u ≠ principalFrequency D.recipe) (hUq : U ≤ frequencyNorm D.recipe u)
    (hUq2 : frequencyNorm D.recipe u < 2 * U) (hex : u ∉ FixedData.rawExceptionalSet D ρ U)
    (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hgL : ∀ s : ℂ, 1 < s.re →
      g s = Detector.idealLSeries F (FixedData.primMinus D u).character s) :
    g 1 ≠ 0 := by
  refine nonvanishing_of_not_exceptional D ρ U u hu hUq hUq2 hex g hg hgL 1 ?_ ?_
  · simp [σ₀]; norm_num
  · have : (0 : ℝ) ≤ U ^ ρ := Real.rpow_nonneg (by linarith) _
    simp; linarith

theorem raw_reciprocal_log_disk (A ρ : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A)
    (hρ : HeightSpec D A ρ) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
        U ≤ frequencyNorm D.recipe u → frequencyNorm D.recipe u < 2 * U →
        u ∉ FixedData.rawExceptionalSet D ρ U →
      ∀ g : ℂ → ℂ, Differentiable ℂ g →
        (∀ s : ℂ, 1 < s.re →
          g s = Detector.idealLSeries F (FixedData.primMinus D u).character s) →
      ∀ t : ℝ, |t| ≤ 2 * U ^ ρ →
        Metric.ball ((2 : ℂ) + (t : ℂ) * Complex.I) R₀ ⊆
          {s : ℂ | σ₀ < s.re ∧ |s.im| < 4 * U ^ ρ} ∧
        ∃ ℓ : ℂ → ℂ,
          AnalyticOnNhd ℂ ℓ (Metric.ball ((2 : ℂ) + (t : ℂ) * Complex.I) R₀) ∧
          (∀ s ∈ Metric.ball ((2 : ℂ) + (t : ℂ) * Complex.I) R₀, g s = Complex.exp (ℓ s)) ∧
          ℓ ((2 : ℂ) + (t : ℂ) * Complex.I) =
            eulerLog (FixedData.primMinus D u) ((2 : ℂ) + (t : ℂ) * Complex.I) ∧
          (∀ s ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) r₂,
            ‖ℓ s‖ ≤ C * Real.log U) ∧
          (∀ s ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) r₀, ‖ℓ s‖ ≤ C) := by
  obtain ⟨E, hE, hEf⟩ := euler_log_facts F
  obtain ⟨C₃, hC₃, H3⟩ := hconv.2.2 1 one_pos
  obtain ⟨U₀, hU₀2, hdisk⟩ := disk_subset_zero_free_region ρ hρ.1
  have hR₀ : R₀ = 111995 / 100000 := rfl
  have hr₂ : r₂ = 1119925 / 1000000 := rfl
  have hr₀ : r₀ = 999 / 1000 := rfl
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₁ : 0 < C₃ * 6 ^ A := mul_pos hC₃ (Real.rpow_pos_of_pos (by norm_num) _)
  set lc : ℝ := |Real.log (C₃ * 6 ^ A)| with hlc
  have hlc0 : 0 ≤ lc := abs_nonneg _
  set a : ℝ := 2 * r₂ / (R₀ - r₂) with ha
  set b : ℝ := (R₀ + r₂) / (R₀ - r₂) with hb_def
  have ha0 : 0 ≤ a := by rw [ha, hR₀, hr₂]; norm_num
  have hb0 : 0 ≤ b := by rw [hb_def, hR₀, hr₂]; norm_num
  set c1 : ℝ := 1 / Real.log 2 with hc1
  have hc10 : 0 ≤ c1 := by rw [hc1]; exact div_nonneg zero_le_one hlog2.le
  set K : ℝ := 1 / 10 + 1 + ρ * A with hK
  have hK0 : 0 ≤ K := by
    rw [hK]; have : 0 ≤ ρ * A := mul_nonneg hρ.1.le hA
    linarith
  have hCpos : 0 ≤ a * (lc * c1 + K) + b * E * c1 :=
    add_nonneg (mul_nonneg ha0 (add_nonneg (mul_nonneg hlc0 hc10) hK0))
      (mul_nonneg (mul_nonneg hb0 hE.le) hc10)
  refine ⟨a * (lc * c1 + K) + b * E * c1 + E, by linarith, U₀, hU₀2, fun U hU u hu1 hUq hUq2 hu g hg hgL t ht => ?_⟩
  have hU2 : 2 ≤ U := le_trans hU₀2 hU
  have hUpos : 0 < U := by linarith
  have hsub := hdisk U hU t ht
  refine ⟨hsub, ?_⟩
  set c : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hcdef
  have hcre : c.re = 2 := by simp [hcdef]
  have hre' : ∀ s : ℂ, |s.re - 2| ≤ ‖s - c‖ := by
    intro s
    have h1 : (s - c).re = s.re - 2 := by simp [hcdef]
    rw [← h1]
    exact Complex.abs_re_le_norm _
  have hgan : AnalyticOnNhd ℂ g (Metric.ball c R₀) := fun z _ => hg.analyticAt z
  have hUρ : (1 : ℝ) ≤ U ^ ρ := Real.one_le_rpow (by linarith) hρ.1.le
  have hgrow : ∀ s : ℂ, 4 / 5 ≤ s.re → s.re ≤ 4 → |s.im| ≤ 4 * U ^ ρ →
      ‖g s‖ ≤ C₃ * 6 ^ A * U ^ K := by
    intro s h1 h2 h3
    have hI := H3 u hu1 U hU2 hUq hUq2 g hg hgL s.re h1 h2 s.im
    rw [Complex.re_add_im] at hI
    have hpow : (2 + |s.im|) ^ A ≤ 6 ^ A * U ^ (ρ * A) := by
      calc (2 + |s.im|) ^ A ≤ (6 * U ^ ρ) ^ A :=
            Real.rpow_le_rpow (by positivity) (by linarith) hA
        _ = 6 ^ A * U ^ (ρ * A) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hUpos.le]
    calc ‖g s‖ ≤ C₃ * U ^ ((1:ℝ) / 10 + 1) * (2 + |s.im|) ^ A := hI
      _ ≤ C₃ * U ^ ((1:ℝ) / 10 + 1) * (6 ^ A * U ^ (ρ * A)) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hC₃.le (Real.rpow_nonneg hUpos.le _))
      _ = C₃ * 6 ^ A * U ^ K := by
          rw [hK, Real.rpow_add hUpos ((1:ℝ) / 10 + 1) (ρ * A)]; ring
  have hnz : ∀ s ∈ Metric.ball c R₀, g s ≠ 0 := by
    intro s hs
    have hs' := hsub hs
    exact nonvanishing_of_not_exceptional D ρ U u hu1 hUq hUq2 hu g hg hgL s hs'.1.le hs'.2.le
  obtain ⟨hEan, hEexp, hEbd⟩ := hEf (FixedData.primMinus D u)
  have hc1' : 1 < c.re := by rw [hcre]; norm_num
  have hcexp : Complex.exp (eulerLog (FixedData.primMinus D u) c) = g c := by
    rw [hgL c hc1']
    exact hEexp c hc1'
  obtain ⟨ℓ, hℓan, hℓexp, hℓc⟩ :=
    exists_analytic_log_ball hgan hnz hcexp (by rw [hR₀]; norm_num)
  have hEc : ‖eulerLog (FixedData.primMinus D u) c‖ ≤ E := by
    apply hEbd
    rw [hcre]; norm_num
  have hlogU : Real.log 2 ≤ Real.log U := Real.log_le_log (by norm_num) hU2
  have hlogU0 : 0 ≤ Real.log U := le_trans hlog2.le hlogU
  refine ⟨ℓ, hℓan, hℓexp, hℓc, ?_, ?_⟩
  ·
    have hM : ∀ s ∈ Metric.ball c R₀, (ℓ s).re ≤ lc + K * Real.log U := by
      intro s hs
      have hs' := hsub hs
      have hsn : ‖s - c‖ < R₀ := by
        rw [← dist_eq_norm]; exact Metric.mem_ball.mp hs
      have h1 := hre' s
      have hsre := abs_lt.mp (lt_of_le_of_lt h1 hsn)
      have hb : ‖g s‖ ≤ C₃ * 6 ^ A * U ^ K :=
        hgrow s (by rw [hR₀] at hsre; linarith [hsre.1]) (by rw [hR₀] at hsre; linarith [hsre.2])
          (by linarith [hs'.2])
      have hnorm : ‖g s‖ = Real.exp (ℓ s).re := by
        rw [hℓexp s hs, Complex.norm_exp]
      have hpos : 0 < C₃ * 6 ^ A * U ^ K := mul_pos hC₁ (Real.rpow_pos_of_pos hUpos _)
      have hle : (ℓ s).re ≤ Real.log (C₃ * 6 ^ A * U ^ K) := by
        rw [Real.le_log_iff_exp_le hpos, ← hnorm]; exact hb
      rw [Real.log_mul hC₁.ne' (Real.rpow_pos_of_pos hUpos _).ne', Real.log_rpow hUpos] at hle
      have : Real.log (C₃ * 6 ^ A) ≤ lc := le_abs_self _
      linarith
    have hM0 : 0 ≤ lc + K * Real.log U := add_nonneg hlc0 (mul_nonneg hK0 hlogU0)
    have hBC := borel_caratheodory (c := c) (r := r₂) (R := R₀) (by rw [hr₂]; norm_num)
      (by rw [hr₂, hR₀]; norm_num) hM0 hℓan hM
    intro s hs
    refine le_trans (hBC s hs) ?_
    rw [hℓc]
    have hL1 : 1 ≤ c1 * Real.log U := by
      rw [hc1, one_div, inv_mul_eq_div, le_div_iff₀ hlog2]; linarith
    have h1 : a * lc * 1 ≤ a * lc * (c1 * Real.log U) :=
      mul_le_mul_of_nonneg_left hL1 (mul_nonneg ha0 hlc0)
    have h2 : b * E * 1 ≤ b * E * (c1 * Real.log U) :=
      mul_le_mul_of_nonneg_left hL1 (mul_nonneg hb0 hE.le)
    have h3 : 0 ≤ E * Real.log U := mul_nonneg hE.le hlogU0
    have h4 : b * ‖eulerLog (FixedData.primMinus D u) c‖ ≤ b * E :=
      mul_le_mul_of_nonneg_left hEc hb0
    nlinarith
  ·
    have hsub1 : Metric.ball c 1 ⊆ Metric.ball c R₀ :=
      Metric.ball_subset_ball (by rw [hR₀]; norm_num)
    have hEan' : AnalyticOnNhd ℂ (eulerLog (FixedData.primMinus D u)) (Metric.ball c 1) := by
      refine AnalyticOnNhd.mono hEan ?_
      intro s hs
      have hsn : ‖s - c‖ < 1 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hs
      have h1 := hre' s
      have := abs_lt.mp (lt_of_le_of_lt h1 hsn)
      show 1 < s.re
      linarith [this.1]
    have huniq := analytic_log_unique_ball (c := c) (R := 1) (ℓ₁ := ℓ)
      (ℓ₂ := eulerLog (FixedData.primMinus D u)) one_pos (hℓan.mono hsub1) hEan'
      (fun s hs => by
        have hs1 : 1 < s.re := by
          have hsn : ‖s - c‖ < 1 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hs
          have h1 := hre' s
          have := abs_lt.mp (lt_of_le_of_lt h1 hsn)
          linarith [this.1]
        rw [← hℓexp s (hsub1 hs), hgL s hs1]
        exact (hEexp s hs1).symm) hℓc
    intro s hs
    have hs1 : s ∈ Metric.ball c 1 :=
      Metric.closedBall_subset_ball (by rw [hr₀]; norm_num) hs
    rw [huniq s hs1]
    refine le_trans (hEbd s ?_) (by linarith)
    have hsn : ‖s - c‖ ≤ r₀ := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hs
    have h1 := hre' s
    have := abs_le.mp (le_trans h1 hsn)
    rw [hr₀] at this
    linarith [this.1]

end

end DedekindZetaZeroFree.Quantitative.RawReciprocalLogDisk31

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.ExceptionalZeros.Poisson.FrequencyCount
section










namespace DedekindZetaZeroFree.Quantitative.RawDetectorCount31

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.DetectorDef
  DedekindZetaZeroFree.Quantitative.DetectorHeight DedekindZetaZeroFree.Quantitative.DetectorPrefix DedekindZetaZeroFree.Quantitative.DetectorSieve
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawDetectorHeightPrefix31
  DedekindZetaZeroFree.Quantitative.RawDetectorMaximal31
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

private def pre (g : Ideal (𝓞 F) → ℂ) (a b : ℝ) : ℂ :=
  ∑ᶠ n : Ideal (𝓞 F),
    if a < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ b then g n else 0

private theorem pre_eq_sum (g : Ideal (𝓞 F) → ℂ) (c : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ c) :
    pre g a b = ∑ n ∈ (ball_finite F c).toFinset,
      if a < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ b then g n else 0 := by
  unfold pre
  apply finsum_eq_sum_of_support_subset
  intro n hn
  simp only [Function.mem_support] at hn
  have h : a < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ b := by
    by_contra hc; exact hn (if_neg hc)
  rw [Set.Finite.coe_toFinset]
  refine ⟨?_, h.2.trans hb⟩
  rintro rfl
  have := h.1
  simp at this
  linarith

private theorem pre_add (g : Ideal (𝓞 F) → ℂ) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) : pre g a c = pre g a b + pre g b c := by
  rw [pre_eq_sum g c ha le_rfl, pre_eq_sum g c ha hbc, pre_eq_sum g c (ha.trans hab) le_rfl,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h1 : (Ideal.absNorm n : ℝ) ≤ b
  · by_cases h2 : a < (Ideal.absNorm n : ℝ)
    · simp [h1, h2, h1.trans hbc, not_lt.mpr h1]
    · simp [h2, not_lt.mpr h1]
  · have h3 : ¬ ((Ideal.absNorm n : ℝ) ≤ b) := h1
    by_cases h2 : (Ideal.absNorm n : ℝ) ≤ c
    · have : a < (Ideal.absNorm n : ℝ) := lt_of_le_of_lt hab (not_le.mp h1)
      simp [h2, this, h3, not_le.mp h1]
    · simp [h2, h3]

private def bco (U M : ℝ) : Ideal (𝓞 F) → ℂ := fun n =>
  if n ≠ ⊥ ∧ M < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ 2 * M then
    ((DetectorDef.a F U n : ℝ) : ℂ) * (((Ideal.absNorm n : ℝ) ^ (-σ₀) : ℝ) : ℂ) else 0

private def gfun (U γ : ℝ) (ω : Ideal (𝓞 F) → ℂ) : Ideal (𝓞 F) → ℂ := fun n =>
  ((DetectorDef.a F U n : ℝ) : ℂ) * ω n *
        (Ideal.absNorm n : ℂ) ^ (-((σ₀ : ℂ) + (γ : ℂ) * Complex.I))

private theorem pre_eq_dyadic (U M y γ : ℝ) (hM : 0 ≤ M) (hy : y ≤ 2 * M)
    (ω : Ideal (𝓞 F) → ℂ) :
    pre (gfun U γ ω) M y = detectorDyadicPrefix F (bco U M) ω M y γ := by
  unfold pre gfun detectorDyadicPrefix
  apply finsum_congr
  intro n
  by_cases h : M < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ y
  · have hn : n ≠ ⊥ := by
      rintro rfl
      have := h.1
      simp at this
      linarith
    have hpos : (0 : ℝ) < Ideal.absNorm n := lt_of_le_of_lt hM h.1
    have hc : n ≠ ⊥ ∧ M < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ y := ⟨hn, h⟩
    rw [if_pos h, if_pos hc]
    simp only [bco]
    rw [if_pos ⟨hn, h.1, h.2.trans hy⟩]
    have hne : (Ideal.absNorm n : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hexp : -((σ₀ : ℂ) + (γ : ℂ) * Complex.I) = ((-σ₀ : ℝ) : ℂ) + (-Complex.I * (γ : ℂ)) := by
      push_cast; ring
    have h2 : (((Ideal.absNorm n : ℝ) ^ (-σ₀) : ℝ) : ℂ) =
        (Ideal.absNorm n : ℂ) ^ ((-σ₀ : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hpos.le, Complex.ofReal_natCast]
    rw [hexp, Complex.cpow_add _ _ hne, h2]
    ring
  · have hc : ¬ (n ≠ ⊥ ∧ M < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ y) :=
      fun h' => h h'.2
    rw [if_neg h, if_neg hc]

private theorem hm_nonneg (b ω : Ideal (𝓞 F) → ℂ) (N T : ℝ) :
    0 ≤ detectorHeightPrefixMaximum F b ω N T := by
  unfold detectorHeightPrefixMaximum
  apply Real.sSup_nonneg
  rintro x ⟨t, _, rfl⟩
  unfold detectorPrefixMaximum
  apply Real.sSup_nonneg
  rintro v ⟨y, _, rfl⟩
  positivity

private theorem key_le (U M y γ T : ℝ) (ω : Ideal (𝓞 F) → ℂ) (hM : 2 ≤ M) (hT : 1 ≤ T)
    (hy1 : M ≤ y) (hy2 : y ≤ 2 * M) (hγ : |γ| ≤ T) :
    ‖pre (gfun U γ ω) M y‖ ^ 2 ≤ detectorHeightPrefixMaximum F (bco U M) ω M T := by
  rw [pre_eq_dyadic U M y γ (by linarith) hy2 ω]
  obtain ⟨y0, hy0, -, hall⟩ := detectorPrefixMaximum_attained F (bco U M) ω M γ hM
  obtain ⟨t0, ht0, -, hall2⟩ := detectorHeightPrefixMaximum_attained F (bco U M) ω M T hM hT
  exact (hall y ⟨hy1, hy2⟩).trans (hall2 γ (Set.mem_Icc.mpr (abs_le.mp hγ)))

variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

private theorem pre_self (g : Ideal (𝓞 F) → ℂ) (a : ℝ) : pre g a a = 0 := by
  unfold pre
  apply finsum_eq_zero_of_forall_eq_zero
  intro n
  rw [if_neg]
  rintro ⟨h1, h2⟩
  linarith

private theorem split_lower (U m N y γ T δ : ℝ) (ω : Ideal (𝓞 F) → ℂ) (hm : 2 ≤ m)
    (hT : 1 ≤ T) (hγ : |γ| ≤ T) (hδ : 0 ≤ δ) (hmN : m ≤ N) (hN2 : N < 2 * m) (hNy : N ≤ y)
    (hy : y ≤ 2 * N) (hlow : 3 * δ ≤ ‖pre (gfun U γ ω) N y‖) :
    δ ^ 2 ≤ detectorHeightPrefixMaximum F (bco U m) ω m T ∨
      δ ^ 2 ≤ detectorHeightPrefixMaximum F (bco U (2 * m)) ω (2 * m) T := by
  have hm0 : 0 ≤ m := by linarith
  have e1 : pre (gfun U γ ω) N y = pre (gfun U γ ω) m (min y (2 * m)) -
      pre (gfun U γ ω) m N + pre (gfun U γ ω) (2 * m) (max y (2 * m)) := by
    by_cases hy2 : y ≤ 2 * m
    · rw [min_eq_left hy2, max_eq_right hy2, pre_self]
      have := pre_add (gfun U γ ω) hm0 hmN hNy
      rw [this]; ring
    · have hy2' : 2 * m ≤ y := by linarith
      rw [min_eq_right hy2', max_eq_left hy2']
      have h1 := pre_add (gfun U γ ω) hm0 hmN hN2.le
      have h2 := pre_add (gfun U γ ω) (hm0.trans hmN) hN2.le hy2'
      rw [h2, h1]; ring
  have hA := key_le U m (min y (2 * m)) γ T ω hm hT (le_min (hmN.trans hNy) (by linarith))
    (min_le_right _ _) hγ
  have hB := key_le U m N γ T ω hm hT hmN hN2.le hγ
  have hC := key_le U (2 * m) (max y (2 * m)) γ T ω (by linarith) hT (le_max_right _ _)
    (max_le (by linarith) (by linarith)) hγ
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have n1 := norm_nonneg (pre (gfun U γ ω) m (min y (2 * m)))
  have n2 := norm_nonneg (pre (gfun U γ ω) m N)
  have n3 := norm_nonneg (pre (gfun U γ ω) (2 * m) (max y (2 * m)))
  have l1 : ‖pre (gfun U γ ω) m (min y (2 * m))‖ < δ := by nlinarith
  have l2 : ‖pre (gfun U γ ω) m N‖ < δ := by nlinarith
  have l3 : ‖pre (gfun U γ ω) (2 * m) (max y (2 * m))‖ < δ := by nlinarith
  have := norm_add_le (pre (gfun U γ ω) m (min y (2 * m)) - pre (gfun U γ ω) m N)
    (pre (gfun U γ ω) (2 * m) (max y (2 * m)))
  have := norm_sub_le (pre (gfun U γ ω) m (min y (2 * m))) (pre (gfun U γ ω) m N)
  rw [e1] at hlow
  linarith

private theorem mass_eq (U M : ℝ) (hM : 2 ≤ M) :
    detectorDyadicCoefficientMass F (bco U M) M =
      ∑ᶠ n : Ideal (𝓞 F),
        (if M < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ 2 * M then
          |DetectorDef.a F U n| ^ 2 * (Ideal.absNorm n : ℝ) ^ (-2 * σ₀) else 0) := by
  unfold detectorDyadicCoefficientMass
  apply finsum_congr
  intro n
  by_cases h : M < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ 2 * M
  · have hn : n ≠ ⊥ := by
      rintro rfl
      have := h.1
      simp at this
      linarith
    have hx : (0 : ℝ) ≤ (Ideal.absNorm n : ℝ) := Nat.cast_nonneg _
    rw [if_pos ⟨hn, h⟩, if_pos h]
    simp only [bco]
    rw [if_pos ⟨hn, h⟩, norm_mul, mul_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx _)]
    have h2 : ((Ideal.absNorm n : ℝ) ^ (-σ₀)) ^ 2 = (Ideal.absNorm n : ℝ) ^ (-2 * σ₀) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
      congr 1
      push_cast
      ring
    rw [h2]
  · rw [if_neg h, if_neg (fun h' => h h'.2)]

theorem rawExceptionalSet_card (A ρ : ℝ) (hA : 0 ≤ A) (hρ : RawDetectorHeightPrefix31.HeightSpec D A ρ) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      (FixedData.rawExceptionalSet D ρ U).Finite ∧
        ((FixedData.rawExceptionalSet D ρ U).ncard : ℝ) ≤ C * U ^ DetectorDef.α := by
  obtain ⟨c₁, hc₁, U₁, hU₁, hpre⟩ := RawDetectorHeightPrefix31.detector_prefix D A ρ hρ
  obtain ⟨Clog, hClog, hsieve⟩ := RawDetectorMaximal31.detector_maximal_sieve D
  obtain ⟨Cs, hCs, hs⟩ := hsieve (1 / 100000) (by norm_num)
  obtain ⟨Ce, hCe, hen⟩ := DetectorCoefficients.energy_le F (1 / 100000) (by norm_num)
  obtain ⟨C₂, hC₂, U₂, hU₂, hasym⟩ :=
    DetectorExponentBookkeeping.detector_exponent_bookkeeping c₁ Cs Ce Clog ρ hc₁ hCs hCe hClog hρ.1 hρ.2.1
  refine ⟨C₂, hC₂, max (max U₁ U₂) 8, le_max_of_le_right (by norm_num), ?_⟩
  intro U hU
  have hUU₁ : U₁ ≤ U := (le_max_left _ _).trans ((le_max_left _ _).trans hU)
  have hUU₂ : U₂ ≤ U := (le_max_right _ _).trans ((le_max_left _ _).trans hU)
  have hU8 : 8 ≤ U := (le_max_right _ _).trans hU
  have hU2 : 2 ≤ U := by linarith
  have hUpos : 0 < U := by linarith
  have hlog2 : 2 ≤ Real.log U := by
    have h1 : Real.log 8 ≤ Real.log U := Real.log_le_log (by norm_num) hU8
    have h2 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have h3 := Real.log_two_gt_d9
    linarith
  have hlogpos : 0 < Real.log U := by linarith
  have hρ0 : 0 < ρ := hρ.1
  have hT1 : 1 ≤ 4 * U ^ ρ := by
    have : 1 ≤ U ^ ρ := Real.one_le_rpow (by linarith) hρ0.le
    linarith
  have hq : (1 : ℝ) ≤ qExp := by unfold qExp; norm_num
  have hUq : 8 ≤ U ^ qExp := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ U by linarith) hq
    rw [Real.rpow_one] at this
    linarith

  obtain ⟨M, hMdef⟩ : ∃ M : ℕ → ℝ, M = fun k => U ^ qExp / 2 * 2 ^ k := ⟨_, rfl⟩
  have hM0 : ∀ k, U ^ qExp / 2 ≤ M k := by
    intro k
    rw [hMdef]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h0 : 0 ≤ U ^ qExp / 2 := by linarith
    nlinarith
  have hM2 : ∀ k, 2 ≤ M k := fun k => by linarith [hM0 k]
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈2 * Real.log U⌉₊ + 3 := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Finset ℕ,
      I = (Finset.range K).filter (fun k => M k ≤ 2 * U ^ r') := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = c₁ / (3 * Real.log U) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; positivity
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 4 * U ^ ρ := ⟨_, rfl⟩
  obtain ⟨Ek, hEk⟩ : ∃ Ek : ℕ → Set (Frequency D.recipe), Ek = fun k =>
      {u : Frequency D.recipe | u ≠ principalFrequency D.recipe ∧
        U ≤ frequencyNorm D.recipe u ∧ frequencyNorm D.recipe u < 2 * U ∧
        δ ^ 2 ≤ detectorHeightPrefixMaximum F (bco U (M k))
          (fun J => (FixedData.primMinus D u).character J) (M k) T} := ⟨_, rfl⟩

  have hEkfin : ∀ k, (Ek k).Finite := fun k => by
    rw [hEk]
    exact (card_dyad_le_rowMaximalSum D U (M k) T (δ ^ 2) (bco U (M k)) (by linarith)
      (sq_nonneg δ) _ (fun u hu => hu)).1
  have hEkcard : ∀ k, ((Ek k).ncard : ℝ) ≤
      (3 * Real.log U / c₁) ^ 2 *
        (Cs * (4 * U ^ ρ + 1) * (M k + U ^ 2) * (M k * U) ^ (1 / 100000 : ℝ) *
          Real.log (2 * M k) ^ Clog * (Ce * M k ^ (1 - 2 * σ₀ + 1 / 100000))) := by
    intro k
    have hcd := (card_dyad_le_rowMaximalSum D U (M k) T (δ ^ 2) (bco U (M k)) (by linarith)
      (sq_nonneg δ) (Ek k) (fun u hu => by rw [hEk] at hu; exact hu)).2
    have hsupp : detectorDyadicSupport F (bco U (M k)) (M k) := by
      intro J hJ
      simp only [bco]
      rw [if_neg hJ]
    have h1 := hs U (M k) T (bco U (M k)) hU2 (hM2 k) (by rw [hT]; exact hT1) hsupp
    have h2 := hen U hU2 (M k) (hM2 k)
    rw [← mass_eq U (M k) (hM2 k)] at h2
    have hMpos : 0 < M k := by linarith [hM2 k]
    have hfac : 0 ≤ Cs * (T + 1) * (M k + U ^ 2) * (M k * U) ^ (1 / 100000 : ℝ) *
        Real.log (2 * M k) ^ Clog := by
      have : 0 ≤ Real.log (2 * M k) := Real.log_nonneg (by linarith [hM2 k])
      have := Real.rpow_nonneg this Clog
      have h3 : 0 ≤ (M k * U) ^ (1 / 100000 : ℝ) := Real.rpow_nonneg (by positivity) _
      have : 0 ≤ T := by rw [hT]; positivity
      positivity
    have h3 : (Ek k).ncard * δ ^ 2 ≤ Cs * (T + 1) * (M k + U ^ 2) * (M k * U) ^ (1 / 100000 : ℝ) *
        Real.log (2 * M k) ^ Clog * (Ce * M k ^ (1 - 2 * σ₀ + 1 / 100000)) := by
      refine hcd.trans (h1.trans ?_)
      exact mul_le_mul_of_nonneg_left h2 hfac
    have h4 : ((Ek k).ncard : ℝ) =
        (Ek k).ncard * δ ^ 2 * (3 * Real.log U / c₁) ^ 2 := by
      rw [hδ]; field_simp
    rw [h4, mul_comm]
    rw [hT] at h3
    exact mul_le_mul_of_nonneg_left h3 (by positivity)

  have hMform : ∀ k, M k = U ^ qExp / 2 * 2 ^ k := fun k => by rw [hMdef]
  have hI_mem : ∀ k, k ∈ I ↔ k < K ∧ M k ≤ 2 * U ^ r' := fun k => by
    rw [hI, Finset.mem_filter, Finset.mem_range]
  have hU1 : 1 ≤ U := by linarith
  have hcover : FixedData.rawExceptionalSet D ρ U ⊆ ⋃ k ∈ I, Ek k := by
    intro u hu
    obtain ⟨hu1, hq1, hq2, s, hL, hσ, hs⟩ := hu
    have hre : s.re ≤ 1 := DedekindZetaZeroFree.Quantitative.DetectEuler.IsLZero.re_le_one hL
    obtain ⟨N, y, hN1, hN2, hNy, hy2, hlow⟩ :=
      hpre U hUU₁ u ⟨hu1, hq1, hq2, s, hL, hσ, hs⟩ s hL hσ hre hs
    have hpsE : pre (gfun U s.im (fun J => (FixedData.primMinus D u).character J)) N y =
        prefixSum F U (FixedData.primMinus D u).character s.im N y := rfl
    have hlow' : 3 * δ ≤ ‖pre (gfun U s.im (fun J => (FixedData.primMinus D u).character J)) N y‖ := by
      rw [hpsE, hδ]
      have : 3 * (c₁ / (3 * Real.log U)) = c₁ / Real.log U := by
        field_simp
      linarith
    have hUq0 : 0 < U ^ qExp / 2 := by positivity
    obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt (N / (U ^ qExp / 2)) (by norm_num : (1:ℝ) < 2)
    have hPn : N < M n0 := by
      have := (div_lt_iff₀ hUq0).mp hn0
      rw [hMform]
      linarith [mul_comm ((2:ℝ) ^ n0) (U ^ qExp / 2)]
    have hk0 : ∃ k, N < M k := ⟨n0, hPn⟩
    have hspec := Nat.find_spec hk0
    have hk0pos : Nat.find hk0 ≠ 0 := by
      intro h0
      rw [h0, hMform, pow_zero, mul_one] at hspec
      linarith
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hk0 = k + 1 := ⟨Nat.find hk0 - 1, by omega⟩
    have hMk : M k ≤ N := by
      have := Nat.find_min hk0 (show k < Nat.find hk0 by omega)
      exact not_lt.mp this
    have hNk1 : N < M (k + 1) := by
      have := hspec
      rw [hk] at this
      exact this
    have hM2k : M (k + 1) = 2 * M k := by
      rw [hMform, hMform, pow_succ]; ring
    have hMk1 : M (k + 1) ≤ 2 * U ^ r' := by
      rw [hM2k]; linarith
    have hUr : U ^ r' ≤ U ^ qExp * U := by
      have h1 : U ^ r' ≤ U ^ (qExp + 1) :=
        Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num [DetectorDef.r', DetectorDef.qExp])
      rw [Real.rpow_add hUpos, Real.rpow_one] at h1
      exact h1
    have hX : (2:ℝ) ^ (k + 1) ≤ 4 * U := by
      have hPpos : 0 < U ^ qExp := by positivity
      have h1 : U ^ qExp / 2 * 2 ^ (k + 1) ≤ 2 * (U ^ qExp * U) := by
        have := hMk1
        rw [hMform] at this
        linarith [hUr]
      have h2 : U ^ qExp * 2 ^ (k + 1) ≤ U ^ qExp * (4 * U) := by linarith
      exact le_of_mul_le_mul_left h2 hPpos
    have hL2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlogX : ((k:ℝ) + 1) * Real.log 2 ≤ 2 * Real.log 2 + Real.log U := by
      have h1 := Real.log_le_log (by positivity) hX
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [Real.log_pow, Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hUpos.ne'] at h1
      push_cast at h1
      linarith
    have hKlt : ((k:ℝ) + 1) < 2 * Real.log U + 3 := by
      by_contra hcon
      push_neg at hcon
      nlinarith [mul_le_mul_of_nonneg_right hcon (Real.log_nonneg (by norm_num) : (0:ℝ) ≤ Real.log 2),
        mul_nonneg hlogpos.le (sub_nonneg.mpr hL2.le)]
    have hKk : k + 1 < K := by
      have hc := Nat.le_ceil (2 * Real.log U)
      have : ((k + 1 : ℕ) : ℝ) < ((⌈2 * Real.log U⌉₊ + 3 : ℕ) : ℝ) := by
        push_cast; linarith
      rw [hK]
      exact_mod_cast this
    have hMk' : M k ≤ 2 * U ^ r' := by linarith
    have hkI : k ∈ I := (hI_mem k).mpr ⟨by omega, hMk'⟩
    have hk1I : k + 1 ∈ I := (hI_mem (k + 1)).mpr ⟨hKk, hMk1⟩
    have hT1' : 1 ≤ T := by rw [hT]; exact hT1
    have hγ : |s.im| ≤ T := by rw [hT]; exact hs
    have hsplit := split_lower U (M k) N y s.im T δ (fun J => (FixedData.primMinus D u).character J)
      (hM2 k) hT1' hγ hδpos.le hMk (by linarith [hM2k, hNk1]) hNy hy2
      hlow'
    have hmemk : u ∈ Ek k ∨ u ∈ Ek (k + 1) := by
      rcases hsplit with h | h
      · left
        simp only [hEk, Set.mem_setOf_eq]
        exact ⟨hu1, hq1, hq2, h⟩
      · right
        simp only [hEk, Set.mem_setOf_eq, hM2k]
        exact ⟨hu1, hq1, hq2, h⟩
    rcases hmemk with h | h
    · exact Set.mem_iUnion₂.mpr ⟨k, hkI, h⟩
    · exact Set.mem_iUnion₂.mpr ⟨k + 1, hk1I, h⟩
  have hfinI : (⋃ k ∈ I, Ek k).Finite := (Set.Finite.biUnion I.finite_toSet (fun k _ => hEkfin k))
  refine ⟨hfinI.subset hcover, ?_⟩
  have hsub : ((FixedData.rawExceptionalSet D ρ U).ncard : ℝ) ≤ ((⋃ k ∈ I, Ek k).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hcover hfinI

  have hunion : (⋃ k ∈ I, Ek k) = ↑(I.biUnion fun k => (hEkfin k).toFinset) := by
    ext u; simp
  have hcard : (⋃ k ∈ I, Ek k).ncard ≤ ∑ k ∈ I, (Ek k).ncard := by
    rw [hunion, Set.ncard_coe_finset]
    refine le_trans Finset.card_biUnion_le (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro k _
    rw [Set.ncard_eq_toFinset_card _ (hEkfin k)]
  have hcardR : ((⋃ k ∈ I, Ek k).ncard : ℝ) ≤ ∑ k ∈ I, ((Ek k).ncard : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hcard
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = C₂ * U ^ DetectorDef.α / (6 * Real.log U) := ⟨_, rfl⟩
  have hL6pos : 0 < 6 * Real.log U := by linarith
  have hL6 : 6 * Real.log U ≠ 0 := hL6pos.ne'
  have hterm : ∀ k ∈ I, ((Ek k).ncard : ℝ) ≤ B := by
    intro k hk
    have hk' := (hI_mem k).mp hk
    have h1 := hasym U hUU₂ (M k) (hM0 k) hk'.2
    have h2 := hEkcard k
    have h3 := mul_le_mul_of_nonneg_right h2 hL6pos.le
    rw [hB, le_div_iff₀ hL6pos]
    linarith
  have hsum' : ∑ k ∈ I, ((Ek k).ncard : ℝ) ≤ (I.card : ℝ) * B := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul I (fun k => ((Ek k).ncard : ℝ)) B hterm
  have hIK' : I.card ≤ K := by
    rw [hI]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hKL : (K : ℝ) ≤ 6 * Real.log U := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ 2 * Real.log U)
    rw [hK]
    push_cast
    linarith
  have hIL : (I.card : ℝ) ≤ 6 * Real.log U := le_trans (by exact_mod_cast hIK') hKL
  have hBnn : 0 ≤ B := by
    rw [hB]
    exact div_nonneg (mul_nonneg hC₂.le (Real.rpow_nonneg hUpos.le _)) hL6pos.le
  have h6 : (6 * Real.log U) * B = C₂ * U ^ DetectorDef.α := by
    rw [hB]; field_simp
  have hfinal : (I.card : ℝ) * B ≤ C₂ * U ^ DetectorDef.α := by
    have := mul_le_mul_of_nonneg_right hIL hBnn
    linarith
  linarith

end

end DedekindZetaZeroFree.Quantitative.RawDetectorCount31

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.Reciprocals.FrequencySubpowerBounds
section








namespace DedekindZetaZeroFree.Quantitative.RawReciprocalPrimitive31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawDetectorHeightPrefix31
open DedekindZetaZeroFree.Quantitative.DetectorDef
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem raw_reciprocal_primitive (A_F ρ : ℝ) (hA : 0 ≤ A_F)
    (hconv : RawConvexityExponent D A_F) (hρ : HeightSpec D A_F ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 < Cε ∧ ∃ Uε : ℝ, 2 ≤ Uε ∧ ∀ U : ℝ, Uε ≤ U →
      ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
        U ≤ frequencyNorm D.recipe u → frequencyNorm D.recipe u < 2 * U →
        u ∉ FixedData.rawExceptionalSet D ρ U →
      ∀ g : ℂ → ℂ, Differentiable ℂ g →
        (∀ s : ℂ, 1 < s.re →
          g s = Detector.idealLSeries F (FixedData.primMinus D u).character s) →
      ∀ s : ℂ, (8801 / 10000 : ℝ) ≤ s.re → |s.im| ≤ 2 * U ^ ρ →
        g s ≠ 0 ∧ ‖(g s)⁻¹‖ ≤ Cε * U ^ ε := by
  classical
  obtain ⟨C₁, hC₁, U₁, hU₁, hdisk⟩ :=
    RawReciprocalLogDisk31.raw_reciprocal_log_disk D A_F ρ hA hconv hρ
  obtain ⟨C₂, hC₂, heul⟩ := ReciprocalPrimitiveAux.euler_inverse_bound F
  have hr0pos : (0 : ℝ) < ReciprocalLogDisk.r₀ := by norm_num [ReciprocalLogDisk.r₀]
  have hr02 : ReciprocalLogDisk.r₀ < ReciprocalLogDisk.r₂ := by
    norm_num [ReciprocalLogDisk.r₀, ReciprocalLogDisk.r₂]
  have hr1r2 : (11199 / 10000 : ℝ) < ReciprocalLogDisk.r₂ := by
    norm_num [ReciprocalLogDisk.r₂]
  have hr0r1 : ReciprocalLogDisk.r₀ < (11199 / 10000 : ℝ) := by
    norm_num [ReciprocalLogDisk.r₀]
  have hr2R : ReciprocalLogDisk.r₂ < ReciprocalLogDisk.R₀ := by
    norm_num [ReciprocalLogDisk.r₂, ReciprocalLogDisk.R₀]
  have hsub : 0 < Real.log ReciprocalLogDisk.r₂ - Real.log ReciprocalLogDisk.r₀ := by
    have := Real.log_lt_log hr0pos hr02
    linarith
  have hθ0 : 0 ≤ (Real.log (11199 / 10000 : ℝ) - Real.log ReciprocalLogDisk.r₀) /
      (Real.log ReciprocalLogDisk.r₂ - Real.log ReciprocalLogDisk.r₀) := by
    apply div_nonneg _ hsub.le
    have := Real.log_lt_log hr0pos hr0r1
    linarith
  have hθ1 : (Real.log (11199 / 10000 : ℝ) - Real.log ReciprocalLogDisk.r₀) /
      (Real.log ReciprocalLogDisk.r₂ - Real.log ReciprocalLogDisk.r₀) < 1 := by
    rw [div_lt_one hsub]
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 11199 / 10000) hr1r2
    linarith
  obtain ⟨K, hK0, hK⟩ := ThreeCircles.absorb C₁ _ ε hC₁ hθ0 hθ1 hε
  refine ⟨max C₂ (Real.exp K), lt_max_of_lt_left hC₂, max U₁ 3,
    le_trans hU₁ (le_max_left _ _), ?_⟩
  intro U hU u hu1 hq1 hq2 hex g hg hgL s hs hs_im
  have hU3 : 3 ≤ U := (le_max_right _ _).trans hU
  have hU1' : U₁ ≤ U := (le_max_left _ _).trans hU
  have hUpos : 0 < U := by linarith
  have hUε : 1 ≤ U ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hCmax : 0 ≤ max C₂ (Real.exp K) := le_trans hC₂.le (le_max_left _ _)
  by_cases hσ : (31 / 10 : ℝ) ≤ s.re
  · obtain ⟨h1, h2⟩ := heul (FixedData.primMinus D u) g hg hgL s hσ
    refine ⟨h1, h2.trans ?_⟩
    calc C₂ ≤ max C₂ (Real.exp K) * 1 := by rw [mul_one]; exact le_max_left _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hUε hCmax
  · push_neg at hσ
    obtain ⟨_, ℓ, hℓan, hexp, _, hbig, hsmall⟩ :=
      hdisk U hU1' u hu1 hq1 hq2 hex g hg hgL s.im hs_im
    have hlog1 : 1 ≤ Real.log U := by
      rw [Real.le_log_iff_exp_le hUpos]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    have hsc' : s - ((2 : ℂ) + (s.im : ℂ) * Complex.I) = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    have hsc : s = ((2 : ℂ) + (s.im : ℂ) * Complex.I) + ((s.re - 2 : ℝ) : ℂ) := by
      rw [← hsc']; ring
    have hwle : |s.re - 2| ≤ 11199 / 10000 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hdist : dist s ((2 : ℂ) + (s.im : ℂ) * Complex.I) = |s.re - 2| := by
      rw [dist_eq_norm, hsc', Complex.norm_real, Real.norm_eq_abs]
    have hsball : s ∈ Metric.ball ((2 : ℂ) + (s.im : ℂ) * Complex.I) ReciprocalLogDisk.R₀ := by
      rw [Metric.mem_ball, hdist]
      have : (11199 / 10000 : ℝ) < ReciprocalLogDisk.R₀ := by
        norm_num [ReciprocalLogDisk.R₀]
      linarith
    have hℓs : ‖ℓ s‖ ≤ C₁ * (Real.log U) ^ ((Real.log (11199 / 10000 : ℝ) -
        Real.log ReciprocalLogDisk.r₀) /
      (Real.log ReciprocalLogDisk.r₂ - Real.log ReciprocalLogDisk.r₀)) := by
      by_cases hcase : |s.re - 2| ≤ ReciprocalLogDisk.r₀
      · have h1 := hsmall s (by rw [Metric.mem_closedBall, hdist]; exact hcase)
        refine h1.trans ?_
        have h2 := Real.one_le_rpow hlog1 hθ0
        nlinarith
      · have h := ThreeCircles.three_circles ℓ ((2 : ℂ) + (s.im : ℂ) * Complex.I)
          ReciprocalLogDisk.R₀ ReciprocalLogDisk.r₀ (11199 / 10000 : ℝ) ReciprocalLogDisk.r₂
          hr0pos hr02 hr1r2.le hr2R hℓan.differentiableOn C₁ (Real.log U) hC₁ hlog1
          hsmall hbig (s.re - 2) (not_le.mp hcase) hwle
        rw [← hsc] at h
        exact h
    have hgs : g s = Complex.exp (ℓ s) := hexp s hsball
    refine ⟨by rw [hgs]; exact Complex.exp_ne_zero _, ?_⟩
    rw [hgs, ← Complex.exp_neg, Complex.norm_exp, Complex.neg_re]
    calc Real.exp (-(ℓ s).re)
        ≤ Real.exp (C₁ * (Real.log U) ^ ((Real.log (11199 / 10000 : ℝ) -
        Real.log ReciprocalLogDisk.r₀) /
      (Real.log ReciprocalLogDisk.r₂ - Real.log ReciprocalLogDisk.r₀))) := by
          apply Real.exp_le_exp.mpr
          have h1 := Complex.abs_re_le_norm (ℓ s)
          have h2 := neg_le_abs ((ℓ s).re)
          linarith
      _ ≤ Real.exp (ε * Real.log U + K) := Real.exp_le_exp.mpr (hK _ hlog1)
      _ = Real.exp K * U ^ ε := by
          rw [Real.rpow_def_of_pos hUpos, ← Real.exp_add]
          congr 1
          ring
      _ ≤ max C₂ (Real.exp K) * U ^ ε :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end

end DedekindZetaZeroFree.Quantitative.RawReciprocalPrimitive31

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.Poisson.FrequencyDetector
section






namespace DedekindZetaZeroFree.Quantitative.RawDetector31

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawDetectorHeightPrefix31

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem detector_exists (D : FixedData S η) :
    ∃ A ρ : ℝ, 0 ≤ A ∧ RawConvexityExponent D A ∧ HeightSpec D A ρ ∧
      ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
        (FixedData.rawExceptionalSet D ρ U).Finite ∧
          ((FixedData.rawExceptionalSet D ρ U).ncard : ℝ) ≤ C * U ^ DetectorDef.α := by
  obtain ⟨A, ρ, hA, hc, hρ⟩ := height_exists D
  exact ⟨A, ρ, hA, hc, hρ, DedekindZetaZeroFree.Quantitative.RawDetectorCount31.rawExceptionalSet_card D A ρ hA hρ⟩

theorem detector_exists_prefix (D : FixedData S η) :
    ∃ A ρ : ℝ, 0 ≤ A ∧ RawConvexityExponent D A ∧ HeightSpec D A ρ ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
        ∀ u ∈ FixedData.rawExceptionalSet D ρ U, ∀ s : ℂ,
          DetectorDef.IsLZero (FixedData.primMinus D u) s → DetectorDef.σ₀ ≤ s.re → s.re ≤ 1 →
          |s.im| ≤ 4 * U ^ ρ →
          ∃ N y : ℝ, U ^ DetectorDef.qExp / 2 < N ∧ N ≤ U ^ DetectorDef.r' ∧ N ≤ y ∧
            y ≤ 2 * N ∧
            c₁ / Real.log U ≤ ‖DetectorPrefix.prefixSum F U (FixedData.primMinus D u).character
              s.im N y‖) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
        (FixedData.rawExceptionalSet D ρ U).Finite ∧
          ((FixedData.rawExceptionalSet D ρ U).ncard : ℝ) ≤ C * U ^ DetectorDef.α := by
  obtain ⟨A, ρ, hA, hc, hρ⟩ := height_exists D
  exact ⟨A, ρ, hA, hc, hρ, detector_prefix D A ρ hρ,
    DedekindZetaZeroFree.Quantitative.RawDetectorCount31.rawExceptionalSet_card D A ρ hA hρ⟩

end DedekindZetaZeroFree.Quantitative.RawDetector31

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.Reciprocals.FrequencyRectangles
section








namespace DedekindZetaZeroFree.Quantitative.RawReciprocal31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawDetectorHeightPrefix31
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem minus_mask_correspondence (u : Frequency D.recipe)
    (hu : u ≠ principalFrequency D.recipe) (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hgL : ∀ s : ℂ, 1 < s.re →
      g s = Detector.idealLSeries F (FixedData.primMinus D u).character s) :
    ∀ ξ : ℂ, 0 < ξ.re →
      (FixedData.pkg D).minus u ξ =
        Detector.finiteEulerDeletionMask F
          (RawHeckeRows.rawDeletionSet ((FixedData.pkg D).U u))
          (fun v => (FixedData.primMinus D u).character v.asIdeal) ξ * g ξ := by
  intro ξ hξ
  have hnp := ((FixedData.pkg D).nonprincipal u hu).2
  rw [RawHeckeIdentification31.minus_eq_hecke_mul_mask D u hu ξ hξ, mul_comm]
  congr 1
  have hA := RowHeckeBridge.hecke_analyticOn D.recipe.A (FixedData.primMinus D u) hnp
  have hgA : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re} := fun z _ => hg.analyticAt z
  have hconn : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hev : g =ᶠ[nhds (2 : ℂ)]
      (RowHeckeBridge.hecke D.recipe.A (FixedData.primMinus D u) hnp).L := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    rw [hgL z hz, RowHeckeBridge.hecke_eq_idealLSeries D.recipe.A (FixedData.primMinus D u) hnp z hz]
  have key := hgA.eqOn_of_preconnected_of_eventuallyEq hA hconn
    (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num) hev
  exact (key hξ).symm

theorem raw_reciprocal :
    ∃ A ρ : ℝ, 0 ≤ A ∧ RawConvexityExponent D A ∧ HeightSpec D A ρ ∧
      (∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
        (FixedData.rawExceptionalSet D ρ U).Finite ∧
          ((FixedData.rawExceptionalSet D ρ U).ncard : ℝ) ≤ C * U ^ DetectorDef.α) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ Uε : ℝ, 2 ≤ Uε ∧ ∀ U : ℝ, Uε ≤ U →
        ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
          U ≤ frequencyNorm D.recipe u → frequencyNorm D.recipe u < 2 * U →
          u ∉ FixedData.rawExceptionalSet D ρ U →
          ∀ ξ : ℂ, Scales.goodLine ≤ ξ.re → ξ.re ≤ Scales.rightLine → |ξ.im| ≤ 2 * U ^ ρ →
            (FixedData.pkg D).minus u ξ ≠ 0 ∧
              ‖((FixedData.pkg D).minus u ξ)⁻¹‖ ≤ C * U ^ ε := by
  obtain ⟨A, ρ, hA, hc, hρ, hcount⟩ := RawDetector31.detector_exists D
  refine ⟨A, ρ, hA, hc, hρ, hcount, fun ε hε => ?_⟩
  have hε2 : (0 : ℝ) < ε / 2 := by linarith
  obtain ⟨Cp, hCp, Up, hUp, hprim⟩ :=
    RawReciprocalPrimitive31.raw_reciprocal_primitive D A ρ hA hc hρ (ε / 2) hε2
  obtain ⟨Cm, hCm, hmask⟩ := RawDeletionMask31.minus_mask_subpower D (8801 / 10000 : ℝ) (ε / 2)
    (by norm_num) hε2
  refine ⟨Cp * Cm * 2 ^ (ε / 2), mul_pos (mul_pos hCp hCm) (by positivity), max Up 2, le_max_right _ _,
    fun U hU u hu hq1 hq2 hqe ξ hξ1 hξ2 hξ3 => ?_⟩
  have hUp' : Up ≤ U := le_trans (le_max_left _ _) hU
  have hU2 : 2 ≤ U := le_trans (le_max_right _ _) hU
  have hUpos : 0 < U := by linarith
  have hxg : (8801 / 10000 : ℝ) ≤ ξ.re := hξ1
  have hpos : 0 < ξ.re := by linarith
  have hnp := ((FixedData.pkg D).nonprincipal u hu).2
  obtain ⟨g, hgd, hgξ⟩ := RowHeckeBridge.hecke_exists_entire D.recipe.A
    (FixedData.primMinus D u) hnp
  have hgL : ∀ s : ℂ, 1 < s.re →
      g s = Detector.idealLSeries F (FixedData.primMinus D u).character s := fun s hs => by
    rw [hgξ s (by linarith), RowHeckeBridge.hecke_eq_idealLSeries D.recipe.A
      (FixedData.primMinus D u) hnp s hs]
  obtain ⟨hgne, hginv⟩ := (hprim U hUp' u hu hq1 hq2 hqe g hgd hgL ξ hxg hξ3)
  obtain ⟨hmne, -, hminv⟩ := hmask u ξ hxg
  have hcorr := minus_mask_correspondence D u hu g hgd hgL ξ hpos
  have hq0 : 0 ≤ frequencyNorm D.recipe u := by
    unfold frequencyNorm; positivity
  have hqU : frequencyNorm D.recipe u ^ (ε / 2) ≤ (2 * U) ^ (ε / 2) :=
    Real.rpow_le_rpow hq0 hq2.le hε2.le
  have h2U : (2 * U) ^ (ε / 2) = 2 ^ (ε / 2) * U ^ (ε / 2) :=
    Real.mul_rpow (by norm_num) hUpos.le
  have hUe : U ^ (ε / 2) * U ^ (ε / 2) = U ^ ε := by
    rw [← Real.rpow_add hUpos]; congr 1; ring
  rw [hcorr]
  refine ⟨mul_ne_zero hmne hgne, ?_⟩
  rw [mul_inv, norm_mul]
  have hA1 : ‖(g ξ)⁻¹‖ ≤ Cp * U ^ (ε / 2) := hginv
  have hA2 : ‖(Detector.finiteEulerDeletionMask F
      (RawHeckeRows.rawDeletionSet ((FixedData.pkg D).U u))
      (fun v => (FixedData.primMinus D u).character v.asIdeal) ξ)⁻¹‖
        ≤ Cm * (2 ^ (ε / 2) * U ^ (ε / 2)) := by
    refine hminv.trans ?_
    rw [← h2U]
    exact mul_le_mul_of_nonneg_left hqU hCm.le
  calc ‖(Detector.finiteEulerDeletionMask F
      (RawHeckeRows.rawDeletionSet ((FixedData.pkg D).U u))
      (fun v => (FixedData.primMinus D u).character v.asIdeal) ξ)⁻¹‖ * ‖(g ξ)⁻¹‖
      ≤ (Cm * (2 ^ (ε / 2) * U ^ (ε / 2))) * (Cp * U ^ (ε / 2)) :=
        mul_le_mul hA2 hA1 (norm_nonneg _)
          (mul_nonneg hCm.le (mul_nonneg (by positivity) (Real.rpow_nonneg hUpos.le _)))
    _ = Cp * Cm * 2 ^ (ε / 2) * U ^ ε := by rw [← hUe]; ring

theorem raw_reciprocal_right :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
      ∀ ξ : ℂ, Scales.rightLine ≤ ξ.re →
        (FixedData.pkg D).minus u ξ ≠ 0 ∧ ‖((FixedData.pkg D).minus u ξ)⁻¹‖ ≤ C := by
  have hx1 : (1 : ℝ) < Scales.rightLine := by rw [Scales.rightLine_eq]; norm_num
  obtain ⟨C, hC, h⟩ := RawRightHecke31.minus_right D Scales.rightLine hx1
  exact ⟨C, hC, fun u _ ξ hξ => ⟨(h u ξ hξ).1, (h u ξ hξ).2.2⟩⟩

end

end DedekindZetaZeroFree.Quantitative.RawReciprocal31

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.Reciprocals.Rectangles
section








namespace DedekindZetaZeroFree.Quantitative.Recip

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.DetectorDef DedekindZetaZeroFree.Quantitative.DetectorHeight
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem recip_bound (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ Uε : ℝ, 2 ≤ Uε ∧ ∀ U : ℝ, Uε ≤ U →
      ∀ u : D.Row, u.toFrequency.u ≠ 1 → U ≤ D.q u → D.q u < 2 * U → u ∉ exceptionalSet D ρ U →
        ∀ s : ℂ, Scales.goodLine ≤ s.re → |s.im| ≤ 2 * U ^ ρ →
          D.Llam u s ≠ 0 ∧ ‖(D.Llam u s)⁻¹‖ ≤ C * U ^ ε := by
  intro ε hε
  obtain ⟨Cr, hCr, Ur, hUr, hr⟩ :=
    ReciprocalPrimitive.reciprocal_primitive D A_F ρ hA hconv hρ (ε / 2) (by linarith)
  obtain ⟨Cm, hCm, hm⟩ :=
    EulerDeletion.euler_product_bound_with_S D Scales.goodLine (by norm_num [Scales.goodLine]) (ε / 2)
      (by linarith)
  have hxg : (0 : ℝ) < Scales.goodLine := by norm_num [Scales.goodLine]
  refine ⟨Cm * 2 ^ (ε / 2) * Cr, mul_pos (mul_pos hCm (Real.rpow_pos_of_pos (by norm_num) _)) hCr,
    max Ur 2, le_max_right _ _, ?_⟩
  intro U hU u hu hU1 hU2 hexc s hs hIm
  have h2U : 2 ≤ U := le_trans (le_max_right _ _) hU
  have hUr' : Ur ≤ U := le_trans (le_max_left _ _) hU
  have hU0 : 0 < U := by linarith
  have hsre : 0 < s.re := lt_of_lt_of_le hxg hs
  have hq1 : (1 : ℝ) ≤ D.q u := le_trans (by linarith) hU1
  have hnp := (RowNonprincipal.inducers_nonprincipal D u hu).2
  obtain ⟨g, hg, hgL⟩ := RowHeckeBridge.hecke_exists_entire D.recipe.A (D.omega u) hnp
  have hg1 : ∀ z : ℂ, 1 < z.re → g z = Detector.idealLSeries F (D.omega u).character z :=
    fun z hz => (hgL z (by linarith [hz])).trans
      (RowHeckeBridge.hecke_eq_idealLSeries D.recipe.A (D.omega u) hnp z hz)
  obtain ⟨hgne, hginv⟩ := hr U hUr' u hu hU1 hU2 hexc g hg hg1 s hs hIm
  have hLe : D.Llam u s = Detector.finiteEulerDeletionMask F (RowHeckeBridge.deletionSet D u)
      (fun v => (D.omega u).character v.asIdeal) s * g s := by
    rw [RowAnalyticContinuation.Llam_eq_mask_mul_hecke D u hu s hsre, hgL s hsre]
  have hMne := RowHeckeBridge.mask_ne_zero (D.omega u) _ (RowHeckeBridge.deletionSet_finite D u) s hsre
  have hmask := (RowHeckeBridge.mask_norm_le D u (D.omega u) Scales.goodLine hxg s hs).2
  have hP := (hm u hq1).2
  have hPnn : 0 ≤ ∏ p ∈ EulerDeletion.rowPrimesWithS D u,
      (1 - (Ideal.absNorm p : ℝ) ^ (-Scales.goodLine))⁻¹ :=
    le_trans (norm_nonneg _) hmask
  have hq : D.q u ^ (ε / 2) ≤ (2 * U) ^ (ε / 2) :=
    Real.rpow_le_rpow (by linarith) hU2.le (by linarith)
  have h2U' : (2 * U) ^ (ε / 2) = 2 ^ (ε / 2) * U ^ (ε / 2) :=
    Real.mul_rpow (by norm_num) hU0.le
  have hUe : U ^ (ε / 2) * U ^ (ε / 2) = U ^ ε := by
    rw [← Real.rpow_add hU0]; congr 1; ring
  have hUpos : 0 ≤ Cr * U ^ (ε / 2) := mul_nonneg hCr.le (Real.rpow_nonneg hU0.le _)
  refine ⟨?_, ?_⟩
  · rw [hLe]; exact mul_ne_zero hMne hgne
  · rw [hLe, mul_inv, norm_mul]
    calc ‖(Detector.finiteEulerDeletionMask F (RowHeckeBridge.deletionSet D u)
          (fun v => (D.omega u).character v.asIdeal) s)⁻¹‖ * ‖(g s)⁻¹‖
        ≤ (∏ p ∈ EulerDeletion.rowPrimesWithS D u,
          (1 - (Ideal.absNorm p : ℝ) ^ (-Scales.goodLine))⁻¹) * (Cr * U ^ (ε / 2)) :=
          mul_le_mul hmask hginv (norm_nonneg _) hPnn
      _ ≤ (Cm * D.q u ^ (ε / 2)) * (Cr * U ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_right hP hUpos
      _ ≤ (Cm * (2 ^ (ε / 2) * U ^ (ε / 2))) * (Cr * U ^ (ε / 2)) := by
          apply mul_le_mul_of_nonneg_right _ hUpos
          exact mul_le_mul_of_nonneg_left (h2U' ▸ hq) hCm.le
      _ = (Cm * 2 ^ (ε / 2) * Cr) * U ^ ε := by rw [← hUe]; ring

theorem recip_card (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      (exceptionalSet D ρ U).Finite ∧
        ((exceptionalSet D ρ U).ncard : ℝ) ≤ C * U ^ DetectorDef.α :=
  Detect.exceptionalSet_card D A_F ρ hA hconv hρ

end

end DedekindZetaZeroFree.Quantitative.Recip

end

-- Begin source: DedekindZetaZeroFree.Analysis.ContourIntegration.KernelWeightIntegration
section






namespace DedekindZetaZeroFree.Quantitative.KernelWeightIntegration

noncomputable section

open DedekindZetaZeroFree MeasureTheory DedekindZetaZeroFree.Quantitative.WeightConvolution

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem one_add_abs_rpow_integrable (B : ℝ) (hB : 1 < B) :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-B)) volume := by
  have := integrable_one_add_norm (μ := volume) (E := ℝ) (r := B) (by norm_num; linarith)
  simpa [Real.norm_eq_abs] using this

theorem joint_integral_bound (a₁ b₁ a₂ b₂ x₀ x₁ : ℝ) (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁)
    (hab₂ : a₂ ≤ b₂) (hx : x₀ ≤ x₁) (B k : ℝ) (hB : 0 < B) (hk : 0 ≤ k) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ ξ : ℂ, x₀ ≤ ξ.re → ξ.re ≤ x₁ →
      ∀ v y : ℝ, a₁ ≤ v → v ≤ b₁ → a₂ ≤ y → y ≤ b₂ →
      ∀ (C : ℝ), 0 ≤ C → ∀ Fn : ℝ × ℝ → ℂ, AEStronglyMeasurable Fn volume →
        (∀ p, ‖Fn p‖ ≤ C * weightModulus D ξ v y p * (2 + |p.1| + |p.2| + |ξ.im|) ^ k) →
        Integrable Fn volume ∧
          ‖∫ p, Fn p‖ ≤ C * Cw * (1 + |ξ.im|) ^ (-B) := by
  obtain ⟨C, hC0, hdec⟩ := weight_kernel_decay D a₁ b₁ a₂ b₂ x₀ x₁ ha₁ hab₁ hab₂ hx B k hB hk
  refine ⟨C, hC0, fun ξ hx0 hx1 v y hv1 hv2 hy1 hy2 Cc hCc Fn hmeas hbd => ?_⟩
  obtain ⟨hint, hle⟩ := hdec ξ hx0 hx1 v y hv1 hv2 hy1 hy2
  have hI' : Integrable (fun p : ℝ × ℝ => Cc * (weightModulus D ξ v y p *
      (2 + |p.1| + |p.2| + |ξ.im|) ^ k)) volume := hint.const_mul Cc
  refine ⟨Integrable.mono' hI' hmeas (Filter.Eventually.of_forall fun p => by
    simpa only [mul_assoc] using hbd p), ?_⟩
  calc ‖∫ p, Fn p‖ ≤ ∫ p, ‖Fn p‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p, Cc * (weightModulus D ξ v y p * (2 + |p.1| + |p.2| + |ξ.im|) ^ k) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => norm_nonneg _) hI'
          (Filter.Eventually.of_forall fun p => by simpa only [mul_assoc] using hbd p)
    _ = Cc * ∫ p, weightModulus D ξ v y p * (2 + |p.1| + |p.2| + |ξ.im|) ^ k :=
        integral_const_mul _ _
    _ ≤ Cc * (C * (1 + |ξ.im|) ^ (-B)) := mul_le_mul_of_nonneg_left hle hCc
    _ = Cc * C * (1 + |ξ.im|) ^ (-B) := by ring

theorem nested_integral_bound (a₁ b₁ a₂ b₂ x₀ x₁ : ℝ) (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁)
    (hab₂ : a₂ ≤ b₂) (hx : x₀ ≤ x₁) (B k : ℝ) (hB : 0 < B) (hk : 0 ≤ k) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ ξ : ℂ, x₀ ≤ ξ.re → ξ.re ≤ x₁ →
      ∀ v y : ℝ, a₁ ≤ v → v ≤ b₁ → a₂ ≤ y → y ≤ b₂ →
      ∀ (C : ℝ), 0 ≤ C → ∀ G : ℂ → ℂ → ℂ,
        AEStronglyMeasurable (fun p : ℝ × ℝ =>
          G ((y : ℂ) + (p.2 : ℂ) * Complex.I) ((v : ℂ) + (p.1 : ℂ) * Complex.I)) volume →
        (∀ p : ℝ × ℝ, ‖G ((y : ℂ) + (p.2 : ℂ) * Complex.I) ((v : ℂ) + (p.1 : ℂ) * Complex.I)‖ ≤
          C * weightModulus D ξ v y p * (2 + |p.1| + |p.2| + |ξ.im|) ^ k) →
        Integrable (fun p : ℝ × ℝ =>
          G ((y : ℂ) + (p.2 : ℂ) * Complex.I) ((v : ℂ) + (p.1 : ℂ) * Complex.I)) volume ∧
        (∀ᵐ t : ℝ ∂volume, Integrable (fun s : ℝ =>
          G ((y : ℂ) + (t : ℂ) * Complex.I) ((v : ℂ) + (s : ℂ) * Complex.I)) volume) ∧
        Integrable (fun t : ℝ =>
          comparisonVerticalIntegral v (fun z => G ((y : ℂ) + (t : ℂ) * Complex.I) z)) volume ∧
        ‖comparisonVerticalIntegral y (fun w => comparisonVerticalIntegral v (fun z => G w z))‖ ≤
          ((2 * Real.pi)⁻¹) ^ 2 * (C * Cw * (1 + |ξ.im|) ^ (-B)) := by
  obtain ⟨Cw, hCw0, hCw⟩ := joint_integral_bound D a₁ b₁ a₂ b₂ x₀ x₁ ha₁ hab₁ hab₂ hx B k hB hk
  refine ⟨Cw, hCw0, fun ξ hx0 hx1 v y hv1 hv2 hy1 hy2 C hC G hmeas hbd => ?_⟩
  obtain ⟨hint, hle⟩ := hCw ξ hx0 hx1 v y hv1 hv2 hy1 hy2 C hC
    (fun p : ℝ × ℝ => G ((y : ℂ) + (p.2 : ℂ) * Complex.I) ((v : ℂ) + (p.1 : ℂ) * Complex.I))
    hmeas hbd
  have hle' : ‖∫ p : ℝ × ℝ, G ((y : ℂ) + (p.2 : ℂ) * Complex.I)
      ((v : ℂ) + (p.1 : ℂ) * Complex.I)‖ ≤ C * Cw * (1 + |ξ.im|) ^ (-B) := hle
  have hint' : Integrable (fun p : ℝ × ℝ =>
      G ((y : ℂ) + (p.2 : ℂ) * Complex.I) ((v : ℂ) + (p.1 : ℂ) * Complex.I))
      (volume.prod volume) := hint
  have hfub : ∫ p : ℝ × ℝ, G ((y : ℂ) + (p.2 : ℂ) * Complex.I) ((v : ℂ) + (p.1 : ℂ) * Complex.I)
      = ∫ t : ℝ, ∫ s : ℝ, G ((y : ℂ) + (t : ℂ) * Complex.I) ((v : ℂ) + (s : ℂ) * Complex.I) :=
    integral_prod_symm _ hint'
  refine ⟨hint, hint'.prod_left_ae, ?_, ?_⟩
  · simp only [comparisonVerticalIntegral]
    exact (hint'.integral_prod_right).const_mul _
  · have e : comparisonVerticalIntegral y (fun w => comparisonVerticalIntegral v (fun z => G w z))
        = (2 * (Real.pi : ℂ))⁻¹ * ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ p : ℝ × ℝ, G ((y : ℂ) + (p.2 : ℂ) * Complex.I)
            ((v : ℂ) + (p.1 : ℂ) * Complex.I)) := by
      rw [hfub]
      simp only [comparisonVerticalIntegral, integral_const_mul]
    have hpi : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
    have h2 : ((2 * (Real.pi : ℂ))⁻¹) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [e, h2, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi]
    calc (2 * Real.pi)⁻¹ * ((2 * Real.pi)⁻¹ * ‖∫ p : ℝ × ℝ, G ((y : ℂ) + (p.2 : ℂ) * Complex.I)
            ((v : ℂ) + (p.1 : ℂ) * Complex.I)‖)
        ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi)⁻¹ * (C * Cw * (1 + |ξ.im|) ^ (-B))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle' hpi) hpi
      _ = ((2 * Real.pi)⁻¹) ^ 2 * (C * Cw * (1 + |ξ.im|) ^ (-B)) := by ring

theorem section_integrable (a₁ b₁ a₂ b₂ x₀ x₁ : ℝ) (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁)
    (hab₂ : a₂ ≤ b₂) (hx : x₀ ≤ x₁) (k : ℝ) (hk : 0 ≤ k) :
    ∀ ξ : ℂ, x₀ ≤ ξ.re → ξ.re ≤ x₁ →
      ∀ v y : ℝ, a₁ ≤ v → v ≤ b₁ → a₂ ≤ y → y ≤ b₂ →
      ∀ (C : ℝ), ∀ Fn : ℝ × ℝ → ℂ, Continuous Fn →
        (∀ p, ‖Fn p‖ ≤ C * weightModulus D ξ v y p * (2 + |p.1| + |p.2| + |ξ.im|) ^ k) →
        ∀ t : ℝ, Integrable (fun s : ℝ => Fn (s, t)) volume := by
  intro ξ hx0 hx1 v y hv1 hv2 hy1 hy2 C Fn hFc hbd t
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k + 2 ≤ (n : ℝ) :=
    ⟨⌈k⌉₊ + 2, by have := Nat.le_ceil k; push_cast; linarith⟩
  obtain ⟨C1, hC1⟩ := D.M_vertical_decay a₁ b₁ ha₁ hab₁ n
  have hB : 1 < (n : ℝ) - k := by linarith
  have hexpb : ∀ s : ℝ, ‖Complex.exp ((ξ + ((v : ℂ) + (s : ℂ) * Complex.I) - 1) ^ 2)‖ ≤
      Real.exp ((|x₀ + a₁ - 1| + |x₁ + b₁ - 1|) ^ 2) := by
    intro s
    rw [Complex.norm_exp]
    have hre : ((ξ + ((v : ℂ) + (s : ℂ) * Complex.I) - 1) ^ 2).re =
        (ξ.re + v - 1) ^ 2 - (ξ.im + s) ^ 2 := by
      simp [pow_two] <;> ring
    rw [hre]
    apply Real.exp_le_exp.mpr
    have hsq : (ξ.re + v - 1) ^ 2 ≤ (|x₀ + a₁ - 1| + |x₁ + b₁ - 1|) ^ 2 :=
      sq_le_sq' (by linarith [neg_abs_le (x₀ + a₁ - 1), abs_nonneg (x₁ + b₁ - 1)])
        (by linarith [le_abs_self (x₁ + b₁ - 1), abs_nonneg (x₀ + a₁ - 1)])
    linarith [sq_nonneg (ξ.im + s)]
  have hMn : ∀ s : ℝ, ‖D.M ((v : ℂ) + (s : ℂ) * Complex.I)‖ ≤
      |C1| * (1 + |s|) ^ (-(n : ℝ)) := by
    intro s
    have h := hC1 ((v : ℂ) + (s : ℂ) * Complex.I) (by simpa using hv1) (by simpa using hv2)
    have h' : (1 + |s|) ^ n * ‖D.M ((v : ℂ) + (s : ℂ) * Complex.I)‖ ≤ |C1| := by
      simpa using h.trans (le_abs_self _)
    have hpos : (0 : ℝ) < 1 + |s| := by positivity
    rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos n),
      mul_comm]
    exact h'
  have key : ∀ s : ℝ, ‖Fn (s, t)‖ ≤
      (|C| * Real.exp ((|x₀ + a₁ - 1| + |x₁ + b₁ - 1|) ^ 2) * |C1| *
        ‖D.W1Hat ((y : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |t| + |ξ.im|) ^ k) *
        (1 + |s|) ^ (-((n : ℝ) - k)) := by
    intro s
    have hs : ‖Fn (s, t)‖ ≤ C * weightModulus D ξ v y (s, t) * (2 + |s| + |t| + |ξ.im|) ^ k :=
      hbd (s, t)
    have hwm : weightModulus D ξ v y (s, t) =
        ‖Complex.exp ((ξ + ((v : ℂ) + (s : ℂ) * Complex.I) - 1) ^ 2)‖ *
          ‖D.M ((v : ℂ) + (s : ℂ) * Complex.I)‖ *
          ‖D.W1Hat ((y : ℂ) + (t : ℂ) * Complex.I)‖ := by
      simp only [weightModulus, norm_mul]
    have hwm0 : 0 ≤ weightModulus D ξ v y (s, t) := by
      rw [hwm]; positivity
    have hP0 : 0 ≤ (2 + |s| + |t| + |ξ.im|) ^ k := by positivity
    have h1 : 2 + |s| + |t| + |ξ.im| ≤ (1 + |s|) * (2 + |t| + |ξ.im|) := by
      nlinarith [abs_nonneg s, abs_nonneg t, abs_nonneg ξ.im,
        mul_nonneg (abs_nonneg s) (add_nonneg (abs_nonneg t) (abs_nonneg ξ.im))]
    have hP : (2 + |s| + |t| + |ξ.im|) ^ k ≤ (1 + |s|) ^ k * (2 + |t| + |ξ.im|) ^ k := by
      calc (2 + |s| + |t| + |ξ.im|) ^ k ≤ ((1 + |s|) * (2 + |t| + |ξ.im|)) ^ k :=
            Real.rpow_le_rpow (by positivity) h1 hk
        _ = _ := Real.mul_rpow (by positivity) (by positivity)
    have he := hexpb s
    have hM := hMn s
    have hu : (0 : ℝ) < 1 + |s| := by positivity
    have hexp : (1 + |s|) ^ (-(n : ℝ)) * (1 + |s|) ^ k = (1 + |s|) ^ (-((n : ℝ) - k)) := by
      rw [← Real.rpow_add hu]
      congr 1
      ring
    calc ‖Fn (s, t)‖ ≤ C * weightModulus D ξ v y (s, t) * (2 + |s| + |t| + |ξ.im|) ^ k := hs
      _ ≤ |C| * weightModulus D ξ v y (s, t) * (2 + |s| + |t| + |ξ.im|) ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hwm0) hP0
      _ = |C| * (‖Complex.exp ((ξ + ((v : ℂ) + (s : ℂ) * Complex.I) - 1) ^ 2)‖ *
          ‖D.M ((v : ℂ) + (s : ℂ) * Complex.I)‖ *
          ‖D.W1Hat ((y : ℂ) + (t : ℂ) * Complex.I)‖) *
          (2 + |s| + |t| + |ξ.im|) ^ k := by rw [hwm]
      _ ≤ |C| * (Real.exp ((|x₀ + a₁ - 1| + |x₁ + b₁ - 1|) ^ 2) *
          (|C1| * (1 + |s|) ^ (-(n : ℝ))) *
          ‖D.W1Hat ((y : ℂ) + (t : ℂ) * Complex.I)‖) *
          ((1 + |s|) ^ k * (2 + |t| + |ξ.im|) ^ k) := by gcongr
      _ = (|C| * Real.exp ((|x₀ + a₁ - 1| + |x₁ + b₁ - 1|) ^ 2) * |C1| *
          ‖D.W1Hat ((y : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |t| + |ξ.im|) ^ k) *
          ((1 + |s|) ^ (-(n : ℝ)) * (1 + |s|) ^ k) := by ring
      _ = _ := by rw [hexp]
  have hI := (one_add_abs_rpow_integrable ((n : ℝ) - k) hB).const_mul
    (|C| * Real.exp ((|x₀ + a₁ - 1| + |x₁ + b₁ - 1|) ^ 2) * |C1| *
        ‖D.W1Hat ((y : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |t| + |ξ.im|) ^ k)
  exact Integrable.mono' hI
    ((hFc.comp (by fun_prop : Continuous fun s : ℝ => (s, t))).aestronglyMeasurable)
    (Filter.Eventually.of_forall key)

theorem section_integrable_G (a₁ b₁ a₂ b₂ x₀ x₁ : ℝ) (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁)
    (hab₂ : a₂ ≤ b₂) (hx : x₀ ≤ x₁) (k : ℝ) (hk : 0 ≤ k) :
    ∀ ξ : ℂ, x₀ ≤ ξ.re → ξ.re ≤ x₁ →
      ∀ v y : ℝ, a₁ ≤ v → v ≤ b₁ → a₂ ≤ y → y ≤ b₂ →
      ∀ (C : ℝ) (G : ℂ → ℂ → ℂ), Continuous (fun p : ℂ × ℂ => G p.1 p.2) →
        (∀ p : ℝ × ℝ, ‖G ((y : ℂ) + (p.2 : ℂ) * Complex.I) ((v : ℂ) + (p.1 : ℂ) * Complex.I)‖ ≤
          C * weightModulus D ξ v y p * (2 + |p.1| + |p.2| + |ξ.im|) ^ k) →
        ∀ t : ℝ, Integrable (fun s : ℝ =>
          G ((y : ℂ) + (t : ℂ) * Complex.I) ((v : ℂ) + (s : ℂ) * Complex.I)) volume := by
  intro ξ hx0 hx1 v y hv1 hv2 hy1 hy2 C G hG hbd t
  have hc : Continuous (fun p : ℝ × ℝ =>
      G ((y : ℂ) + (p.2 : ℂ) * Complex.I) ((v : ℂ) + (p.1 : ℂ) * Complex.I)) :=
    hG.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
      ((y : ℂ) + (p.2 : ℂ) * Complex.I, (v : ℂ) + (p.1 : ℂ) * Complex.I))
  exact section_integrable D a₁ b₁ a₂ b₂ x₀ x₁ ha₁ hab₁ hab₂ hx k hk ξ hx0 hx1 v y hv1 hv2 hy1 hy2
    C _ hc hbd t

theorem vertical_integrable_of_decay (G : ℂ → ℂ) (hG : Continuous G) (x A B : ℝ) (hB : 1 < B)
    (h : ∀ t : ℝ, ‖G ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ A * (1 + |t|) ^ (-B)) :
    Integrable (fun t : ℝ => G ((x : ℂ) + (t : ℂ) * Complex.I)) volume := by
  have hI : Integrable (fun t : ℝ => A * (1 + |t|) ^ (-B)) volume := by
    have := integrable_one_add_norm (μ := volume) (E := ℝ) (r := B) (by norm_num; linarith)
    exact (by simpa [Real.norm_eq_abs] using this :
      Integrable (fun t : ℝ => (1 + |t|) ^ (-B)) volume).const_mul A
  refine Integrable.mono' hI ?_ (Filter.Eventually.of_forall fun t => h t)
  exact (hG.comp (by fun_prop)).aestronglyMeasurable

theorem vertical_integral_norm_le (G : ℂ → ℂ) (hG : Continuous G) (x A B : ℝ) (hB : 1 < B)
    (h : ∀ t : ℝ, ‖G ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ A * (1 + |t|) ^ (-B)) :
    ‖comparisonVerticalIntegral x G‖ ≤
      (2 * Real.pi)⁻¹ * (A * ∫ t : ℝ, (1 + |t|) ^ (-B)) := by
  have hI : Integrable (fun t : ℝ => (1 + |t|) ^ (-B)) volume := by
    have := integrable_one_add_norm (μ := volume) (E := ℝ) (r := B) (by norm_num; linarith)
    simpa [Real.norm_eq_abs] using this
  have hpi : (0:ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  unfold comparisonVerticalIntegral
  have h2 : ((2 * (Real.pi : ℂ))⁻¹) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi]
  apply mul_le_mul_of_nonneg_left _ hpi
  calc ‖∫ t : ℝ, G ((x : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ∫ t : ℝ, ‖G ((x : ℂ) + (t : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, A * (1 + |t|) ^ (-B) := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun t => norm_nonneg _) (hI.const_mul A)
          (Filter.Eventually.of_forall fun t => h t)
    _ = A * ∫ t : ℝ, (1 + |t|) ^ (-B) := integral_const_mul _ _

end

end DedekindZetaZeroFree.Quantitative.KernelWeightIntegration

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.KernelGrowth
section








namespace DedekindZetaZeroFree.Quantitative.RowKernelGrowth

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory DedekindZetaZeroFree.Quantitative.PoissonKernel
  DedekindZetaZeroFree.Quantitative.DetectorDef DedekindZetaZeroFree.Quantitative.DetectorHeight DedekindZetaZeroFree.Quantitative.EulerDomain
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def EntireNumerator (u : D.Row) : Prop :=
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s = D.Lpsi u s

theorem Hu_box_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : D.Row, ∀ ξ w z : ℂ, Scales.goodLine ≤ ξ.re → Scales.wLine ≤ w.re →
      Scales.zLine ≤ z.re → ‖Hu D u ξ w z‖ ≤ C * D.q u ^ ε := by
  obtain ⟨C, hC, h⟩ := EulerSubpower.Hu_subpower_boxes D ε hε
  refine ⟨C, hC, fun u ξ w z h1 h2 h3 => ?_⟩
  have hp : ((ξ, w, z) : Coordinates) ∈ boxes := by
    refine Or.inl (Or.inl ?_)
    exact ⟨h1, h2, h3⟩
  exact (h u _ hp).2

theorem zetaSCont_line_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re = Scales.zLine → ‖D.zetaSCont (6 * z)‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := RightHeckeBounds.zetaSCont_norm_le_right D (12 / 5) (by norm_num)
  refine ⟨C, hC, fun z hz => h (6 * z) ?_⟩
  have h6 : (6 * z).re = 6 * z.re := by simp [Complex.mul_re]
  rw [h6, hz]
  norm_num [Scales.zLine]

theorem Lpsi_line_bound (A_F : ℝ) (hconv : ConvexityExponent D A_F) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : D.Row, u.toFrequency.u ≠ 1 → EntireNumerator D u → ∀ U : ℝ, 2 ≤ U →
      U ≤ D.q u → D.q u < 2 * U → ∀ w : ℂ, w.re = Scales.wLine →
        ‖D.Lpsi u w‖ ≤ C * U ^ ((11 / 25 : ℝ) + ε) * (2 + |w.im|) ^ A_F := by
  obtain ⟨C, hC, h⟩ := hconv.1 ε hε
  refine ⟨C, hC, fun u hu1 hent U hU hq1 hq2 w hw => ?_⟩
  obtain ⟨g, hg, hgeq⟩ := hent
  have hy : Scales.wLine = 3 / 25 := by unfold Scales.wLine; norm_num
  have hw0 : 0 < w.re := by rw [hw, hy]; norm_num
  have e : D.Lpsi u w = g w :=
    (RowAnalyticContinuation.entire_eq_Lpsi D u hu1 hg hgeq w hw0).symm
  have hwe : w = ((Scales.wLine : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hw]
  have key := h u hu1 U hU hq1 hq2 g hg hgeq w.im
  calc ‖D.Lpsi u w‖ = ‖g (((Scales.wLine : ℝ) : ℂ) + (w.im : ℂ) * Complex.I)‖ := by
        rw [e, ← hwe]
    _ ≤ C * U ^ ((11 / 25 : ℝ) + ε) * (2 + |w.im|) ^ A_F := by
        rw [hy]; exact key

theorem Llam_inv_right_line (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : D.Row, u.toFrequency.u ≠ 1 → ∀ U : ℝ, 2 ≤ U → U ≤ D.q u → D.q u < 2 * U →
      ∀ ξ : ℂ, ξ.re = Scales.rightLine → D.Llam u ξ ≠ 0 ∧ ‖(D.Llam u ξ)⁻¹‖ ≤ C * U ^ ε := by
  have hx1 : (1 : ℝ) < Scales.rightLine := by rw [Scales.rightLine_eq]; norm_num
  obtain ⟨C, hC, h⟩ := RightHeckeBounds.Llam_inv_norm_le_right D Scales.rightLine hx1
  refine ⟨C, hC, fun u _ U hU _ _ ξ hξ => ?_⟩
  have hUe : 1 ≤ U ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hne : D.Llam u ξ ≠ 0 :=
    RightHeckeBounds.Llam_ne_zero_of_one_lt D u ξ (by rw [hξ]; exact hx1)
  refine ⟨hne, ?_⟩
  calc ‖(D.Llam u ξ)⁻¹‖ ≤ C := h u ξ hξ.ge
    _ ≤ C * U ^ ε := le_mul_of_one_le_right hC.le hUe

private theorem recip_bound' (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ Uε : ℝ, 2 ≤ Uε ∧ ∀ U : ℝ, Uε ≤ U →
      ∀ u : D.Row, u.toFrequency.u ≠ 1 → U ≤ D.q u → D.q u < 2 * U → u ∉ exceptionalSet D ρ U →
        ∀ s : ℂ, Scales.goodLine ≤ s.re → |s.im| ≤ 2 * U ^ ρ →
          D.Llam u s ≠ 0 ∧ ‖(D.Llam u s)⁻¹‖ ≤ C * U ^ ε :=
  Recip.recip_bound D A_F ρ hA hconv hρ ε hε

private theorem rowFactor_combine (u : D.Row) (U : ℝ) (hU : 0 < U) (hq : D.q u < 2 * U)
    (hq0 : 0 < D.q u) (ε : ℝ) (hε : 0 < ε) (ξ w z : ℂ) (C1 C2 C3 C4 P : ℝ)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4) (hP : 0 ≤ P)
    (hz : ‖D.zetaSCont (6 * z)‖ ≤ C1)
    (hL : ‖D.Lpsi u w‖ ≤ C2 * U ^ ((11 / 25 : ℝ) + ε / 3) * P)
    (hHu : ‖Hu D u ξ w z‖ ≤ C3 * D.q u ^ (ε / 3))
    (hinv : ‖(D.Llam u ξ)⁻¹‖ ≤ C4 * U ^ (ε / 3)) :
    ‖rowFactor D u ξ w z‖ ≤ (C1 * C2 * C3 * C4 * 2 ^ (ε / 3)) * U ^ ((11 / 25 : ℝ) + ε) * P := by
  have e : ‖rowFactor D u ξ w z‖ =
      ‖D.zetaSCont (6 * z)‖ * ‖D.Lpsi u w‖ * ‖(D.Llam u ξ)⁻¹‖ * ‖Hu D u ξ w z‖ := by
    unfold rowFactor
    simp only [div_eq_mul_inv, norm_mul]
  have hq2 : D.q u ^ (ε / 3) ≤ 2 ^ (ε / 3) * U ^ (ε / 3) := by
    rw [← Real.mul_rpow (by norm_num) hU.le]
    exact Real.rpow_le_rpow hq0.le hq.le (by positivity)
  have hU3 : U ^ ((11 / 25 : ℝ) + ε / 3) * U ^ (ε / 3) * U ^ (ε / 3) =
      U ^ ((11 / 25 : ℝ) + ε) := by
    rw [← Real.rpow_add hU, ← Real.rpow_add hU]
    congr 1
    ring
  have hHu' : ‖Hu D u ξ w z‖ ≤ C3 * (2 ^ (ε / 3) * U ^ (ε / 3)) :=
    hHu.trans (mul_le_mul_of_nonneg_left hq2 hC3)
  have hA : 0 ≤ C1 * (C2 * U ^ ((11 / 25 : ℝ) + ε / 3) * P) := by positivity
  have hB : 0 ≤ C1 * (C2 * U ^ ((11 / 25 : ℝ) + ε / 3) * P) * (C4 * U ^ (ε / 3)) := by
    positivity
  calc ‖rowFactor D u ξ w z‖
      = ‖D.zetaSCont (6 * z)‖ * ‖D.Lpsi u w‖ * ‖(D.Llam u ξ)⁻¹‖ * ‖Hu D u ξ w z‖ := e
    _ ≤ C1 * (C2 * U ^ ((11 / 25 : ℝ) + ε / 3) * P) * (C4 * U ^ (ε / 3)) *
          (C3 * (2 ^ (ε / 3) * U ^ (ε / 3))) :=
        mul_le_mul (mul_le_mul (mul_le_mul hz hL (norm_nonneg _) hC1) hinv (norm_nonneg _) hA)
          hHu' (norm_nonneg _) hB
    _ = (C1 * C2 * C3 * C4 * 2 ^ (ε / 3)) *
          (U ^ ((11 / 25 : ℝ) + ε / 3) * U ^ (ε / 3) * U ^ (ε / 3)) * P := by ring
    _ = (C1 * C2 * C3 * C4 * 2 ^ (ε / 3)) * U ^ ((11 / 25 : ℝ) + ε) * P := by rw [hU3]

theorem rowFactor_rect_bound (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ u : D.Row, u.toFrequency.u ≠ 1 →
      EntireNumerator D u → U ≤ D.q u → D.q u < 2 * U → u ∉ exceptionalSet D ρ U →
      ∀ ξ w z : ℂ, Scales.goodLine ≤ ξ.re → |ξ.im| ≤ 2 * U ^ ρ → w.re = Scales.wLine →
        z.re = Scales.zLine →
          ‖rowFactor D u ξ w z‖ ≤ C * U ^ ((11 / 25 : ℝ) + ε) * (2 + |w.im|) ^ A_F := by
  obtain ⟨C1, hC1, h1⟩ := zetaSCont_line_bound D
  obtain ⟨C2, hC2, h2⟩ := Lpsi_line_bound D A_F hconv (ε / 3) (by positivity)
  obtain ⟨C3, hC3, h3⟩ := Hu_box_bound D (ε / 3) (by positivity)
  obtain ⟨C4, hC4, U4, hU4, h4⟩ := recip_bound' D A_F ρ hA hconv hρ (ε / 3) (by positivity)
  refine ⟨C1 * C2 * C3 * C4 * 2 ^ (ε / 3), by positivity, U4, hU4, ?_⟩
  intro U hU u hu1 hent hqU hqU2 hex ξ w z hξ hξim hw hz
  have hU2 : 2 ≤ U := hU4.trans hU
  have hU0 : 0 < U := by linarith
  have hq0 : 0 < D.q u := by linarith
  obtain ⟨_, hinv⟩ := h4 U hU u hu1 hqU hqU2 hex ξ hξ hξim
  exact rowFactor_combine D u U hU0 hqU2 hq0 ε hε ξ w z C1 C2 C3 C4 _ hC1.le hC2.le hC3.le
    hC4.le (by positivity) (h1 z hz) (h2 u hu1 hent U hU2 hqU hqU2 w hw)
    (h3 u ξ w z hξ hw.ge hz.ge) hinv

theorem rowFactor_right_bound (A_F : ℝ) (hconv : ConvexityExponent D A_F)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 2 ≤ U → ∀ u : D.Row, u.toFrequency.u ≠ 1 →
      EntireNumerator D u → U ≤ D.q u → D.q u < 2 * U →
      ∀ ξ w z : ℂ, ξ.re = Scales.rightLine → w.re = Scales.wLine → z.re = Scales.zLine →
        ‖rowFactor D u ξ w z‖ ≤ C * U ^ ((11 / 25 : ℝ) + ε) * (2 + |w.im|) ^ A_F := by
  obtain ⟨C1, hC1, h1⟩ := zetaSCont_line_bound D
  obtain ⟨C2, hC2, h2⟩ := Lpsi_line_bound D A_F hconv (ε / 3) (by positivity)
  obtain ⟨C3, hC3, h3⟩ := Hu_box_bound D (ε / 3) (by positivity)
  obtain ⟨C4, hC4, h4⟩ := Llam_inv_right_line D (ε / 3) (by positivity)
  refine ⟨C1 * C2 * C3 * C4 * 2 ^ (ε / 3), by positivity, ?_⟩
  intro U hU2 u hu1 hent hqU hqU2 ξ w z hξ hw hz
  have hU0 : 0 < U := by linarith
  have hq0 : 0 < D.q u := by linarith
  have hxg : Scales.goodLine ≤ ξ.re := by
    rw [hξ, Scales.rightLine_eq]
    unfold Scales.goodLine
    norm_num
  obtain ⟨_, hinv⟩ := h4 u hu1 U hU2 hqU hqU2 ξ hξ
  exact rowFactor_combine D u U hU0 hqU2 hq0 ε hε ξ w z C1 C2 C3 C4 _ hC1.le hC2.le hC3.le
    hC4.le (by positivity) (h1 z hz) (h2 u hu1 hent U hU2 hqU hqU2 w hw)
    (h3 u ξ w z hxg hw.ge hz.ge) hinv

theorem K_norm_eq (u : D.Row) (hq : 0 < D.q u) (ξ : ℂ) (v y : ℝ) (p : ℝ × ℝ) (Z : ℝ)
    (hZ : 0 < Z) :
    ‖K D u ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I) ((v : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ =
      Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * v + Scales.yExponent * (y - 1)) * D.q u ^ (-v) *
        WeightConvolution.weightModulus D ξ v y p *
        ‖rowFactor D u ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I)
          ((v : ℂ) + (p.1 : ℂ) * Complex.I)‖ := by
  unfold K kernelWith
  have hZc : (0 : ℝ) < Z := hZ
  have hqc : (0 : ℝ) < D.q u := hq
  have hre : ∀ A B C X E R : ℂ, A * B * C * X * E * R = A * E * (B * C * X) * R := by
    intro A B C X E R; ring
  have hkey : ∀ A E X R : ℂ, ‖A * E * X * R‖ = ‖A‖ * ‖E‖ * ‖X‖ * ‖R‖ := by
    intro A E X R; simp only [norm_mul]
  rw [hre, hkey]
  unfold WeightConvolution.weightModulus
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hZc, Complex.norm_cpow_eq_rpow_re_of_pos hqc]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im,
    Complex.natCast_re, Complex.natCast_im, Complex.ofReal_natCast]
  simp only [zero_mul, mul_zero, sub_zero, add_zero, zero_add, zero_sub]
  try ring_nf

private theorem K_majorant_aux (u : D.Row) (U : ℝ) (hU0 : 0 < U) (hqU : U ≤ D.q u)
    (ε A_F C x : ℝ) (hC : 0 ≤ C) (ξ : ℂ) (hx : ξ.re = x) (Z : ℝ) (hZ : 0 < Z) (p : ℝ × ℝ)
    (hR : ‖rowFactor D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
        ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I)‖ ≤
      C * U ^ ((11 / 25 : ℝ) + ε) * (2 + |p.2|) ^ A_F) :
    ‖K D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
        ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
      C * Z ^ (Scales.xExponent / 2 + x - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1)) *
        U ^ ((11 / 25 : ℝ) + ε - Scales.zLine) *
        (WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p * (2 + |p.2|) ^ A_F) := by
  have hq0 : 0 < D.q u := lt_of_lt_of_le hU0 hqU
  rw [K_norm_eq D u hq0 ξ Scales.zLine Scales.wLine p Z hZ, hx]
  have hqz : D.q u ^ (-Scales.zLine) ≤ U ^ (-Scales.zLine) :=
    Real.rpow_le_rpow_of_nonpos hU0 hqU (by unfold Scales.zLine; norm_num)
  have hsplit : U ^ ((11 / 25 : ℝ) + ε - Scales.zLine) =
      U ^ (-Scales.zLine) * U ^ ((11 / 25 : ℝ) + ε) := by
    rw [← Real.rpow_add hU0]
    congr 1
    ring
  rw [hsplit]
  have hW : 0 ≤ WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p := by
    unfold WeightConvolution.weightModulus
    exact norm_nonneg _
  have hZp : 0 ≤ Z ^ (Scales.xExponent / 2 + x - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1)) :=
    Real.rpow_nonneg hZ.le _
  have hUz : 0 ≤ U ^ (-Scales.zLine) := Real.rpow_nonneg hU0.le _
  have h1 : Z ^ (Scales.xExponent / 2 + x - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1)) *
        D.q u ^ (-Scales.zLine) *
        WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p ≤
      Z ^ (Scales.xExponent / 2 + x - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1)) *
        U ^ (-Scales.zLine) *
        WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqz hZp) hW
  have h2 : 0 ≤ C * U ^ ((11 / 25 : ℝ) + ε) * (2 + |p.2|) ^ A_F := by positivity
  calc _ ≤ Z ^ (Scales.xExponent / 2 + x - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1)) *
        U ^ (-Scales.zLine) *
        WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
        (C * U ^ ((11 / 25 : ℝ) + ε) * (2 + |p.2|) ^ A_F) :=
        mul_le_mul h1 hR (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem kernel_majorant_rect (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ u : D.Row, u.toFrequency.u ≠ 1 →
      EntireNumerator D u → U ≤ D.q u → D.q u < 2 * U → u ∉ exceptionalSet D ρ U →
      ∀ (ξ : ℂ) (Z : ℝ) (p : ℝ × ℝ), 0 < Z → Scales.goodLine ≤ ξ.re → |ξ.im| ≤ 2 * U ^ ρ →
        ‖K D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
            ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
          C * Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1)) *
            U ^ ((11 / 25 : ℝ) + ε - Scales.zLine) *
            (WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
              (2 + |p.2|) ^ A_F) := by
  obtain ⟨C, hC, U₀, hU₀, h⟩ := rowFactor_rect_bound D A_F ρ hA hconv hρ ε hε
  refine ⟨C, hC, U₀, hU₀, ?_⟩
  intro U hU u hu1 hent hqU hqU2 hex ξ Z p hZ hξ hξim
  have hU0 : 0 < U := by linarith
  have hw : (((Scales.wLine : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I).re = Scales.wLine := by simp
  have hz : (((Scales.zLine : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I).re = Scales.zLine := by simp
  have him : (((Scales.wLine : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I).im = p.2 := by simp
  have hR := h U hU u hu1 hent hqU hqU2 hex ξ _ _ hξ hξim hw hz
  rw [him] at hR
  exact K_majorant_aux D u U hU0 hqU ε A_F C ξ.re hC.le ξ rfl Z hZ p hR

theorem kernel_majorant_right (A_F : ℝ) (hconv : ConvexityExponent D A_F) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 2 ≤ U → ∀ u : D.Row, u.toFrequency.u ≠ 1 →
      EntireNumerator D u → U ≤ D.q u → D.q u < 2 * U →
      ∀ (ξ : ℂ) (Z : ℝ) (p : ℝ × ℝ), 0 < Z → ξ.re = Scales.rightLine →
        ‖K D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
            ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
          C * Z ^ (Scales.xExponent / 2 + Scales.rightLine - 1 + Scales.smoothingExponent * Scales.zLine +
              Scales.yExponent * (Scales.wLine - 1)) *
            U ^ ((11 / 25 : ℝ) + ε - Scales.zLine) *
            (WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
              (2 + |p.2|) ^ A_F) := by
  obtain ⟨C, hC, h⟩ := rowFactor_right_bound D A_F hconv ε hε
  refine ⟨C, hC, ?_⟩
  intro U hU2 u hu1 hent hqU hqU2 ξ Z p hZ hξ
  have hU0 : 0 < U := by linarith
  have hw : (((Scales.wLine : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I).re = Scales.wLine := by simp
  have hz : (((Scales.zLine : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I).re = Scales.zLine := by simp
  have him : (((Scales.wLine : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I).im = p.2 := by simp
  have hR := h U hU2 u hu1 hent hqU hqU2 ξ _ _ hξ hw hz
  rw [him] at hR
  exact K_majorant_aux D u U hU0 hqU ε A_F C Scales.rightLine hC.le ξ hξ Z hZ p hR

private theorem xg_pad_le_x1 : Scales.goodLine - EulerDomain.pad ≤ Scales.rightLine := by
  rw [Scales.rightLine_eq]
  unfold Scales.goodLine EulerDomain.pad
  norm_num

private theorem xg_pad_lt_x1 : Scales.goodLine - EulerDomain.pad < Scales.rightLine := by
  rw [Scales.rightLine_eq]
  unfold Scales.goodLine EulerDomain.pad
  norm_num

private theorem z₀_pos : 0 < Scales.zLine := by unfold Scales.zLine; norm_num

private theorem x_g_le_x₁ : Scales.goodLine ≤ Scales.rightLine := by
  rw [Scales.rightLine_eq]
  unfold Scales.goodLine
  norm_num

private theorem K_cont_swap (u : D.Row) (hu : u.toFrequency.u ≠ 1) (hq : 0 < D.q u) (Z : ℝ)
    (hZ : 0 < Z) (ξ : ℂ) (hx : Scales.goodLine - EulerDomain.pad ≤ ξ.re) (hξ : D.Llam u ξ ≠ 0) :
    Continuous (fun p : ℝ × ℝ => K D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
          ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z) :=
  by
  have h := RowAnalyticContinuation.K_continuous_heights D u hu hq Z hZ ξ hx hξ
  have h2 := h.comp (continuous_swap (X := ℝ) (Y := ℝ))
  exact h2

private theorem Llam_ne_rect (ρ U : ℝ) (hU : 0 ≤ U) (u : D.Row) (hu : u.toFrequency.u ≠ 1)
    (hU1 : U ≤ D.q u) (hU2 : D.q u < 2 * U) (hexc : u ∉ exceptionalSet D ρ U) (ξ : ℂ)
    (hx : Scales.goodLine ≤ ξ.re) (him : |ξ.im| ≤ 2 * U ^ ρ) : D.Llam u ξ ≠ 0 := by
  have hnn : 0 ≤ U ^ ρ := Real.rpow_nonneg hU ρ
  refine RowAnalyticContinuation.Llam_ne_zero_of_not_exceptional D ρ U u hu hU1 hU2 hexc ξ ?_
    (by linarith)
  unfold DedekindZetaZeroFree.Quantitative.DetectorDef.σ₀
  unfold Scales.goodLine at hx
  linarith

private theorem weight_dom (ξ : ℂ) (v y : ℝ) (Cc A A' : ℝ) (hCc : 0 ≤ Cc) (hA : A ≤ A')
    (hA' : 0 ≤ A') (p : ℝ × ℝ) (x : ℝ)
    (hx : x ≤ Cc * (WeightConvolution.weightModulus D ξ v y p * (2 + |p.2|) ^ A)) :
    x ≤ Cc * WeightConvolution.weightModulus D ξ v y p * (2 + |p.1| + |p.2| + |ξ.im|) ^ A' := by
  have hW : 0 ≤ WeightConvolution.weightModulus D ξ v y p := by
    unfold WeightConvolution.weightModulus
    exact norm_nonneg _
  have h0 := abs_nonneg p.1
  have h0' := abs_nonneg p.2
  have h0'' := abs_nonneg ξ.im
  have h1 : (2 + |p.2|) ^ A ≤ (2 + |p.2|) ^ A' :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hA
  have h2 : (2 + |p.2|) ^ A' ≤ (2 + |p.1| + |p.2| + |ξ.im|) ^ A' :=
    Real.rpow_le_rpow (by linarith) (by linarith) hA'
  calc x ≤ Cc * (WeightConvolution.weightModulus D ξ v y p * (2 + |p.2|) ^ A) := hx
    _ ≤ Cc * (WeightConvolution.weightModulus D ξ v y p *
          (2 + |p.1| + |p.2| + |ξ.im|) ^ A') :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1.trans h2) hW) hCc
    _ = _ := by ring

theorem K_integrable_rect (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) :
    ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ u : D.Row, u.toFrequency.u ≠ 1 →
      EntireNumerator D u → U ≤ D.q u → D.q u < 2 * U → u ∉ exceptionalSet D ρ U →
      ∀ (ξ : ℂ) (Z : ℝ), 0 < Z → Scales.goodLine ≤ ξ.re → |ξ.im| ≤ 2 * U ^ ρ →
        Integrable (fun p : ℝ × ℝ => K D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
          ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z) := by
  obtain ⟨C, hC, U₀, hU₀, h⟩ := kernel_majorant_rect D A_F ρ hA hconv hρ 1 one_pos
  refine ⟨U₀, hU₀, ?_⟩
  intro U hU u hu1 hent hqU hqU2 hex ξ Z hZ hξ hξim
  have hU2 : 2 ≤ U := hU₀.trans hU
  have hU0 : 0 < U := by linarith
  have hq0 : 0 < D.q u := by linarith
  have hne := Llam_ne_rect D ρ U hU0.le u hu1 hqU hqU2 hex ξ hξ hξim
  have hpad : (0 : ℝ) ≤ EulerDomain.pad := by unfold EulerDomain.pad; norm_num
  have hcont := K_cont_swap D u hu1 hq0 Z hZ ξ (by linarith) hne
  obtain ⟨Cw, hCw0, hCw⟩ := KernelWeightIntegration.joint_integral_bound D Scales.zLine Scales.zLine
    Scales.wLine Scales.wLine Scales.goodLine ξ.re z₀_pos le_rfl le_rfl hξ 1 A_F one_pos hA
  have hCc : 0 ≤ C * Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine +
      Scales.yExponent * (Scales.wLine - 1)) * U ^ ((11 / 25 : ℝ) + 1 - Scales.zLine) := by positivity
  exact (hCw ξ hξ le_rfl Scales.zLine Scales.wLine le_rfl le_rfl le_rfl le_rfl _ hCc _
    hcont.aestronglyMeasurable (fun p => weight_dom D ξ Scales.zLine Scales.wLine _ A_F A_F hCc le_rfl hA p _
      (by simpa only [mul_assoc] using h U hU u hu1 hent hqU hqU2 hex ξ Z p hZ hξ hξim))).1

theorem K_integrable_right (A_F : ℝ) (hconv : ConvexityExponent D A_F) :
    ∀ U : ℝ, 2 ≤ U → ∀ u : D.Row, u.toFrequency.u ≠ 1 → EntireNumerator D u → U ≤ D.q u → D.q u < 2 * U →
      ∀ (ξ : ℂ) (Z : ℝ), 0 < Z → ξ.re = Scales.rightLine →
        Integrable (fun p : ℝ × ℝ => K D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
          ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z) := by
  obtain ⟨C, hC, h⟩ := kernel_majorant_right D A_F hconv 1 one_pos
  obtain ⟨C4, hC4, h4⟩ := Llam_inv_right_line D 1 one_pos
  intro U hU2 u hu1 hent hqU hqU2 ξ Z hZ hξ
  have hU0 : 0 < U := by linarith
  have hq0 : 0 < D.q u := by linarith
  have hne := (h4 u hu1 U hU2 hqU hqU2 ξ hξ).1
  have hcont := K_cont_swap D u hu1 hq0 Z hZ ξ (by rw [hξ]; exact xg_pad_le_x1) hne
  obtain ⟨Cw, hCw0, hCw⟩ := KernelWeightIntegration.joint_integral_bound D Scales.zLine Scales.zLine
    Scales.wLine Scales.wLine ξ.re ξ.re z₀_pos le_rfl le_rfl le_rfl 1 (max A_F 0) one_pos (le_max_right _ _)
  have hCc : 0 ≤ C * Z ^ (Scales.xExponent / 2 + Scales.rightLine - 1 + Scales.smoothingExponent * Scales.zLine +
      Scales.yExponent * (Scales.wLine - 1)) * U ^ ((11 / 25 : ℝ) + 1 - Scales.zLine) := by positivity
  exact (hCw ξ le_rfl le_rfl Scales.zLine Scales.wLine le_rfl le_rfl le_rfl le_rfl _ hCc _
    hcont.aestronglyMeasurable (fun p => weight_dom D ξ Scales.zLine Scales.wLine _ A_F (max A_F 0) hCc
      (le_max_left _ _) (le_max_right _ _) p _
      (by simpa only [mul_assoc] using h U hU2 u hu1 hent hqU hqU2 ξ Z p hZ hξ))).1

theorem wzIntegral_decay_rect (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) (ε : ℝ) (hε : 0 < ε) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ u : D.Row, u.toFrequency.u ≠ 1 →
      EntireNumerator D u → U ≤ D.q u → D.q u < 2 * U → u ∉ exceptionalSet D ρ U →
      ∀ (ξ : ℂ) (Z : ℝ), 0 < Z → Scales.goodLine ≤ ξ.re → ξ.re ≤ Scales.rightLine → |ξ.im| ≤ 2 * U ^ ρ →
        ‖wzIntegral D u ξ Scales.wLine Scales.zLine Z‖ ≤
          C * Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1)) *
            U ^ ((11 / 25 : ℝ) + ε - Scales.zLine) * (1 + |ξ.im|) ^ (-B) := by
  obtain ⟨C, hC, U₀, hU₀, h⟩ := kernel_majorant_rect D A_F ρ hA hconv hρ ε hε
  obtain ⟨Cw, hCw0, hCw⟩ := KernelWeightIntegration.nested_integral_bound D Scales.zLine Scales.zLine
    Scales.wLine Scales.wLine Scales.goodLine Scales.rightLine z₀_pos le_rfl le_rfl x_g_le_x₁ B A_F hB hA
  have hc0 : 0 ≤ C * Cw * ((2 * Real.pi)⁻¹) ^ 2 :=
    mul_nonneg (mul_nonneg hC.le hCw0) (sq_nonneg _)
  refine ⟨C * Cw * ((2 * Real.pi)⁻¹) ^ 2 + 1, by linarith, U₀, hU₀, ?_⟩
  intro U hU u hu1 hent hqU hqU2 hex ξ Z hZ hξ hξ1 hξim
  have hU2 : 2 ≤ U := hU₀.trans hU
  have hU0 : 0 < U := by linarith
  have hq0 : 0 < D.q u := by linarith
  have hne := Llam_ne_rect D ρ U hU0.le u hu1 hqU hqU2 hex ξ hξ hξim
  have hpad : (0 : ℝ) ≤ EulerDomain.pad := by unfold EulerDomain.pad; norm_num
  have hcont := K_cont_swap D u hu1 hq0 Z hZ ξ (by linarith) hne
  have hCc : 0 ≤ C * Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine +
      Scales.yExponent * (Scales.wLine - 1)) * U ^ ((11 / 25 : ℝ) + ε - Scales.zLine) := by positivity
  have hle := (hCw ξ hξ hξ1 Scales.zLine Scales.wLine le_rfl le_rfl le_rfl le_rfl _ hCc
    (fun w z => K D u ξ w z Z) hcont.aestronglyMeasurable
    (fun p => weight_dom D ξ Scales.zLine Scales.wLine _ A_F A_F hCc le_rfl hA p _
      (by simpa only [mul_assoc] using h U hU u hu1 hent hqU hqU2 hex ξ Z p hZ hξ hξim))).2.2.2
  have hP : 0 ≤ Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine +
      Scales.yExponent * (Scales.wLine - 1)) * U ^ ((11 / 25 : ℝ) + ε - Scales.zLine) *
      (1 + |ξ.im|) ^ (-B) := by positivity
  calc ‖wzIntegral D u ξ Scales.wLine Scales.zLine Z‖
      ≤ ((2 * Real.pi)⁻¹) ^ 2 * ((C * Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine +
      Scales.yExponent * (Scales.wLine - 1)) * U ^ ((11 / 25 : ℝ) + ε - Scales.zLine)) * Cw *
        (1 + |ξ.im|) ^ (-B)) := hle
    _ = (C * Cw * ((2 * Real.pi)⁻¹) ^ 2) * (Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine +
      Scales.yExponent * (Scales.wLine - 1)) * U ^ ((11 / 25 : ℝ) + ε - Scales.zLine) *
      (1 + |ξ.im|) ^ (-B)) := by ring
    _ ≤ (C * Cw * ((2 * Real.pi)⁻¹) ^ 2 + 1) * (Z ^ (Scales.xExponent / 2 + ξ.re - 1 +
      Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1)) * U ^ ((11 / 25 : ℝ) + ε - Scales.zLine) *
      (1 + |ξ.im|) ^ (-B)) := mul_le_mul_of_nonneg_right (by linarith) hP
    _ = _ := by ring

theorem wzIntegral_decay_right (A_F : ℝ) (hconv : ConvexityExponent D A_F) (ε : ℝ) (hε : 0 < ε)
    (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 2 ≤ U → ∀ u : D.Row, u.toFrequency.u ≠ 1 →
      EntireNumerator D u → U ≤ D.q u → D.q u < 2 * U →
      ∀ (t : ℝ) (Z : ℝ), 0 < Z →
        ‖wzIntegral D u ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z‖ ≤
          C * Z ^ (Scales.xExponent / 2 + Scales.rightLine - 1 + Scales.smoothingExponent * Scales.zLine +
              Scales.yExponent * (Scales.wLine - 1)) *
            U ^ ((11 / 25 : ℝ) + ε - Scales.zLine) * (1 + |t|) ^ (-B) := by
  obtain ⟨C, hC, h⟩ := kernel_majorant_right D A_F hconv ε hε
  obtain ⟨C4, hC4, h4⟩ := Llam_inv_right_line D 1 one_pos
  obtain ⟨Cw, hCw0, hCw⟩ := KernelWeightIntegration.nested_integral_bound D Scales.zLine Scales.zLine
    Scales.wLine Scales.wLine Scales.rightLine Scales.rightLine z₀_pos le_rfl le_rfl le_rfl B (max A_F 0) hB
    (le_max_right _ _)
  have hc0 : 0 ≤ C * Cw * ((2 * Real.pi)⁻¹) ^ 2 :=
    mul_nonneg (mul_nonneg hC.le hCw0) (sq_nonneg _)
  refine ⟨C * Cw * ((2 * Real.pi)⁻¹) ^ 2 + 1, by linarith, ?_⟩
  intro U hU2 u hu1 hent hqU hqU2 t Z hZ
  have hU0 : 0 < U := by linarith
  have hq0 : 0 < D.q u := by linarith
  have hre : (((Scales.rightLine : ℝ) : ℂ) + (t : ℂ) * Complex.I).re = Scales.rightLine := by simp
  have him : (((Scales.rightLine : ℝ) : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  have hne := (h4 u hu1 U hU2 hqU hqU2 _ hre).1
  have hcont := K_cont_swap D u hu1 hq0 Z hZ _ (by rw [hre]; exact xg_pad_le_x1) hne
  have hCc : 0 ≤ C * Z ^ (Scales.xExponent / 2 + Scales.rightLine - 1 + Scales.smoothingExponent * Scales.zLine +
      Scales.yExponent * (Scales.wLine - 1)) * U ^ ((11 / 25 : ℝ) + ε - Scales.zLine) := by positivity
  have hle := (hCw _ hre.ge hre.le Scales.zLine Scales.wLine le_rfl le_rfl le_rfl le_rfl _ hCc
    (fun w z => K D u (((Scales.rightLine : ℝ) : ℂ) + (t : ℂ) * Complex.I) w z Z)
    hcont.aestronglyMeasurable
    (fun p => weight_dom D _ Scales.zLine Scales.wLine _ A_F (max A_F 0) hCc
      (le_max_left _ _) (le_max_right _ _) p _
      (by simpa only [mul_assoc] using h U hU2 u hu1 hent hqU hqU2 _ Z p hZ hre))).2.2.2
  rw [him] at hle
  have hP : 0 ≤ Z ^ (Scales.xExponent / 2 + Scales.rightLine - 1 + Scales.smoothingExponent * Scales.zLine +
      Scales.yExponent * (Scales.wLine - 1)) * U ^ ((11 / 25 : ℝ) + ε - Scales.zLine) *
      (1 + |t|) ^ (-B) := by positivity
  calc ‖wzIntegral D u (((Scales.rightLine : ℝ) : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z‖
      ≤ ((2 * Real.pi)⁻¹) ^ 2 * ((C * Z ^ (Scales.xExponent / 2 + Scales.rightLine - 1 + Scales.smoothingExponent * Scales.zLine +
      Scales.yExponent * (Scales.wLine - 1)) * U ^ ((11 / 25 : ℝ) + ε - Scales.zLine)) * Cw *
        (1 + |t|) ^ (-B)) := hle
    _ = (C * Cw * ((2 * Real.pi)⁻¹) ^ 2) * (Z ^ (Scales.xExponent / 2 + Scales.rightLine - 1 +
      Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1)) * U ^ ((11 / 25 : ℝ) + ε - Scales.zLine) *
      (1 + |t|) ^ (-B)) := by ring
    _ ≤ (C * Cw * ((2 * Real.pi)⁻¹) ^ 2 + 1) * (Z ^ (Scales.xExponent / 2 + Scales.rightLine - 1 +
      Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1)) * U ^ ((11 / 25 : ℝ) + ε - Scales.zLine) *
      (1 + |t|) ^ (-B)) := mul_le_mul_of_nonneg_right (by linarith) hP
    _ = _ := by ring

def nbhd (u : D.Row) : Set ℂ :=
  {ξ : ℂ | Scales.goodLine - pad < ξ.re ∧ D.Llam u ξ ≠ 0}

theorem wzIntegral_differentiableOn (A_F : ℝ) (hconv : ConvexityExponent D A_F) (u : D.Row)
    (hu1 : u.toFrequency.u ≠ 1) (hq2 : 2 ≤ D.q u)
    (hu : EntireNumerator D u) (Z : ℝ) (hZ : 0 < Z) :
    IsOpen (nbhd D u) ∧
      DifferentiableOn ℂ (fun ξ => wzIntegral D u ξ Scales.wLine Scales.zLine Z) (nbhd D u) := by
  have hq0 : 0 < D.q u := by linarith
  have hpad : (0 : ℝ) ≤ EulerDomain.pad := by unfold EulerDomain.pad; norm_num
  have hopen : IsOpen (nbhd D u) := by
    have hc : ContinuousOn (D.Llam u) {s : ℂ | Scales.goodLine - pad < s.re} := by
      refine (RowAnalyticContinuation.Llam_analyticOnNhd D u hu1).continuousOn.mono ?_
      intro s hs
      have hs' : Scales.goodLine - pad < s.re := hs
      show 0 < s.re
      unfold Scales.goodLine EulerDomain.pad at hs'
      linarith
    have hs : IsOpen {s : ℂ | Scales.goodLine - pad < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have := hc.isOpen_inter_preimage hs (isOpen_compl_singleton (x := (0 : ℂ)))
    exact this
  refine ⟨hopen, ?_⟩
  have hdiff : ∀ ξ ∈ nbhd D u, ∀ s t : ℝ, DifferentiableAt ℂ
      (fun x : ℂ => K D u x ((Scales.wLine : ℂ) + (s : ℂ) * Complex.I)
        ((Scales.zLine : ℂ) + (t : ℂ) * Complex.I) Z) ξ := by
    intro ξ hξ s t
    have hw : ((Scales.wLine : ℂ) + (s : ℂ) * Complex.I).re = Scales.wLine := by simp
    have hz : ((Scales.zLine : ℂ) + (t : ℂ) * Complex.I).re = Scales.zLine := by simp
    refine RowAnalyticContinuation.K_differentiableAt_xi D u hu1 hq0 Z hZ ξ _ _
      (RowAnalyticContinuation.mem_OmegaStar_of_re ξ _ _ hξ.1.le hw hz) ?_ hξ.2
    intro h
    have := congrArg Complex.re h
    have h6 : (6 * ((Scales.zLine : ℂ) + (t : ℂ) * Complex.I)).re = 6 * Scales.zLine := by simp
    rw [h6] at this
    unfold Scales.zLine at this
    norm_num at this
  have hcont : ∀ ξ ∈ nbhd D u, Continuous (fun p : ℝ × ℝ => K D u ξ
      ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I) ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z) :=
    fun ξ hξ => K_cont_swap D u hu1 hq0 Z hZ ξ hξ.1.le hξ.2
  have hmaj : ∀ ξ₀ ∈ nbhd D u, ∃ r : ℝ, 0 < r ∧ Metric.ball ξ₀ r ⊆ nbhd D u ∧ ∃ C k : ℝ,
      0 ≤ C ∧ 0 ≤ k ∧ ∀ ξ ∈ Metric.ball ξ₀ r, ∀ p : ℝ × ℝ,
        ‖K D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
            ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
          C * WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
            (2 + |p.1| + |p.2| + |ξ.im|) ^ k := by
    intro ξ₀ hξ₀
    obtain ⟨r, hr, hball, C, k, hC, hk, hb⟩ :=
      RowKernelHolomorphy.K_local_majorant D A_F hconv u hu1 hq2 hu Z hZ ξ₀ hξ₀.1 hξ₀.2
    exact ⟨r, hr, fun ξ hξ => hball ξ hξ, C, k, hC, hk, hb⟩
  exact RowKernelHolomorphy.differentiableOn_nested_integral D (nbhd D u) hopen
    (fun ξ w z => K D u ξ w z Z) Scales.wLine Scales.zLine z₀_pos hdiff hcont hmaj

theorem wzIntegral_integrable_right (A_F : ℝ) (hconv : ConvexityExponent D A_F) :
    ∀ U : ℝ, 2 ≤ U → ∀ u : D.Row, u.toFrequency.u ≠ 1 → EntireNumerator D u → U ≤ D.q u → D.q u < 2 * U →
      ∀ Z : ℝ, 0 < Z → Integrable (fun t : ℝ =>
        wzIntegral D u ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z) := by
  intro U hU u hu1 hent hqU hqU2 Z hZ
  obtain ⟨C, hC, h⟩ := wzIntegral_decay_right D A_F hconv 1 one_pos 2 two_pos
  obtain ⟨C4, hC4, h4⟩ := Llam_inv_right_line D 1 one_pos
  obtain ⟨-, hdiff⟩ := wzIntegral_differentiableOn D A_F hconv u hu1 (by linarith) hent Z hZ
  have hmem : ∀ t : ℝ, ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) ∈ nbhd D u := by
    intro t
    have hre : (((Scales.rightLine : ℝ) : ℂ) + (t : ℂ) * Complex.I).re = Scales.rightLine := by simp
    refine ⟨?_, (h4 u hu1 U hU hqU hqU2 _ hre).1⟩
    rw [hre]
    exact xg_pad_lt_x1
  have hcont : Continuous (fun t : ℝ =>
      wzIntegral D u ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z) :=
    hdiff.continuousOn.comp_continuous
      (f := fun t : ℝ => (Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) (by fun_prop) hmem
  have hI : Integrable (fun t : ℝ => (C * Z ^ (Scales.xExponent / 2 + Scales.rightLine - 1 + Scales.smoothingExponent * Scales.zLine +
      Scales.yExponent * (Scales.wLine - 1)) * U ^ ((11 / 25 : ℝ) + 1 - Scales.zLine)) *
      (1 + |t|) ^ (-(2 : ℝ))) :=
    (KernelWeightIntegration.one_add_abs_rpow_integrable 2 (by norm_num)).const_mul _
  exact Integrable.mono' hI hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => h U hU u hu1 hent hqU hqU2 t Z hZ)

end

end DedekindZetaZeroFree.Quantitative.RowKernelGrowth

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.ZControls
section








namespace DedekindZetaZeroFree.Quantitative.LowRowZControls

noncomputable section

open DedekindZetaZeroFree DedekindZetaZeroFree.Quantitative.LowRowKernelDefinitions Set Filter Complex
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def DecayOn (f : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C T0 : ℝ, ∀ x ∈ Icc a b, ∀ y : ℝ, T0 ≤ |y| →
    ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + |y|) ^ (-B)

theorem verticalIntegral_eq_of_decayOn {a b : ℝ} {f : ℂ → ℂ} (hab : a < b)
    (hf : DifferentiableOn ℂ f (comparisonClosedStrip a b)) (hdec : DecayOn f a b) :
    comparisonVerticalIntegral b f = comparisonVerticalIntegral a f := by
  obtain ⟨C, T0, hbound⟩ := hdec 2 (by norm_num)
  set m : ℝ := (a + b) / 2 with hm
  have ham : a < ((m : ℂ)).re := by simp [hm]; linarith
  have hmb : ((m : ℂ)).re < b := by simp [hm]; linarith
  have hnb : comparisonClosedStrip a b ∈ 𝓝 (m : ℂ) := by
    apply Filter.mem_of_superset
      (((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
        (show a < (m : ℂ).re ∧ (m : ℂ).re < b from ⟨ham, hmb⟩))
    intro z hz
    exact ⟨hz.1.le, hz.2.le⟩
  have hcont : ContinuousAt f (m : ℂ) := (hf.differentiableAt hnb).continuousAt
  have hres : Tendsto (fun z : ℂ => (z - (m : ℂ)) * f z) (𝓝[≠] (m : ℂ)) (𝓝 0) := by
    have h : Tendsto (fun z : ℂ => (z - (m : ℂ)) * f z) (𝓝 (m : ℂ)) (𝓝 ((m - m : ℂ) * f m)) :=
      ((continuous_id.sub continuous_const).continuousAt.mul hcont).tendsto
    simpa using h.mono_left nhdsWithin_le_nhds
  have := SimplePoleVerticalShift.verticalIntegral_sub_eq_residue_of_decay ham hmb
    (hf.mono diff_subset) hres C T0
    (fun x hx y hy => by simpa [Real.rpow_neg_natCast] using hbound x hx y hy)
  linear_combination this

theorem q_pos_aux (u : D.Row) : 0 < D.q u :=
  lt_of_lt_of_le one_pos (ActualRowCount.one_le_q D u)

theorem mem_OmegaStar_strip (ξ w z : ℂ) (hξ : ξ.re = 4) (hw : w.re = 4)
    (hz : z ∈ comparisonClosedStrip Scales.zLine 2) :
    (ξ, w, z) ∈ EulerDomain.OmegaStar := by
  obtain ⟨h3, _⟩ := hz
  unfold Scales.zLine at h3
  have hz0 : 2 / 5 ≤ z.re := h3
  show 0 < ξ.re ∧ 0 < w.re ∧ 0 < z.re ∧ 1 < 6 * z.re + w.re ∧ 1 < ξ.re + 6 * z.re ∧
    1 < ξ.re + w.re ∧ 2 < ξ.re + w.re + 6 * z.re ∧ 5 < 6 * ξ.re + 6 * z.re ∧ 1 / 2 < ξ.re ∧
    2 < 3 * ξ.re ∧ 5 / 2 < 3 * ξ.re + w.re
  rw [hξ, hw]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem kernel_z_holo (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) (ξ w : ℂ)
    (hξ : ξ.re = 4) (hw : w.re = 4) :
    DifferentiableOn ℂ (fun z => PoissonKernel.K D u ξ w z Z)
      (comparisonClosedStrip Scales.zLine 2) := by
  intro z hz
  have hmem := mem_OmegaStar_strip ξ w z hξ hw hz
  have hz6 : 6 * z ≠ 1 := by
    intro h
    have h1 := congrArg Complex.re h
    simp at h1
    have h3 : 2 / 5 ≤ z.re := by
      have := hz.1
      unfold Scales.zLine at this
      exact this
    linarith
  have hL : D.Llam u ξ ≠ 0 :=
    RightHeckeBounds.Llam_ne_zero_of_one_lt D u ξ (by rw [hξ]; norm_num)
  have hK := RowAnalyticContinuation.K_differentiableAt D u hu (q_pos_aux D u) Z hZ ξ w z
    hmem hz6 hL
  have hc : DifferentiableAt ℂ (fun z : ℂ => (ξ, w, z)) z := by fun_prop
  exact (hK.comp z hc).differentiableWithinAt

theorem kernel_z_norm_bound (u : D.Row) (Z : ℝ) (hZ : 0 < Z) (ξ w : ℂ)
    (hξ : ξ.re = 4) (hw : w.re = 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Icc (2 / 5 : ℝ) 2 →
      ‖PoissonKernel.K D u ξ w z Z‖ ≤ C * ‖D.M z‖ := by
  obtain ⟨Cz, hCz0, hCz⟩ := RightHeckeBounds.zetaSCont_norm_le_right D (12 / 5) (by norm_num)
  obtain ⟨CH, hCH0, hCH⟩ := RowKernelGrowth.Hu_box_bound D 1 one_pos
  have hq1 : 1 ≤ D.q u := ActualRowCount.one_le_q D u
  have hq0 : 0 < D.q u := lt_of_lt_of_le one_pos hq1
  obtain ⟨Cq, hCq0, hCq⟩ : ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ z : ℂ, z.re ∈ Icc (2 / 5 : ℝ) 2 →
      ‖EulerDomain.Hu D u ξ w z‖ ≤ Cq :=
    ⟨CH * D.q u ^ (1 : ℝ), mul_nonneg hCH0.le (Real.rpow_nonneg hq0.le _), fun z hz =>
      hCH u ξ w z (by rw [hξ]; unfold Scales.goodLine; norm_num)
        (by rw [hw]; unfold Scales.wLine; norm_num) hz.1⟩
  refine ⟨Real.exp (6 * |Real.log Z|) * Real.exp 25 * ‖D.W1Hat w‖ *
    (Cz * ‖D.Lpsi u w‖ / ‖D.Llam u ξ‖ * Cq), by positivity, ?_⟩
  intro z hz
  have h1 : ‖(Z : ℂ) ^ (((Scales.xExponent / 2 : ℝ) : ℂ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z +
      (Scales.yExponent : ℂ) * (w - 1))‖ ≤ Real.exp (6 * |Real.log Z|) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hZ, Real.rpow_def_of_pos hZ]
    apply Real.exp_le_exp.mpr
    have hre : (((Scales.xExponent / 2 : ℝ) : ℂ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z +
        (Scales.yExponent : ℂ) * (w - 1)).re =
        Scales.xExponent / 2 + 4 - 1 + Scales.smoothingExponent * z.re + Scales.yExponent * (4 - 1) := by
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, hξ, hw]
      ring
    rw [hre]
    have hr0 : 0 ≤ Scales.xExponent / 2 + 4 - 1 + Scales.smoothingExponent * z.re + Scales.yExponent * (4 - 1) := by
      unfold Scales.xExponent Scales.smoothingExponent Scales.yExponent
      nlinarith [hz.1, hz.2]
    have hr5 : Scales.xExponent / 2 + 4 - 1 + Scales.smoothingExponent * z.re + Scales.yExponent * (4 - 1) ≤ 6 := by
      unfold Scales.xExponent Scales.smoothingExponent Scales.yExponent
      nlinarith [hz.1, hz.2]
    have hl := abs_nonneg (Real.log Z)
    have := le_abs_self (Real.log Z)
    nlinarith [mul_nonneg hr0 (sub_nonneg.2 this), mul_le_mul_of_nonneg_right hr5 hl]
  have h2 : ‖Complex.exp ((ξ + z - 1) ^ 2)‖ ≤ Real.exp 25 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have e : ((ξ + z - 1) ^ 2).re = (ξ.re + z.re - 1) * (ξ.re + z.re - 1) -
        (ξ.im + z.im) * (ξ.im + z.im) := by
      simp only [pow_two, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.add_im,
        Complex.sub_im, Complex.one_re, Complex.one_im] <;> ring
    rw [e, hξ]
    nlinarith [mul_self_nonneg (ξ.im + z.im), mul_nonneg (sub_nonneg.2 hz.2)
      (by linarith [hz.1] : (0 : ℝ) ≤ 8 + z.re)]
  have h4 : ‖(D.q u : ℂ) ^ (-z)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]
    apply Real.rpow_le_one_of_one_le_of_nonpos hq1
    rw [Complex.neg_re]
    linarith [hz.1]
  have h5 : ‖D.zetaSCont (6 * z)‖ ≤ Cz := by
    apply hCz
    have : (6 * z).re = 6 * z.re := by simp
    rw [this]
    linarith [hz.1]
  have h7 := hCq z hz
  unfold PoissonKernel.K PoissonKernel.kernelWith PoissonKernel.rowFactor
  simp only [norm_mul, norm_div]
  calc _ ≤ Real.exp (6 * |Real.log Z|) * Real.exp 25 * ‖D.M z‖ * ‖D.W1Hat w‖ * 1 *
        (Cz * ‖D.Lpsi u w‖ / ‖D.Llam u ξ‖ * Cq) := by gcongr
    _ = _ := by ring

theorem kernel_z_decay (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) (ξ w : ℂ)
    (hξ : ξ.re = 4) (hw : w.re = 4) :
    DecayOn (fun z => PoissonKernel.K D u ξ w z Z) Scales.zLine 2 := by
  intro B hB
  obtain ⟨C0, hC0, hK⟩ := kernel_z_norm_bound D u Z hZ ξ w hξ hw
  obtain ⟨n, hn⟩ : ∃ n : ℕ, B ≤ n := ⟨⌈B⌉₊, Nat.le_ceil B⟩
  obtain ⟨CM, hCM⟩ := D.M_vertical_decay Scales.zLine 2 (by unfold Scales.zLine; norm_num)
    (by unfold Scales.zLine; norm_num) n
  refine ⟨C0 * |CM|, 0, ?_⟩
  intro x hx y _
  have hre : (((x : ℂ) + (y : ℂ) * I)).re = x := by simp
  have him : (((x : ℂ) + (y : ℂ) * I)).im = y := by simp
  have hx' : x ∈ Icc (2 / 5 : ℝ) 2 := by
    have := hx.1
    unfold Scales.zLine at this
    exact ⟨this, hx.2⟩
  have hKz := hK _ (by rw [hre]; exact hx')
  have hM := hCM ((x : ℂ) + (y : ℂ) * I) (by rw [hre]; exact hx.1) (by rw [hre]; exact hx.2)
  rw [him] at hM
  set t : ℝ := 1 + |y| with ht
  have ht1 : 1 ≤ t := by rw [ht]; linarith [abs_nonneg y]
  have ht0 : 0 < t := by linarith
  have htn : 0 < t ^ n := pow_pos ht0 n
  have h1 : ‖D.M ((x : ℂ) + (y : ℂ) * I)‖ ≤ |CM| * (t ^ n)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ htn]
    nlinarith [le_abs_self CM]
  have h2 : (t ^ n)⁻¹ ≤ t ^ (-B) := by
    rw [Real.rpow_neg ht0.le]
    apply inv_anti₀ (Real.rpow_pos_of_pos ht0 B)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1 hn
  calc _ ≤ C0 * ‖D.M ((x : ℂ) + (y : ℂ) * I)‖ := hKz
    _ ≤ C0 * (|CM| * (t ^ n)⁻¹) := by gcongr
    _ ≤ C0 * (|CM| * t ^ (-B)) := by gcongr
    _ = _ := by ring

theorem Iz_shift (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) (ξ w : ℂ)
    (hξ : ξ.re = 4) (hw : w.re = 4) :
    Iz D u ξ w 2 Z = Iz D u ξ w Scales.zLine Z := by
  unfold Iz
  exact verticalIntegral_eq_of_decayOn (by norm_num [Scales.zLine])
    (kernel_z_holo D u hu Z hZ ξ w hξ hw) (kernel_z_decay D u hu Z hZ ξ w hξ hw)

end

end DedekindZetaZeroFree.Quantitative.LowRowZControls

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.RectangleDeformation
section






namespace DedekindZetaZeroFree.Quantitative.RowRectangleDeformation

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory DedekindZetaZeroFree.Quantitative.PoissonKernel
  DedekindZetaZeroFree.Quantitative.DetectorDef DedekindZetaZeroFree.Quantitative.DetectorHeight DedekindZetaZeroFree.Quantitative.RowKernelGrowth
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem rect_cauchy (f : ℂ → ℂ) (a b T : ℝ)
    (hf : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc (-T) T)) :
    (∫ σ in a..b, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
      (∫ σ in a..b, f ((σ : ℂ) + (T : ℂ) * Complex.I)) +
      Complex.I * (∫ t in (-T)..T, f ((b : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I * (∫ t in (-T)..T, f ((a : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ((b : ℂ) + (T : ℂ) * Complex.I) (by simpa using hf)
  simpa using h

theorem row_pointwise_integrable (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) :
    ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ u : D.Row, u.toFrequency.u ≠ 1 →
      U ≤ D.q u → D.q u < 2 * U → u ∉ exceptionalSet D ρ U → ∀ Z : ℝ, 0 < Z →
        ∀ ξ : ℂ, Scales.goodLine ≤ ξ.re → ξ.re ≤ Scales.rightLine →
          (|ξ.im| ≤ U ^ ρ ∨ ξ.re = Scales.rightLine) →
            (∀ w : ℂ, w.re = Scales.wLine →
              Integrable (fun τ : ℝ =>
                K D u ξ w ((Scales.zLine : ℂ) + (τ : ℂ) * Complex.I) Z)) ∧
            Integrable (fun τ : ℝ =>
              comparisonVerticalIntegral Scales.zLine
                (fun z => K D u ξ ((Scales.wLine : ℂ) + (τ : ℂ) * Complex.I) z Z)) := by
  obtain ⟨C1, hC1, U1, hU1, h1⟩ := kernel_majorant_rect D A_F ρ hA hconv hρ 1 one_pos
  obtain ⟨C2, hC2, h2⟩ := kernel_majorant_right D A_F hconv 1 one_pos
  refine ⟨max U1 2, le_max_right _ _, ?_⟩
  intro U hU u hu hq1 hq2 hex Z hZ ξ hxg hx1 hcase
  have hUa : U1 ≤ U := le_trans (le_max_left _ _) hU
  have hUb : 2 ≤ U := le_trans (le_max_right _ _) hU
  have hU0 : 0 < U := by linarith
  have hq0 : 0 < D.q u := by linarith
  have hent := RowAnalyticContinuation.exists_entire_numerator D u hu
  have hpad : (0 : ℝ) < EulerDomain.pad := by unfold EulerDomain.pad; norm_num
  have hρU : 0 ≤ U ^ ρ := Real.rpow_nonneg hU0.le ρ

  have hmain : ∃ Cf : ℝ, 0 ≤ Cf ∧ D.Llam u ξ ≠ 0 ∧ ∀ p : ℝ × ℝ,
      ‖K D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
          ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
        Cf * (WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
          (2 + |p.2|) ^ A_F) := by
    rcases hcase with him | hre
    · refine ⟨C1 * Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine +
          Scales.yExponent * (Scales.wLine - 1)) * U ^ ((11 / 25 : ℝ) + 1 - Scales.zLine), by positivity,
        RowAnalyticContinuation.Llam_ne_zero_central D ρ U hU0.le u hu hq1 hq2 hex ξ hxg him, ?_⟩
      intro p
      exact h1 U hUa u hu hent hq1 hq2 hex ξ Z p hZ hxg
        (him.trans (by linarith))
    · refine ⟨C2 * Z ^ (Scales.xExponent / 2 + Scales.rightLine - 1 + Scales.smoothingExponent * Scales.zLine +
          Scales.yExponent * (Scales.wLine - 1)) * U ^ ((11 / 25 : ℝ) + 1 - Scales.zLine), by positivity,
        RightHeckeBounds.Llam_ne_zero_of_one_lt D u ξ (by rw [hre, Scales.rightLine_eq]; norm_num), ?_⟩
      intro p
      exact h2 U hUb u hu hent hq1 hq2 ξ Z p hZ hre
  obtain ⟨Cf, hCf, hLl, hbd0⟩ := hmain
  have hbd : ∀ p : ℝ × ℝ, ‖K D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
          ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
      Cf * WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
        (2 + |p.1| + |p.2| + |ξ.im|) ^ A_F := by
    intro p
    refine (hbd0 p).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCf (norm_nonneg _))
    exact Real.rpow_le_rpow (by positivity)
      (by linarith [abs_nonneg p.1, abs_nonneg ξ.im]) hA
  have hcont : Continuous (fun p : ℝ × ℝ => K D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
      ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z) := by
    have := RowAnalyticContinuation.K_continuous_heights D u hu hq0 Z hZ ξ
      (by linarith) hLl
    have hsw : Continuous (Prod.swap : ℝ × ℝ → ℝ × ℝ) := continuous_swap
    exact Continuous.comp (g := fun q : ℝ × ℝ => K D u ξ ((Scales.wLine : ℂ) + (q.1 : ℂ) * Complex.I)
      ((Scales.zLine : ℂ) + (q.2 : ℂ) * Complex.I) Z) (f := Prod.swap) this hsw
  have hz0 : (0 : ℝ) < Scales.zLine := by unfold Scales.zLine; norm_num
  have hxle : Scales.goodLine ≤ Scales.rightLine := by
    unfold Scales.goodLine Scales.rightLine Scales.contourOffset; norm_num
  have hx1' : ξ.re ≤ Scales.rightLine := hx1
  refine ⟨fun w hw => ?_, ?_⟩
  · have hsec := KernelWeightIntegration.section_integrable D Scales.zLine Scales.zLine Scales.wLine
      Scales.wLine Scales.goodLine Scales.rightLine hz0 le_rfl le_rfl hxle A_F hA ξ hxg hx1' Scales.zLine
      Scales.wLine le_rfl le_rfl le_rfl le_rfl Cf _ hcont hbd w.im
    have hw' : w = (Scales.wLine : ℂ) + (w.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hw]
    rw [hw']
    exact hsec
  · obtain ⟨Cw, -, hCw⟩ := KernelWeightIntegration.nested_integral_bound D Scales.zLine Scales.zLine
      Scales.wLine Scales.wLine Scales.goodLine Scales.rightLine hz0 le_rfl le_rfl hxle 2 A_F (by norm_num) hA
    exact (hCw ξ hxg hx1' Scales.zLine Scales.wLine le_rfl le_rfl le_rfl le_rfl Cf hCf
      (fun w z => K D u ξ w z Z) hcont.aestronglyMeasurable hbd).2.2.1

theorem row_right_integrable (A_F : ℝ) (hconv : ConvexityExponent D A_F) :
    ∀ U : ℝ, 2 ≤ U → ∀ u : D.Row, u.toFrequency.u ≠ 1 → U ≤ D.q u → D.q u < 2 * U →
      ∀ Z : ℝ, 0 < Z → Integrable (fun t : ℝ =>
        wzIntegral D u ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z) := by
  intro U hU u hu hq1 hq2 Z hZ
  exact wzIntegral_integrable_right D A_F hconv U hU u hu
    (RowAnalyticContinuation.exists_entire_numerator D u hu) hq1 hq2 Z hZ

theorem rect_decomp (f : ℂ → ℂ) (a b T : ℝ) (hab : a ≤ b) (hT : 0 ≤ T)
    (hf : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc (-T) T))
    (hint : Integrable (fun t : ℝ => f ((b : ℂ) + (t : ℂ) * Complex.I))) :
    (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, f ((b : ℂ) + (t : ℂ) * Complex.I)) =
      (2 * (Real.pi : ℂ))⁻¹ * (∫ t in Set.Icc (-T) T, f ((a : ℂ) + (t : ℂ) * Complex.I)) +
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∫ σ in a..b, f ((σ : ℂ) + ((1 * T : ℝ) : ℂ) * Complex.I)) +
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∫ σ in b..a, f ((σ : ℂ) + (((-1) * T : ℝ) : ℂ) * Complex.I)) +
      (2 * (Real.pi : ℂ))⁻¹ *
        (∫ t in {t : ℝ | T < |t|}, f ((b : ℂ) + (t : ℂ) * Complex.I)) := by
  have hC := rect_cauchy f a b T hf
  have hsplit : ∫ t : ℝ, f ((b : ℂ) + (t : ℂ) * Complex.I) =
      (∫ t in Set.Icc (-T) T, f ((b : ℂ) + (t : ℂ) * Complex.I)) +
        ∫ t in {t : ℝ | T < |t|}, f ((b : ℂ) + (t : ℂ) * Complex.I) := by
    have hc : {t : ℝ | T < |t|} = (Set.Icc (-T) T)ᶜ := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
      constructor
      · intro h
        rcases lt_abs.mp h with h | h
        · right; exact h
        · left; linarith
      · rintro (h | h)
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs t)
        · exact lt_of_lt_of_le h (le_abs_self t)
    rw [hc]
    exact (integral_add_compl measurableSet_Icc hint).symm
  have hIcc : ∀ g : ℝ → ℂ, ∫ t in Set.Icc (-T) T, g t = ∫ t in (-T)..T, g t := by
    intro g
    rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [hsplit, hIcc, hIcc, intervalIntegral.integral_symm a b]
  simp only [one_mul, neg_mul, Complex.ofReal_neg] at hC ⊢
  have hRL : Complex.I * (∫ t in (-T)..T, f ((b : ℂ) + (t : ℂ) * Complex.I)) =
      Complex.I * (∫ t in (-T)..T, f ((a : ℂ) + (t : ℂ) * Complex.I)) +
        ((∫ σ in a..b, f ((σ : ℂ) + (T : ℂ) * Complex.I)) -
          ∫ σ in a..b, f ((σ : ℂ) + -((T : ℂ) * Complex.I))) := by
    linear_combination hC
  have hR : (∫ t in (-T)..T, f ((b : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t in (-T)..T, f ((a : ℂ) + (t : ℂ) * Complex.I)) +
        Complex.I⁻¹ * ((∫ σ in a..b, f ((σ : ℂ) + (T : ℂ) * Complex.I)) -
          ∫ σ in a..b, f ((σ : ℂ) + -((T : ℂ) * Complex.I))) := by
    rw [← inv_mul_cancel_left₀ hI (∫ t in (-T)..T, f ((b : ℂ) + (t : ℂ) * Complex.I)), hRL,
      mul_add, inv_mul_cancel_left₀ hI]
  rw [hR]
  ring

theorem row_rectangle_deformation_decomp (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) :
    ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ u : D.Row, u.toFrequency.u ≠ 1 →
      U ≤ D.q u → D.q u < 2 * U → u ∉ exceptionalSet D ρ U → ∀ Z : ℝ, 0 < Z →
        comparisonVerticalIntegral Scales.rightLine
            (fun ξ => wzIntegral D u ξ Scales.wLine Scales.zLine Z) =
          (2 * (Real.pi : ℂ))⁻¹ *
              (∫ t in Set.Icc (-(U ^ ρ)) (U ^ ρ),
                wzIntegral D u ((Scales.goodLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z) +
            (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
              (∫ σ in Scales.goodLine..Scales.rightLine,
                wzIntegral D u ((σ : ℂ) + ((1 * U ^ ρ : ℝ) : ℂ) * Complex.I)
                  Scales.wLine Scales.zLine Z) +
            (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
              (∫ σ in Scales.rightLine..Scales.goodLine,
                wzIntegral D u ((σ : ℂ) + (((-1) * U ^ ρ : ℝ) : ℂ) * Complex.I)
                  Scales.wLine Scales.zLine Z) +
            (2 * (Real.pi : ℂ))⁻¹ *
              (∫ t in {t : ℝ | U ^ ρ < |t|},
                wzIntegral D u ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z) := by
  refine ⟨2, le_rfl, ?_⟩
  intro U hU u hu hq1 hq2 hex Z hZ
  have hU0 : 0 ≤ U := by linarith
  have hT : 0 ≤ U ^ ρ := Real.rpow_nonneg hU0 ρ
  have hent := RowAnalyticContinuation.exists_entire_numerator D u hu
  obtain ⟨-, hdiff⟩ := RowKernelGrowth.wzIntegral_differentiableOn D A_F hconv u hu
    (by linarith) hent Z hZ
  have hxg : Scales.goodLine ≤ Scales.rightLine := by
    unfold Scales.goodLine Scales.rightLine Scales.contourOffset; norm_num
  have hpad : (0 : ℝ) < EulerDomain.pad := by unfold EulerDomain.pad; norm_num
  have hrect : DifferentiableOn ℂ (fun ξ => wzIntegral D u ξ Scales.wLine Scales.zLine Z)
      (Set.uIcc Scales.goodLine Scales.rightLine ×ℂ Set.uIcc (-(U ^ ρ)) (U ^ ρ)) := by
    refine hdiff.mono ?_
    intro ξ hξ
    rw [Set.uIcc_of_le hxg, Set.uIcc_of_le (by linarith)] at hξ
    obtain ⟨h1, h2⟩ := hξ
    have a1 : Scales.goodLine ≤ ξ.re := h1.1
    have a2 : -(U ^ ρ) ≤ ξ.im := h2.1
    have a3 : ξ.im ≤ U ^ ρ := h2.2
    refine ⟨by linarith, ?_⟩
    exact RowAnalyticContinuation.Llam_ne_zero_central D ρ U hU0 u hu hq1 hq2 hex ξ a1
      (abs_le.mpr ⟨a2, a3⟩)
  exact rect_decomp (fun ξ => wzIntegral D u ξ Scales.wLine Scales.zLine Z) Scales.goodLine Scales.rightLine
    (U ^ ρ) hxg hT hrect (row_right_integrable D A_F hconv U hU u hu hq1 hq2 Z hZ)

theorem row_rectangle_deformation (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) :
    ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ u : D.Row, u.toFrequency.u ≠ 1 →
      U ≤ D.q u → D.q u < 2 * U → u ∉ exceptionalSet D ρ U → ∀ Z : ℝ, 0 < Z →
        comparisonVerticalIntegral Scales.rightLine
            (fun ξ => wzIntegral D u ξ Scales.wLine Scales.zLine Z) =
          (2 * (Real.pi : ℂ))⁻¹ *
              (∫ t in Set.Icc (-(U ^ ρ)) (U ^ ρ),
                wzIntegral D u ((Scales.goodLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z) +
            (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
              (∫ σ in Scales.goodLine..Scales.rightLine,
                wzIntegral D u ((σ : ℂ) + ((1 * U ^ ρ : ℝ) : ℂ) * Complex.I)
                  Scales.wLine Scales.zLine Z) +
            (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
              (∫ σ in Scales.rightLine..Scales.goodLine,
                wzIntegral D u ((σ : ℂ) + (((-1) * U ^ ρ : ℝ) : ℂ) * Complex.I)
                  Scales.wLine Scales.zLine Z) +
            (2 * (Real.pi : ℂ))⁻¹ *
              (∫ t in {t : ℝ | U ^ ρ < |t|},
                wzIntegral D u ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z) := by
  exact row_rectangle_deformation_decomp D A_F ρ hA hconv hρ

end

end DedekindZetaZeroFree.Quantitative.RowRectangleDeformation

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.GoodRowDeformation
section






namespace DedekindZetaZeroFree.Quantitative.RowGoodDeform

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory DedekindZetaZeroFree.Quantitative.PoissonKernel
  DedekindZetaZeroFree.Quantitative.DetectorDef DedekindZetaZeroFree.Quantitative.DetectorHeight
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def Jtail (C : Set D.Row) (x y v T Z : ℝ) : ℂ :=
  ∑ᶠ u ∈ C, (2 * (Real.pi : ℂ))⁻¹ *
    ∫ t in {t : ℝ | T < |t|}, wzIntegral D u ((x : ℂ) + (t : ℂ) * Complex.I) y v Z

theorem row_good_deform (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) :
    ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ C : Set D.Row, C.Finite →
      (∀ u ∈ C, u.toFrequency.u ≠ 1 ∧ U ≤ D.q u ∧ D.q u < 2 * U ∧ u ∉ exceptionalSet D ρ U) →
      ∀ Z : ℝ, 0 < Z →

        (∀ u ∈ C, ∀ ξ : ℂ, Scales.goodLine ≤ ξ.re → ξ.re ≤ Scales.rightLine →
          (|ξ.im| ≤ U ^ ρ ∨ ξ.re = Scales.rightLine) →
            (∀ w : ℂ, w.re = Scales.wLine →
              MeasureTheory.Integrable
                (fun τ : ℝ => K D u ξ w ((Scales.zLine : ℂ) + (τ : ℂ) * Complex.I) Z)) ∧
            MeasureTheory.Integrable (fun τ : ℝ =>
              comparisonVerticalIntegral Scales.zLine
                (fun z => K D u ξ ((Scales.wLine : ℂ) + (τ : ℂ) * Complex.I) z Z))) ∧

        (∀ u ∈ C, MeasureTheory.Integrable (fun t : ℝ =>
          wzIntegral D u ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z)) ∧

        J D C Scales.rightLine Scales.wLine Scales.zLine Z =
          Jcentral D C Scales.goodLine Scales.wLine Scales.zLine (U ^ ρ) Z +
          Jhoriz D C 1 Scales.goodLine Scales.rightLine Scales.wLine Scales.zLine (U ^ ρ) Z +
          Jhoriz D C (-1) Scales.rightLine Scales.goodLine Scales.wLine Scales.zLine (U ^ ρ) Z +
          Jtail D C Scales.rightLine Scales.wLine Scales.zLine (U ^ ρ) Z := by
  obtain ⟨U₁, hU₁, hrect⟩ := DedekindZetaZeroFree.Quantitative.RowRectangleDeformation.row_rectangle_deformation_decomp D A_F ρ hA hconv hρ
  obtain ⟨U₂, hU₂, hpw⟩ :=
    DedekindZetaZeroFree.Quantitative.RowRectangleDeformation.row_pointwise_integrable D A_F ρ hA hconv hρ
  refine ⟨max (max 2 U₁) U₂, le_trans (le_max_left 2 U₁) (le_max_left _ _), ?_⟩
  intro U hU C hC hCmem Z hZ
  have hU1 : U₁ ≤ U := le_trans (le_max_right 2 U₁) (le_trans (le_max_left _ _) hU)
  have hU2 : U₂ ≤ U := le_trans (le_max_right _ _) hU
  have hU2' : 2 ≤ U := le_trans (le_trans (le_max_left 2 U₁) (le_max_left _ _)) hU
  refine ⟨?_, ?_, ?_⟩
  · intro u hu ξ hξ1 hξ2 hξ3
    obtain ⟨h1, h2, h3, h4⟩ := hCmem u hu
    exact hpw U hU2 u h1 h2 h3 h4 Z hZ ξ hξ1 hξ2 hξ3
  · intro u hu
    obtain ⟨h1, h2, h3, h4⟩ := hCmem u hu
    exact DedekindZetaZeroFree.Quantitative.RowRectangleDeformation.row_right_integrable D A_F hconv U hU2' u
      h1 h2 h3 Z hZ
  · have key : ∀ u ∈ C,
        comparisonVerticalIntegral Scales.rightLine (fun ξ => wzIntegral D u ξ Scales.wLine Scales.zLine Z) =
          (2 * (Real.pi : ℂ))⁻¹ *
              (∫ t in Set.Icc (-(U ^ ρ)) (U ^ ρ),
                wzIntegral D u ((Scales.goodLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z) +
            (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
              (∫ σ in Scales.goodLine..Scales.rightLine,
                wzIntegral D u ((σ : ℂ) + ((1 * U ^ ρ : ℝ) : ℂ) * Complex.I)
                  Scales.wLine Scales.zLine Z) +
            (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
              (∫ σ in Scales.rightLine..Scales.goodLine,
                wzIntegral D u ((σ : ℂ) + (((-1) * U ^ ρ : ℝ) : ℂ) * Complex.I)
                  Scales.wLine Scales.zLine Z) +
            (2 * (Real.pi : ℂ))⁻¹ *
              (∫ t in {t : ℝ | U ^ ρ < |t|},
                wzIntegral D u ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z) := by
      intro u hu
      obtain ⟨h1, h2, h3, h4⟩ := hCmem u hu
      exact hrect U hU1 u h1 h2 h3 h4 Z hZ
    unfold J Jcentral Jhoriz Jtail
    rw [finsum_mem_congr rfl key]
    all_goals simp only [finsum_mem_add_distrib hC]

end

end DedekindZetaZeroFree.Quantitative.RowGoodDeform

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.StripBounds
section








namespace DedekindZetaZeroFree.Quantitative.FixedRowStripBound

noncomputable section

open DedekindZetaZeroFree NumberField

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem Lpsi_strip_bound (u : D.Row) (hu : u.u ≠ 1) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧ ∀ w : ℂ, Scales.wLine - EulerDomain.pad / 2 ≤ w.re →
      w.re ≤ 4 + EulerDomain.pad / 2 → ‖D.Lpsi u w‖ ≤ C * (2 + |w.im|) ^ A := by
  classical
  have hpad : EulerDomain.pad = 1 / 1000000 := rfl
  have hy0 : Scales.wLine = 3 / 25 := rfl
  have hF : NumberField.IsTotallyComplex F :=
    primitive12_totallyComplex F D.recipe.A.zeta12 D.recipe.A.primitive_zeta12
  obtain ⟨A, hA0, hconv⟩ := convex_normalized F hF
  obtain ⟨C1, hC1, hnorm⟩ := hconv (1 / 100) (by norm_num) (by norm_num)
  obtain ⟨hnpP, -⟩ := RowNonprincipal.inducers_nonprincipal D u hu
  obtain ⟨g, hg, hgs⟩ := RowAnalyticContinuation.exists_entire_numerator D u hu
  obtain ⟨Cr, hCr, hright⟩ := RightHeckeBounds.Lpsi_norm_le_right D (101 / 100) (by norm_num)
  set σs : ℝ := Scales.wLine - EulerDomain.pad / 2 with hσs
  have hσpos : 0 < σs := by rw [hσs, hpad, hy0]; norm_num
  set P : ℝ := ∏ p ∈ EulerDeletion.rowPrimesWithS D u, (1 + (Ideal.absNorm p : ℝ) ^ (-σs))
    with hP
  set Q : ℝ := 1 + (Ideal.absNorm (D.inducers u).plus.conductor : ℝ) with hQ
  have hQ1 : 1 ≤ Q := by
    have := Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (D.inducers u).plus.conductor)
    rw [hQ]; linarith
  have hP0 : 0 ≤ P := by
    rw [hP]
    exact Finset.prod_nonneg (fun p _ => by
      have := Real.rpow_nonneg (Nat.cast_nonneg (Ideal.absNorm p) : (0:ℝ) ≤ _) (-σs)
      linarith)
  refine ⟨A, P * C1 * Q + Cr + 1, hA0, by positivity, ?_⟩
  intro w hw1 hw2
  have hY : (1 : ℝ) ≤ (2 + |w.im|) ^ A :=
    Real.one_le_rpow (by linarith [abs_nonneg w.im]) hA0
  have hY0 : (0 : ℝ) ≤ (2 + |w.im|) ^ A := by linarith
  have hPC : 0 ≤ P * C1 * Q := by positivity
  by_cases hcase : w.re ≤ 1 + 1 / 100
  · have hwpos : 0 < w.re := lt_of_lt_of_le hσpos hw1
    have hg_eq := ConvexBridge.entire_eq_mask_mul D u hnpP hg hgs w hwpos
    have hgL := RowAnalyticContinuation.entire_eq_Lpsi D u hu hg hgs w hwpos
    have hN_eq := nonprincipalHeckeEntireContinuation_eq F hF (D.inducers u).plus.conductor
      (D.inducers u).plus.conductor_ne_zero (D.inducers u).plus.character
      (RowHeckeBridge.hecke D.recipe.A (D.inducers u).plus hnpP) w hwpos
    have hmask := (RowHeckeBridge.mask_norm_le D u (D.inducers u).plus σs hσpos w hw1).1
    have hNb := hnorm (D.inducers u).plus.conductor (D.inducers u).plus.conductor_ne_zero
      (D.inducers u).plus.character (D.inducers u).plus.primitive hnpP
      (RowHeckeBridge.hecke D.recipe.A (D.inducers u).plus hnpP) w (by linarith) hcase
    have hQe : Q ^ ((1 + 1 / 100 - w.re) / 2) ≤ Q := by
      have h1 : Q ^ ((1 + 1 / 100 - w.re) / 2) ≤ Q ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hQ1 (by
          rw [hσs, hpad, hy0] at hw1; linarith)
      rwa [Real.rpow_one] at h1
    have hnorm_eq : ‖D.Lpsi u w‖ = ‖Detector.finiteEulerDeletionMask F
        (RowHeckeBridge.deletionSet D u)
        (fun v => (D.inducers u).plus.character v.asIdeal) w‖ *
        ‖nonprincipalHeckeEntireContinuation F (D.inducers u).plus.conductor
          (D.inducers u).plus.character (RowHeckeBridge.hecke D.recipe.A (D.inducers u).plus hnpP)
          w‖ := by
      rw [← hgL, hg_eq, ← hN_eq, norm_mul]
    rw [hnorm_eq]
    have hNb' : ‖nonprincipalHeckeEntireContinuation F (D.inducers u).plus.conductor
          (D.inducers u).plus.character (RowHeckeBridge.hecke D.recipe.A (D.inducers u).plus hnpP)
          w‖ ≤ C1 * Q * (2 + |w.im|) ^ A :=
      hNb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQe hC1.le) hY0)
    calc _ ≤ P * (C1 * Q * (2 + |w.im|) ^ A) :=
          mul_le_mul hmask hNb' (norm_nonneg _) hP0
      _ = (P * C1 * Q) * (2 + |w.im|) ^ A := by ring
      _ ≤ (P * C1 * Q + Cr + 1) * (2 + |w.im|) ^ A :=
          mul_le_mul_of_nonneg_right (by linarith) hY0
  · push_neg at hcase
    have h := hright u w (by linarith)
    calc ‖D.Lpsi u w‖ ≤ Cr := by simpa using h
      _ = Cr * 1 := (mul_one _).symm
      _ ≤ Cr * (2 + |w.im|) ^ A := mul_le_mul_of_nonneg_left hY hCr.le
      _ ≤ (P * C1 * Q + Cr + 1) * (2 + |w.im|) ^ A :=
          mul_le_mul_of_nonneg_right (by linarith) hY0

end

end DedekindZetaZeroFree.Quantitative.FixedRowStripBound

end
