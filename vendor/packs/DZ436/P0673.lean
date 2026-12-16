-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0670
public import DZ436.P0672

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.Poisson.BadPrimeBounds
section







namespace DedekindZetaZeroFree.Quantitative.EulerBadPrime

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.EulerDomain

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

private def slack (p : Coordinates) : ℝ :=
  min p.1.re (min p.2.1.re (min p.2.2.re (min (6 * p.2.2.re + p.2.1.re - 1)
    (min (p.1.re + 6 * p.2.2.re - 1) (min (p.1.re + p.2.1.re - 1)
    (min (p.1.re + p.2.1.re + 6 * p.2.2.re - 2) (min (6 * p.1.re + 6 * p.2.2.re - 5)
    (min (p.1.re - 1 / 2) (min (3 * p.1.re - 2) (3 * p.1.re + p.2.1.re - 5 / 2))))))))))

private lemma le_slack_iff (δ : ℝ) (p : Coordinates) :
    δ ≤ slack p ↔ (δ ≤ p.1.re ∧ δ ≤ p.2.1.re ∧ δ ≤ p.2.2.re ∧
      δ ≤ 6 * p.2.2.re + p.2.1.re - 1 ∧ δ ≤ p.1.re + 6 * p.2.2.re - 1 ∧
      δ ≤ p.1.re + p.2.1.re - 1 ∧ δ ≤ p.1.re + p.2.1.re + 6 * p.2.2.re - 2 ∧
      δ ≤ 6 * p.1.re + 6 * p.2.2.re - 5 ∧ δ ≤ p.1.re - 1 / 2 ∧ δ ≤ 3 * p.1.re - 2 ∧
      δ ≤ 3 * p.1.re + p.2.1.re - 5 / 2) := by
  simp only [slack, le_min_iff]

private lemma slack_continuous : Continuous slack := by
  unfold slack
  first | fun_prop | continuity

theorem exists_margin_of_compact (K : Set Coordinates) (hK : IsCompact K)
    (hKO : K ⊆ OmegaStar) : ∃ δ : ℝ, 0 < δ ∧ K ⊆ OmegaStarMargin δ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, Set.empty_subset _⟩
  obtain ⟨x, hxK, hx⟩ := hK.exists_isMinOn hne slack_continuous.continuousOn
  have hpos : 0 < slack x := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hKO hxK
    simp only [slack, lt_min_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨slack x, hpos, ?_⟩
  intro p hp
  have hle : slack x ≤ slack p := isMinOn_iff.mp hx p hp
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := (le_slack_iff _ _).mp hle
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma Q_pos' {A : SArithmeticData F} (p : LocalFiniteSums.ExteriorPrime A) :
    0 < LocalFiniteSums.Q p := A.exteriorNorm_pos (LocalFiniteSums.primeIdeal p)

private abbrev tm (u : D.Row) (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) (p : Coordinates)
    (i : Fin 2 × ℕ × ℕ × ℕ) : ℂ :=
  LocalFiniteSums.seriesTerm D.context pr (u.toFrequency.j pr) (u.toFrequency.theta pr)
    i.1 i.2.1 i.2.2.1 i.2.2.2 p.1 p.2.1 p.2.2

theorem localFactor_eq (u : D.Row) (pr : LocalFiniteSums.ExteriorPrime D.recipe.A)
    (hj : (u.toFrequency.j pr).val ≠ 0) (ξ w z : ℂ) :
    CorrectionFactors.localFactor D.context u pr ξ w z =
      (1 - CorrectionFactors.V pr z) *
        LocalFiniteSums.f D.context pr (u.toFrequency.j pr) (u.toFrequency.theta pr) ξ w z := by
  rw [CorrectionFactors.localFactor, if_neg hj, CorrectionFactors.badFactor] <;> rfl

private lemma norm_le_of_norm_one_sub_mul (V t : ℂ) (ρ w : ℝ) (hV : ‖V‖ ≤ ρ) (hρ : ρ < 1)
    (h : ‖(1 - V) * t‖ ≤ 2 * w) : ‖t‖ ≤ 2 / (1 - ρ) * w := by
  have hpos : 0 < 1 - ρ := by linarith
  have h1 : 1 - ρ ≤ ‖1 - V‖ := by
    have := norm_sub_norm_le (1 : ℂ) V
    simp only [norm_one] at this
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  rw [norm_mul] at h
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (norm_nonneg t)]

open Filter Set Metric in
private theorem normal_holomorphic {ι : Type*} (g : ι → Coordinates → ℂ)
    (hg : ∀ i, Differentiable ℂ (g i)) (U : Set Coordinates) (hU : IsOpen U)
    (hM : ∀ K : Set Coordinates, K ⊆ U → IsCompact K →
      ∃ M : ι → ℝ, Summable M ∧ ∀ i x, x ∈ K → ‖g i x‖ ≤ M i) :
    DifferentiableOn ℂ (fun x => ∑' i, g i x) U := by
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  obtain ⟨M, hMs, hMb⟩ := hM (closedBall x r) hsub (isCompact_closedBall x r)
  have hhalf : 0 < r / 2 := by positivity
  have hinside {y : Coordinates} (hy : y ∈ Metric.ball x (r / 2)) : y ∈ closedBall x r := by
    exact ball_subset_closedBall (ball_subset_ball (by linarith) hy)
  have hderiv : ∀ i y, y ∈ Metric.ball x (r / 2) → ‖fderiv ℂ (g i) y‖ ≤ (4 / r) * M i := by
    intro i y hy
    have hball : Metric.ball y (r / 2) ⊆ closedBall x r := by
      intro z hz
      apply mem_closedBall.mpr
      have := dist_triangle z y x
      have hz' := mem_ball.mp hz
      have hy' := mem_ball.mp hy
      linarith
    have hnorm := Complex.norm_fderiv_le_div_of_mapsTo_ball
      ((hg i).differentiableOn : DifferentiableOn ℂ (g i) (Metric.ball y (r / 2)))
      (R₂ := 2 * M i) (by
        intro z hz
        apply mem_closedBall.mpr
        calc
          dist (g i z) (g i y) ≤ ‖g i z‖ + ‖g i y‖ := by
            simpa only [dist_eq_norm_sub] using norm_sub_le (g i z) (g i y)
          _ ≤ 2 * M i := by linarith [hMb i z (hball hz), hMb i y (hinside hy)]) hhalf
    convert hnorm using 1 <;> field_simp <;> ring
  have hs := hasFDerivAt_tsum_of_isPreconnected (hMs.mul_left (4 / r)) isOpen_ball
    (convex_ball x (r / 2)).isPreconnected
    (fun i y _ => (hg i y).hasFDerivAt) hderiv
    (mem_ball_self hhalf)
    (Summable.of_norm_bounded hMs (fun i => hMb i x (mem_closedBall_self hr.le)))
    (mem_ball_self hhalf)
  exact hs.differentiableAt.differentiableWithinAt

private theorem margin_data (δ : ℝ) (hδ : 0 < δ) :
    ∃ ρ δ₀ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < δ₀ ∧
      ∀ (u : D.Row) (pr : LocalFiniteSums.ExteriorPrime D.recipe.A),
        (u.toFrequency.j pr).val ≠ 0 → ∀ p ∈ OmegaStarMargin δ,
        ∀ i : Fin 2 × ℕ × ℕ × ℕ,
          ‖CorrectionFactors.V pr p.2.2‖ ≤ ρ ∧
          ‖(1 - CorrectionFactors.V pr p.2.2) * tm D u pr p i‖ ≤
            2 * BadPrimeShellSeries.weight ρ i ∧
          (0 < i.1.val + 3 * i.2.1 →
            ‖tm D u pr p i‖ ≤ LocalFiniteSums.Q pr ^ (-δ₀) * BadPrimeShellSeries.weight ρ i) := by
  obtain ⟨ρ, δ₀, hρ0, hρ1, hδ₀, -, h⟩ :=
    BadPrimeShellSeries.seriesTerm_majorant_margin (A := D.recipe.A) (σ := D.recipe.σ)
      (η := D.recipe.target) (hS := D.recipe.traceBad) δ hδ
  exact ⟨ρ, δ₀, hρ0, hρ1, hδ₀, fun u pr hj p hp i =>
    h D.context pr (u.toFrequency.j pr) hj (u.toFrequency.theta pr) p hp i⟩

private theorem sub_one_le_aux (u : D.Row) (pr : LocalFiniteSums.ExteriorPrime D.recipe.A)
    (hj : (u.toFrequency.j pr).val ≠ 0) (p : Coordinates) (ρ q : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hq : 0 ≤ q)
    (hV : ‖CorrectionFactors.V pr p.2.2‖ ≤ ρ)
    (h2 : ∀ i : Fin 2 × ℕ × ℕ × ℕ,
      ‖(1 - CorrectionFactors.V pr p.2.2) * tm D u pr p i‖ ≤ 2 * BadPrimeShellSeries.weight ρ i)
    (h3 : ∀ i : Fin 2 × ℕ × ℕ × ℕ, 0 < i.1.val + 3 * i.2.1 →
      ‖tm D u pr p i‖ ≤ q * BadPrimeShellSeries.weight ρ i) :
    ‖CorrectionFactors.localFactor D.context u pr p.1 p.2.1 p.2.2 - 1‖ ≤
      2 * (∑' i, BadPrimeShellSeries.weight ρ i) * q := by
  have hws := BadPrimeShellSeries.weight_summable hρ0 hρ1
  have hts : Summable (tm D u pr p) :=
    Summable.of_norm_bounded (hws.mul_left (2 / (1 - ρ)))
      (fun i => norm_le_of_norm_one_sub_mul _ _ ρ _ hV hρ1 (h2 i))
  have hb : Summable (BadPrimeShellSeries.baseline pr p.2.2) :=
    Summable.of_norm_bounded hws (BadPrimeShellSeries.baseline_norm_le pr p.2.2 ρ hρ0 hV)
  have hV1 : ‖CorrectionFactors.V pr p.2.2‖ < 1 := lt_of_le_of_lt hV hρ1
  have hcancel := BadPrimeShellSeries.one_sub_V_mul_tsum_baseline pr p.2.2 hV1
  have hr : ∀ i : Fin 2 × ℕ × ℕ × ℕ,
      ‖tm D u pr p i - BadPrimeShellSeries.baseline pr p.2.2 i‖ ≤
        q * BadPrimeShellSeries.weight ρ i := by
    intro i
    by_cases hpos : 0 < i.1.val + 3 * i.2.1
    · have hb0 : BadPrimeShellSeries.baseline pr p.2.2 i = 0 := by
        unfold BadPrimeShellSeries.baseline
        rw [if_neg]
        rintro ⟨he, hl, -⟩
        simp [he, hl] at hpos
      rw [hb0, sub_zero]
      exact h3 i hpos
    · obtain ⟨e, l, k, m⟩ := i
      have hpos' : ¬ 0 < e.val + 3 * l := hpos
      have he : e = 0 := Fin.ext (by simp; omega)
      have hl : l = 0 := by omega
      subst he hl
      have hterm : tm D u pr p (0, 0, k, m) =
          if k = 0 then CorrectionFactors.V pr p.2.2 ^ m else 0 :=
        BadPrimeShellSeries.seriesTerm_leading D.context pr (u.toFrequency.j pr) hj
          (u.toFrequency.theta pr) k m p.1 p.2.1 p.2.2
      have hbase : BadPrimeShellSeries.baseline pr p.2.2 (0, 0, k, m) =
          if k = 0 then CorrectionFactors.V pr p.2.2 ^ m else 0 := by
        simp [BadPrimeShellSeries.baseline]
      rw [hterm, hbase, sub_self, norm_zero]
      exact mul_nonneg hq (BadPrimeShellSeries.weight_nonneg hρ0 _)
  have hrs := tsum_of_norm_bounded (hws.hasSum.mul_left q) hr
  have hid : CorrectionFactors.localFactor D.context u pr p.1 p.2.1 p.2.2 - 1 =
      (1 - CorrectionFactors.V pr p.2.2) *
        ∑' i, (tm D u pr p i - BadPrimeShellSeries.baseline pr p.2.2 i) := by
    rw [hts.tsum_sub hb, mul_sub, hcancel, localFactor_eq D u pr hj] <;> rfl
  have hV2 : ‖1 - CorrectionFactors.V pr p.2.2‖ ≤ 2 := by
    calc ‖1 - CorrectionFactors.V pr p.2.2‖
        ≤ ‖(1 : ℂ)‖ + ‖CorrectionFactors.V pr p.2.2‖ := norm_sub_le _ _
      _ ≤ 2 := by
        simp only [norm_one]
        linarith
  rw [hid, norm_mul]
  calc ‖1 - CorrectionFactors.V pr p.2.2‖ *
        ‖∑' i, (tm D u pr p i - BadPrimeShellSeries.baseline pr p.2.2 i)‖
      ≤ 2 * (q * ∑' i, BadPrimeShellSeries.weight ρ i) :=
        mul_le_mul hV2 hrs (norm_nonneg _) (by norm_num)
    _ = 2 * (∑' i, BadPrimeShellSeries.weight ρ i) * q := by ring

theorem localFactor_differentiableOn (u : D.Row)
    (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) (hj : (u.toFrequency.j pr).val ≠ 0) :
    DifferentiableOn ℂ
      (fun p : Coordinates => CorrectionFactors.localFactor D.context u pr p.1 p.2.1 p.2.2)
      OmegaStar := by
  have hg : ∀ i : Fin 2 × ℕ × ℕ × ℕ, Differentiable ℂ
      (fun x : Coordinates => (1 - CorrectionFactors.V pr x.2.2) * tm D u pr x i) := by
    intro i
    unfold CorrectionFactors.V tm LocalFiniteSums.seriesTerm LocalFiniteSums.qPower
    fun_prop
  have h := normal_holomorphic _ hg OmegaStar EulerGeometry.OmegaStar_isOpen (by
    intro K hKO hK
    obtain ⟨δ, hδ, hKδ⟩ := exists_margin_of_compact K hK hKO
    obtain ⟨ρ, δ₀, hρ0, hρ1, hδ₀, hmaj⟩ := margin_data D δ hδ
    refine ⟨fun i => 2 * BadPrimeShellSeries.weight ρ i,
      (BadPrimeShellSeries.weight_summable hρ0.le hρ1).mul_left 2, ?_⟩
    intro i x hx
    exact (hmaj u pr hj x (hKδ hx) i).2.1)
  refine h.congr ?_
  intro x _
  rw [localFactor_eq D u pr hj]
  simp only [LocalFiniteSums.f, tsum_mul_left]

theorem localSeries_hasSumLocallyUniformlyOn (u : D.Row)
    (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) (hj : (u.toFrequency.j pr).val ≠ 0) :
    HasSumLocallyUniformlyOn
      (fun (i : Fin 2 × ℕ × ℕ × ℕ) (p : Coordinates) =>
        LocalFiniteSums.seriesTerm D.context pr (u.toFrequency.j pr) (u.toFrequency.theta pr)
          i.1 i.2.1 i.2.2.1 i.2.2.2 p.1 p.2.1 p.2.2)
      (fun p : Coordinates =>
        LocalFiniteSums.f D.context pr (u.toFrequency.j pr) (u.toFrequency.theta pr) p.1 p.2.1 p.2.2)
      OmegaStar := by
  rw [hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn,
    tendstoLocallyUniformlyOn_iff_forall_isCompact EulerGeometry.OmegaStar_isOpen]
  intro K hKO hK
  obtain ⟨δ, hδ, hKδ⟩ := exists_margin_of_compact K hK hKO
  obtain ⟨ρ, δ₀, hρ0, hρ1, hδ₀, hmaj⟩ := margin_data D δ hδ
  have hu : Summable (fun i : Fin 2 × ℕ × ℕ × ℕ =>
      2 / (1 - ρ) * BadPrimeShellSeries.weight ρ i) :=
    (BadPrimeShellSeries.weight_summable hρ0.le hρ1).mul_left _
  have h := HasSumUniformlyOn.of_norm_le_summable
    (f := fun (i : Fin 2 × ℕ × ℕ × ℕ) (p : Coordinates) => tm D u pr p i) hu (by
      intro i x hx
      obtain ⟨hV, h2, -⟩ := hmaj u pr hj x (hKδ hx) i
      exact norm_le_of_norm_one_sub_mul _ _ ρ _ hV hρ1 h2)
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn] at h
  exact h

theorem localFactor_sub_one_le (δ' : ℝ) (hδ' : 0 < δ') :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ (u : D.Row) (pr : LocalFiniteSums.ExteriorPrime D.recipe.A),
        (u.toFrequency.j pr).val ≠ 0 → ∀ p ∈ OmegaStarMargin δ',
          ‖CorrectionFactors.localFactor D.context u pr p.1 p.2.1 p.2.2 - 1‖ ≤
            C * LocalFiniteSums.Q pr ^ (-δ) := by
  obtain ⟨ρ, δ₀, hρ0, hρ1, hδ₀, hmaj⟩ := margin_data D δ' hδ'
  have hS : 0 ≤ ∑' i, BadPrimeShellSeries.weight ρ i :=
    tsum_nonneg (BadPrimeShellSeries.weight_nonneg hρ0.le)
  refine ⟨2 * (∑' i, BadPrimeShellSeries.weight ρ i) + 1, δ₀, by linarith, hδ₀, ?_⟩
  intro u pr hj p hp
  have hQ : 0 ≤ LocalFiniteSums.Q pr ^ (-δ₀) :=
    Real.rpow_nonneg (Q_pos' pr).le _
  have h := sub_one_le_aux D u pr hj p ρ _ hρ0.le hρ1 hQ
    (hmaj u pr hj p hp (0, 0, 0, 0)).1
    (fun i => (hmaj u pr hj p hp i).2.1) (fun i hi => (hmaj u pr hj p hp i).2.2 hi)
  refine h.trans ?_
  nlinarith [mul_nonneg hS hQ]

theorem localFactor_sub_one_le_paddedBoxes :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : D.Row) (pr : LocalFiniteSums.ExteriorPrime D.recipe.A),
        (u.toFrequency.j pr).val ≠ 0 → ∀ p ∈ paddedBoxes,
          ‖CorrectionFactors.localFactor D.context u pr p.1 p.2.1 p.2.2 - 1‖ ≤
            C * LocalFiniteSums.Q pr ^ (-(1 / 20000 : ℝ)) := by
  have hmaj := BadPrimeShellSeries.seriesTerm_majorant_paddedBoxes (A := D.recipe.A)
    (σ := D.recipe.σ) (η := D.recipe.target) (hS := D.recipe.traceBad)
  have hρ0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 8 : ℝ)) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hρ1 : (2 : ℝ) ^ (-(1 / 8 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hS : 0 ≤ ∑' i, BadPrimeShellSeries.weight ((2 : ℝ) ^ (-(1 / 8 : ℝ))) i :=
    tsum_nonneg (BadPrimeShellSeries.weight_nonneg hρ0)
  refine ⟨2 * (∑' i, BadPrimeShellSeries.weight ((2 : ℝ) ^ (-(1 / 8 : ℝ))) i) + 1,
    by linarith, ?_⟩
  intro u pr hj p hp
  have hQ : 0 ≤ LocalFiniteSums.Q pr ^ (-(1 / 20000 : ℝ)) :=
    Real.rpow_nonneg (Q_pos' pr).le _
  have h := sub_one_le_aux D u pr hj p _ _ hρ0 hρ1 hQ
    (hmaj D.context pr (u.toFrequency.j pr) hj (u.toFrequency.theta pr) p hp (0, 0, 0, 0)).1
    (fun i => (hmaj D.context pr (u.toFrequency.j pr) hj (u.toFrequency.theta pr) p hp i).2.1)
    (fun i hi => (hmaj D.context pr (u.toFrequency.j pr) hj (u.toFrequency.theta pr) p hp i).2.2 hi)
  refine h.trans ?_
  nlinarith [mul_nonneg hS hQ]

end

end DedekindZetaZeroFree.Quantitative.EulerBadPrime

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.Poisson.NormalConvergence
section







namespace DedekindZetaZeroFree.Quantitative.EulerProductAux

noncomputable section

open DedekindZetaZeroFree DedekindZetaZeroFree.CorrectionFactors DedekindZetaZeroFree.LocalFiniteSums
open scoped NumberField Classical

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private lemma Q_gt_one (p : ExteriorPrime A) : 1 < Q p := by
  change 1 < (Ideal.absNorm p.val.asIdeal : ℝ)
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p.val

private lemma chi_le (p : ExteriorPrime A) (u : A.R) :
    ‖chi (σ := σ) p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) u)‖ ≤ 1 := by
  letI := A.exteriorResidue_finite (primeIdeal p)
  letI := Fintype.ofFinite (A.R ⧸ A.extendIdeal (primeIdeal p))ˣ
  by_cases hu : IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) u)
  · obtain ⟨v, hv⟩ := hu
    rw [← hv]
    have h := Complex.norm_eq_one_of_mem_rootsOfUnity
      ((chi (σ := σ) p).apply_mem_rootsOfUnity v)
    simpa only [MulChar.coe_equivToUnitHom] using h.le
  · simp [MulChar.map_nonunit _ hu]

private lemma eta_le (p : ExteriorPrime A) : ‖η p.val.asIdeal‖ ≤ 1 := by
  by_cases h : η p.val.asIdeal = 0
  · simp [h]
  · exact (RayClassBridge.rayClassCharacter_norm_of_ne_zero F
      (primitive12_totallyComplex F A.zeta12 A.primitive_zeta12)
      A.modulus A.modulus_ne_zero η p.val.asIdeal h).le

private lemma qPower_norm (p : ExteriorPrime A) (s : ℂ) :
    ‖qPower p s‖ = Real.exp (s.re * Real.log (Q p)) := by
  simp [qPower, Complex.norm_exp]

private lemma norm_V' (p : ExteriorPrime A) (z : ℂ) :
    ‖V p z‖ = Real.exp ((-6 * z.re) * Real.log (Q p)) := by
  simp [V, qPower_norm]

private lemma norm_W' (p : ExteriorPrime A) (u : A.R) (w : ℂ) :
    ‖W (σ := σ) p u w‖ ≤ Real.exp (-w.re * Real.log (Q p)) := by
  simp only [W, norm_mul, qPower_norm, Complex.neg_re]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (chi_le p u)

private lemma norm_D' (p : ExteriorPrime A) (u : A.R) (ξ : ℂ) :
    ‖D (σ := σ) (η := η) p u ξ‖ ≤ Real.exp (-ξ.re * Real.log (Q p)) := by
  simp only [D, norm_mul, norm_star, qPower_norm, Complex.neg_re]
  exact mul_le_of_le_one_left (Real.exp_pos _).le
    (mul_le_one₀ (eta_le p) (norm_nonneg _) (chi_le p u))

private lemma norm_E' (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (ξ z : ℂ) :
    ‖E C p ξ z‖ = Real.exp ((4 - 6 * ξ.re - 6 * z.re) * Real.log (Q p)) := by
  have hθ : ‖vartheta C p‖ = 1 := Circle.norm_coe _
  simp only [E, norm_mul, norm_pow, hθ, one_pow, one_mul,
    qPower_norm, norm_V']
  rw [← Real.exp_add]
  congr 1
  simp
  ring

private lemma star_region (x : Coordinates) (hx : x ∈ DedekindZetaZeroFree.Quantitative.EulerDomain.OmegaStar) :
    0 < 6 * x.2.2.re ∧ 0 < x.2.1.re ∧ 0 < x.1.re ∧ 0 < 6 * x.1.re + 6 * x.2.2.re - 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hx
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma norms_lt_one_star (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (u : A.R) (x : Coordinates)
    (hx : x ∈ DedekindZetaZeroFree.Quantitative.EulerDomain.OmegaStar) :
    ‖V p x.2.2‖ < 1 ∧ ‖W (σ := σ) p u x.2.1‖ < 1 ∧
    ‖D (σ := σ) (η := η) p u x.1‖ < 1 ∧ ‖E C p x.1 x.2.2‖ < 1 := by
  obtain ⟨hz, hw, hξ, he⟩ := star_region x hx
  have hlog := Real.log_pos (Q_gt_one p)
  have hexp : ∀ a : ℝ, a < 0 → Real.exp (a * Real.log (Q p)) < 1 := by
    intro a ha
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hlog)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_V']; exact hexp _ (by linarith)
  · exact (norm_W' p u _).trans_lt (hexp _ (by linarith))
  · exact (norm_D' p u _).trans_lt (hexp _ (by linarith))
  · rw [norm_E']; exact hexp _ (by linarith)

private lemma denominators_ne_zero_star (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (u : A.R) (x : Coordinates)
    (hx : x ∈ DedekindZetaZeroFree.Quantitative.EulerDomain.OmegaStar) :
    1 - V p x.2.2 ≠ 0 ∧
    1 - W (σ := σ) p u x.2.1 ≠ 0 ∧
    1 - D (σ := σ) (η := η) p u x.1 ≠ 0 ∧
    1 - E C p x.1 x.2.2 ≠ 0 := by
  obtain ⟨hv, hw, hd, he⟩ := norms_lt_one_star C p u x hx
  have h : ∀ a : ℂ, ‖a‖ < 1 → 1 - a ≠ 0 := by
    intro a ha heq
    have : a = 1 := (sub_eq_zero.mp heq).symm
    simp [this] at ha
  exact ⟨h _ hv, h _ hw, h _ hd, h _ he⟩

set_option maxHeartbeats 1500000 in
theorem goodFactor_differentiableOn_star
    (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (u : A.R) :
    DifferentiableOn ℂ (fun x : Coordinates => goodFactor C p u x.1 x.2.1 x.2.2)
      DedekindZetaZeroFree.Quantitative.EulerDomain.OmegaStar := by
  have hξ : Differentiable ℂ (fun x : Coordinates => x.1) := differentiable_fst
  have hw : Differentiable ℂ (fun x : Coordinates => x.2.1) := differentiable_snd.fst
  have hz : Differentiable ℂ (fun x : Coordinates => x.2.2) := differentiable_snd.snd
  have hv : Differentiable ℂ (fun x : Coordinates => V p x.2.2) := by
    unfold V qPower; fun_prop
  have hw' : Differentiable ℂ (fun x : Coordinates => W (σ := σ) p u x.2.1) := by
    unfold W qPower; fun_prop
  have hd : Differentiable ℂ (fun x : Coordinates => D (σ := σ) (η := η) p u x.1) := by
    unfold D qPower; fun_prop
  have he : Differentiable ℂ (fun x : Coordinates => E C p x.1 x.2.2) := by
    unfold E V qPower; fun_prop
  intro x hx
  obtain ⟨nv, nw, nd, ne⟩ := denominators_ne_zero_star C p u x hx
  have hvx := hv x
  have hwx := hw' x
  have hdx := hd x
  have hex := he x
  apply DifferentiableAt.differentiableWithinAt
  unfold goodFactor goodRational
  dsimp only
  fun_prop (disch := assumption)

theorem frequency_good_cofinite
    (C : A.GeneralArithmeticContext σ η hS) (U : Frequency C) :
    ∀ᶠ p : ExteriorPrime A in Filter.cofinite, (U.j p).val = 0 := by
  apply Filter.eventually_cofinite.mpr
  have hinj : Function.Injective (fun p : ExteriorPrime A => p.val.asIdeal) :=
    IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.comp Subtype.val_injective
  simpa [Frequency.j, idealPrimeExponent, Multiset.count_eq_zero] using
    (UniqueFactorizationMonoid.normalizedFactors U.ideal.val).finite_toSet.preimage
      hinj.injOn

private theorem exterior_not_mem (p : ExteriorPrime A) : p.val ∉ A.Sf := by
  intro hp
  have he := (A.exterior_iff ⟨p.val.asIdeal, p.val.ne_bot⟩).mp p.property p.val hp
  simp only [sup_idem] at he
  exact p.val.isPrime.ne_top he

theorem summable_majorant (M a : ℝ) (ha : 1 < a) :
    Summable (fun p : ExteriorPrime A => M * (Q p) ^ (-a)) := by
  let i : ExteriorPrime A → {p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // p ∉ A.Sf} :=
    fun p => ⟨p.val, exterior_not_mem p⟩
  have hi : Function.Injective i := by
    intro p q h
    apply Subtype.ext
    exact congrArg (fun r : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // p ∉ A.Sf} => r.val) h
  have hs := (summable_exterior_prime_norm_rpow F A.Sf a ha).comp_injective hi
  simpa [Function.comp_def, i, Q, SArithmeticData.exteriorNorm, idealNorm, primeIdeal]
    using hs.mul_left M

theorem exists_margin (K : Set Coordinates) (hK : IsCompact K)
    (hKO : K ⊆ DedekindZetaZeroFree.Quantitative.EulerDomain.OmegaStar) :
    ∃ δ : ℝ, 0 < δ ∧ K ⊆ DedekindZetaZeroFree.Quantitative.EulerDomain.OmegaStarMargin δ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, Set.empty_subset _⟩
  let g : Coordinates → ℝ := fun p =>
    min p.1.re (min p.2.1.re (min p.2.2.re (min (6 * p.2.2.re + p.2.1.re - 1)
      (min (p.1.re + 6 * p.2.2.re - 1) (min (p.1.re + p.2.1.re - 1)
      (min (p.1.re + p.2.1.re + 6 * p.2.2.re - 2) (min (6 * p.1.re + 6 * p.2.2.re - 5)
      (min (p.1.re - 1 / 2) (min (3 * p.1.re - 2) (3 * p.1.re + p.2.1.re - 5 / 2))))))))))
  have hg : Continuous g := by
    simp only [g]
    repeat' refine Continuous.min ?_ ?_
    all_goals fun_prop
  obtain ⟨p0, hp0, hmin⟩ := hK.exists_isMinOn hne hg.continuousOn
  have key : ∀ (δ : ℝ) (q : Coordinates), δ ≤ g q →
      q ∈ DedekindZetaZeroFree.Quantitative.EulerDomain.OmegaStarMargin δ := by
    intro δ q hq
    simp only [g, le_min_iff] at hq
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hpos : 0 < g p0 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hKO hp0
    simp only [g, lt_min_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  exact ⟨g p0, hpos, fun q hq => key _ q (isMinOn_iff.mp hmin q hq)⟩

section MultiVitali

open Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem norm_fderiv_le_of_bound {G : E → ℂ} {y : E} {r M : ℝ} (hr : 0 < r)
    (hd : ∀ z ∈ closedBall y r, DifferentiableAt ℂ G z)
    (hb : ∀ z ∈ closedBall y r, ‖G z‖ ≤ M) : ‖fderiv ℂ G y‖ ≤ M / r := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb y (mem_closedBall_self hr.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM hr.le) fun h => ?_
  by_cases h0 : h = 0
  · simp [h0]
  have hh : 0 < ‖h‖ := norm_pos_iff.mpr h0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = r / ‖h‖ := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; exact div_pos hr hh
  have hcr : c * ‖h‖ = r := by rw [hc]; exact div_mul_cancel₀ _ hh.ne'
  obtain ⟨v, hv⟩ : ∃ v : E, v = (c : ℂ) • h := ⟨_, rfl⟩
  have hmem : ∀ t : ℂ, ‖t‖ ≤ 1 → y + t • v ∈ closedBall y r := by
    intro t ht
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, hv, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg hcpos.le, hcr]
    calc ‖t‖ * r ≤ 1 * r := mul_le_mul_of_nonneg_right ht hr.le
      _ = r := one_mul r
  have haff : ∀ t : ℂ, HasDerivAt (fun t : ℂ => y + t • v) v t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const v).const_add y
  have hGy : HasFDerivAt G (fderiv ℂ G y) (y + (0 : ℂ) • v) := by
    rw [zero_smul, add_zero]
    exact (hd y (mem_closedBall_self hr.le)).hasFDerivAt
  have hderiv : HasDerivAt (fun t : ℂ => G (y + t • v)) (fderiv ℂ G y v) 0 :=
    hGy.comp_hasDerivAt (0 : ℂ) (haff 0)
  have hdφ : DifferentiableOn ℂ (fun t : ℂ => G (y + t • v)) (closedBall 0 1) := by
    intro t ht
    have ht' : ‖t‖ ≤ 1 := by simpa using ht
    have h1 : HasFDerivAt G (fderiv ℂ G (y + t • v)) (y + t • v) :=
      (hd _ (hmem t ht')).hasFDerivAt
    exact (h1.comp_hasDerivAt t (haff t)).differentiableAt.differentiableWithinAt
  have hdc : DiffContOnCl ℂ (fun t : ℂ => G (y + t • v)) (Metric.ball 0 1) :=
    ⟨hdφ.mono ball_subset_closedBall,
      hdφ.continuousOn.mono (closure_ball (0 : ℂ) one_ne_zero).subset⟩
  have hest := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ)) (R := 1)
    one_pos hdc (C := M) (fun t ht => hb _ (hmem t (by simpa using ht.le)))
  rw [hderiv.deriv, div_one, hv, map_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hcpos.le] at hest
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  have := mul_le_mul_of_nonneg_right hest hh.le
  calc ‖fderiv ℂ G y h‖ * r = c * ‖fderiv ℂ G y h‖ * ‖h‖ := by rw [← hcr]; ring
    _ ≤ M * ‖h‖ := this

theorem differentiableOn_of_tendstoLocallyUniformlyOn [ProperSpace E] {ι : Type*}
    [SemilatticeSup ι] [Nonempty ι]
    {F : ι → E → ℂ} {f : E → ℂ} {U : Set E} (hU : IsOpen U)
    (hf : TendstoLocallyUniformlyOn F f atTop U) (hF : ∀ n, DifferentiableOn ℂ (F n) U) :
    DifferentiableOn ℂ f U := by
  intro x hx
  obtain ⟨r, hr, hsub⟩ : ∃ r : ℝ, 0 < r ∧ closedBall x (2 * r) ⊆ U := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
    exact ⟨ε / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hball⟩
  have hK : TendstoUniformlyOn F f atTop (closedBall x (2 * r)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hf _ hsub
      (isCompact_closedBall x (2 * r))
  have hKc := Metric.uniformCauchySeqOn_iff.mp hK.uniformCauchySeqOn
  have hFd : ∀ n, ∀ z ∈ closedBall x (2 * r), DifferentiableAt ℂ (F n) z :=
    fun n z hz => (hF n).differentiableAt (hU.mem_nhds (hsub hz))
  have hcauchy : UniformCauchySeqOn (fun n => fderiv ℂ (F n)) atTop (Metric.ball x r) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hKc (ε * r / 2) (by positivity)
    refine ⟨N, fun m hm n hn y hy => ?_⟩
    have hyr : closedBall y r ⊆ closedBall x (2 * r) := by
      intro z hz
      rw [mem_closedBall_iff_norm] at hz ⊢
      have hy' : ‖y - x‖ < r := mem_ball_iff_norm.mp hy
      calc ‖z - x‖ = ‖(z - y) + (y - x)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖z - y‖ + ‖y - x‖ := norm_add_le _ _
        _ ≤ 2 * r := by linarith
    have hdm : ∀ z ∈ closedBall y r, DifferentiableAt ℂ (fun z => F m z - F n z) z :=
      fun z hz => (hFd m z (hyr hz)).sub (hFd n z (hyr hz))
    have hest := norm_fderiv_le_of_bound (G := fun z => F m z - F n z) (y := y) (r := r)
      (M := ε * r / 2) hr hdm (fun z hz => by
        have := hN m hm n hn z (hyr hz)
        rw [dist_eq_norm] at this
        exact this.le)
    have hy0 : y ∈ closedBall y r := mem_closedBall_self hr.le
    have heq : fderiv ℂ (fun z => F m z - F n z) y = fderiv ℂ (F m) y - fderiv ℂ (F n) y :=
      ((hFd m y (hyr hy0)).hasFDerivAt.sub (hFd n y (hyr hy0)).hasFDerivAt).fderiv
    rw [heq] at hest
    rw [dist_eq_norm]
    have : ε * r / 2 / r = ε / 2 := by field_simp
    rw [this] at hest
    linarith
  have hex : ∀ y ∈ Metric.ball x r, ∃ a, Tendsto (fun n => fderiv ℂ (F n) y) atTop (𝓝 a) :=
    fun y hy => cauchySeq_tendsto_of_complete (hcauchy.cauchySeq hy)
  choose! g' hg' using hex
  have hlim := hcauchy.tendstoUniformlyOn_of_tendsto hg'
  have hder := hasFDerivAt_of_tendstoUniformlyOn (f := F) (g := f) isOpen_ball hlim
    (fun n y hy => (hFd n y (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith)) hy)).hasFDerivAt)
    (fun y hy => hf.tendsto_at (hsub (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith)) hy)))
    (mem_ball_self hr)
  exact hder.differentiableAt.differentiableWithinAt

theorem diffOn_finsetProd {ι : Type*} (s : Finset ι) {G : ι → E → ℂ} {U : Set E}
    (h : ∀ i ∈ s, DifferentiableOn ℂ (G i) U) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ s, G i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using differentiableOn_const (1 : ℂ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end MultiVitali

end

end DedekindZetaZeroFree.Quantitative.EulerProductAux

namespace DedekindZetaZeroFree.Quantitative.EulerDomain

noncomputable section

open DedekindZetaZeroFree NumberField
open scoped Classical

theorem OmegaStar_isOpen : IsOpen OmegaStar := by
  simp only [OmegaStar, Set.setOf_and]
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

private theorem localFactor_diffOn_star (u : D.Row)
    (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) :
    DifferentiableOn ℂ
      (fun p : Coordinates => CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2)
      OmegaStar := by
  by_cases hj : (CorrectionFactors.Frequency.j u.toFrequency pr).val = 0
  · simpa only [CorrectionFactors.localFactor, if_pos hj] using
      DedekindZetaZeroFree.Quantitative.EulerProductAux.goodFactor_differentiableOn_star D.context pr (CorrectionFactors.Frequency.u u.toFrequency)
  · exact DedekindZetaZeroFree.Quantitative.EulerBadPrime.localFactor_differentiableOn D u pr hj

private theorem hasProdUniformlyOn_star (u : D.Row) (K : Set Coordinates)
    (hK : IsCompact K) (hKO : K ⊆ OmegaStar) :
    HasProdUniformlyOn
      (fun (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) (p : Coordinates) =>
        CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2)
      (fun p : Coordinates =>
        ∏' pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
          CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2) K := by
  obtain ⟨δ', hδ', hKm⟩ := DedekindZetaZeroFree.Quantitative.EulerProductAux.exists_margin K hK hKO
  obtain ⟨M, δ, hM, hδ, hbound⟩ := DedekindZetaZeroFree.Quantitative.EulerGoodPrime.localFactor_sub_one_le D δ' hδ'
  have hb : ∀ᶠ pr : LocalFiniteSums.ExteriorPrime D.recipe.A in Filter.cofinite,
      ∀ x ∈ K, ‖CorrectionFactors.localFactor D.context u.toFrequency pr x.1 x.2.1 x.2.2 - 1‖ ≤
        M * (LocalFiniteSums.Q pr) ^ (-(1 + δ)) := by
    filter_upwards [DedekindZetaZeroFree.Quantitative.EulerProductAux.frequency_good_cofinite D.context u.toFrequency]
      with pr hpr
    intro x hx
    have h := hbound u pr hpr x (hKm hx)
    have e : (-1 - δ) = -(1 + δ) := by ring
    rwa [e] at h
  have hcts : ∀ pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
      ContinuousOn (fun x : Coordinates =>
        CorrectionFactors.localFactor D.context u.toFrequency pr x.1 x.2.1 x.2.2 - 1) K := by
    intro pr
    exact ((localFactor_diffOn_star D u pr).continuousOn.mono hKO).sub continuousOn_const
  simpa only [add_sub_cancel] using
    (DedekindZetaZeroFree.Quantitative.EulerProductAux.summable_majorant (A := D.recipe.A) M (1 + δ)
      (by linarith)).hasProdUniformlyOn_one_add hK hb hcts

theorem Hu_normal_convergence (u : D.Row) :
    OmegaStar ⊆
      {p : Coordinates | Multipliable (fun pr : LocalFiniteSums.ExteriorPrime D.recipe.A =>
        CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2)} ∧
    HasProdLocallyUniformlyOn
      (fun (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) (p : Coordinates) =>
        CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2)
      (fun p : Coordinates =>
        ∏' pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
          CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2) OmegaStar ∧
    DifferentiableOn ℂ
      (fun p : Coordinates =>
        ∏' pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
          CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2) OmegaStar ∧
    (∀ p ∈ OmegaStar ∩ CorrectionFactors.Omega,
      ∀ h : Multipliable (fun pr : LocalFiniteSums.ExteriorPrime D.recipe.A =>
        CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2),
        CorrectionFactors.H_u D.context u.toFrequency p.1 p.2.1 p.2.2 h =
          ∏' pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
            CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2) := by
  have hloc : HasProdLocallyUniformlyOn
      (fun (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) (p : Coordinates) =>
        CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2)
      (fun p : Coordinates =>
        ∏' pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
          CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2) OmegaStar :=
    hasProdLocallyUniformlyOn_of_forall_compact OmegaStar_isOpen
      (fun K hKO hK => hasProdUniformlyOn_star D u K hK hKO)
  refine ⟨fun p hp => ?_, hloc, ?_, fun p _ h => rfl⟩
  · exact ((hasProdUniformlyOn_star D u {p} isCompact_singleton
      (Set.singleton_subset_iff.mpr hp)).hasProd (Set.mem_singleton p)).multipliable
  · have htlu : TendstoLocallyUniformlyOn
        (fun (s : Finset (LocalFiniteSums.ExteriorPrime D.recipe.A)) (p : Coordinates) =>
          ∏ pr ∈ s, CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2)
        (fun p : Coordinates =>
          ∏' pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
            CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2)
        Filter.atTop OmegaStar := hloc
    exact DedekindZetaZeroFree.Quantitative.EulerProductAux.differentiableOn_of_tendstoLocallyUniformlyOn
      OmegaStar_isOpen htlu fun s =>
        DedekindZetaZeroFree.Quantitative.EulerProductAux.diffOn_finsetProd s fun pr _ => localFactor_diffOn_star D u pr

end

end DedekindZetaZeroFree.Quantitative.EulerDomain

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.ResidueFormulas
section









namespace DedekindZetaZeroFree.Quantitative.PrincipalResidueFormulas

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel
  DedekindZetaZeroFree.Quantitative.PrincipalKernelDefinitions
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem existsUnique_principal_row : ∃! r : D.Row, r.u = 1 :=
  ⟨ActualRowCount.principalRow D, ActualRowCount.principalRow_u D,
    fun _ h => ActualRowCount.eq_principalRow D h⟩

section Aux
open IsDedekindDomain Filter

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

private theorem L_eq_zeta
    (s : ℂ) (hs : 1 < s.re) : D.recipe.L s = InitialSeparatedEuler.zetaS D.recipe.A s := by
  let W : Ideal (𝓞 F) → ℂ := fun I => D.recipe.target I * (Ideal.absNorm I : ℂ) ^ (-s)
  have hW0 : W ⊥ = 0 := by simp [W, (D.recipe.target.eq_zero_iff' ⊥).mpr (Or.inl rfl)]
  have hWmul (a b : Ideal (𝓞 F)) : W (a*b) = W a * W b := by
    dsimp [W]
    rw [D.recipe.target.map_mul', map_mul Ideal.absNorm, Nat.cast_mul]
    have hp : ((Ideal.absNorm a : ℂ) * (Ideal.absNorm b : ℂ)) ^ (-s) =
        (Ideal.absNorm a : ℂ) ^ (-s) * (Ideal.absNorm b : ℂ) ^ (-s) := by
      exact_mod_cast Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg (Ideal.absNorm a) : (0 : ℝ) ≤ Ideal.absNorm a)
        (Nat.cast_nonneg (Ideal.absNorm b) : (0 : ℝ) ≤ Ideal.absNorm b) (-s)
    rw [hp]; ring
  have hdel := finite_prime_delete_hasSum F W hW0 hWmul _
    (D.recipe.continuation.series s hs) D.recipe.A.Sf
  let g : Ideal (𝓞 F) → ℂ := fun I => if ∃ v ∈ D.recipe.A.Sf, I ≤ v.asIdeal then 0 else W I
  have hg : Function.support g ⊆ {I | I ≠ ⊥ ∧ I ⊔ D.recipe.A.cS = ⊤} := by
    intro I hI
    have hi : I ≠ ⊥ := by intro h; subst I; simpa [g, W, hW0] using hI
    refine ⟨hi, ?_⟩
    apply (D.recipe.A.exterior_iff ⟨I, hi⟩).mpr
    intro v hv
    have hn : ¬ I ≤ v.asIdeal := by
      intro h
      exact hI (by simp [g, show ∃ v ∈ D.recipe.A.Sf, I ≤ v.asIdeal from ⟨v,hv,h⟩])
    by_contra ht
    have he := v.isMaximal.eq_of_le ht le_sup_right
    exact hn (by rw [he]; exact le_sup_left)
  have hext := (hasSum_subtype_iff_of_support_subset hg).mpr hdel
  have heq (I : D.recipe.A.Exterior) : g I.val = (Ideal.absNorm I.val : ℂ)^(-s) := by
    have hn : ¬ ∃ v ∈ D.recipe.A.Sf, I.val ≤ v.asIdeal := by
      rintro ⟨v,hv,h⟩
      have ht := (D.recipe.A.exterior_iff ⟨I.val,I.property.1⟩).mp I.property.2 v hv
      have : I.val ⊔ v.asIdeal ≤ v.asIdeal := sup_le h le_rfl
      rw [ht] at this
      exact v.isMaximal.ne_top (top_unique this)
    rw [show g I.val = W I.val by simp [g,hn]]
    dsimp [W]
    rw [D.recipe.probe.principal I.val I.property.1 ?_, one_mul]
    by_contra h
    obtain ⟨p,hp,hle⟩ := Ideal.exists_le_maximal (I.val ⊔ D.recipe.A.modulus) h
    have hmod : D.recipe.A.modulus ≤ p := le_sup_right.trans hle
    have hp0 : p ≠ ⊥ := ne_bot_of_le_ne_bot D.recipe.A.modulus_ne_zero hmod
    let v : HeightOneSpectrum (𝓞 F) := ⟨p,hp.isPrime,hp0⟩
    have ht := (D.recipe.A.exterior_iff ⟨I.val,I.property.1⟩).mp I.property.2 v
      (D.recipe.A.modulus_support v hmod)
    have : I.val ⊔ p ≤ p := sup_le (le_sup_left.trans hle) le_rfl
    rw [ht] at this
    exact hp.ne_top (top_unique this)
  have hres := hext.tsum_eq.symm
  simp only [Function.comp_def] at hres
  change _ = ∑' I : D.recipe.A.Exterior, g I.val at hres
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

end Aux

theorem zetaSCont_eq_zetaS (s : ℂ) (hs : 1 < s.re) : D.zetaSCont s = D.zetaS s :=
  L_eq_zeta D s hs

theorem zetaSCont_analytic :
    AnalyticOnNhd ℂ D.zetaSCont ({s : ℂ | 0 < s.re} \ {1}) := by
  have hopen : IsOpen ({s : ℂ | 0 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  have hL : DifferentiableOn ℂ D.recipe.continuation.L ({s : ℂ | 0 < s.re} \ {1}) :=
    D.recipe.continuation.L_holo.mono (fun s hs => ⟨hs.1, hs.2⟩)
  have hE : Differentiable ℂ (fun s : ℂ => ∏ v ∈ D.recipe.A.Sf,
      (1 - D.recipe.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))) := by
    intro s
    apply DifferentiableAt.fun_finsetProd
    intro v _
    unfold comparisonRealPower
    fun_prop
  exact hL.mul hE.differentiableOn

private theorem eqOn_punctured {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f ({s : ℂ | 0 < s.re} \ {1}))
    (hg : AnalyticOnNhd ℂ g ({s : ℂ | 0 < s.re} \ {1}))
    (h : ∀ s : ℂ, 1 < s.re → f s = g s) (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) :
    f s = g s := by
  have step : ∀ T : Set ℂ, IsPreconnected T → T ⊆ ({s : ℂ | 0 < s.re} \ {1}) → ∀ z₀ ∈ T,
      f =ᶠ[nhds z₀] g → ∀ s ∈ T, f s = g s :=
    fun T hT hsub z₀ hz₀ hev s hs =>
      (hf.mono hsub).eqOn_of_preconnected_of_eventuallyEq (hg.mono hsub) hT hz₀ hev hs
  have hop1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re

  have hT2o : IsOpen ({c : ℂ | 0 < c.re} ∩ {c : ℂ | 0 < c.im}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have h2 : ∀ s ∈ ({c : ℂ | 0 < c.re} ∩ {c : ℂ | 0 < c.im}), f s = g s := by
    refine step _ ((convex_halfSpace_re_gt (0 : ℝ)).inter
      (convex_halfSpace_im_gt (0 : ℝ))).isPreconnected ?_ ((2 : ℂ) + Complex.I) ?_ ?_
    · rintro x ⟨hx1, hx2⟩
      refine ⟨hx1, ?_⟩
      rintro rfl
      simp at hx2
    · exact ⟨by norm_num, by norm_num⟩
    · have hm : {z : ℂ | 1 < z.re} ∈ nhds ((2 : ℂ) + Complex.I) :=
        hop1.mem_nhds (by norm_num)
      exact Filter.eventually_of_mem hm (fun z hz => h z hz)
  have h3 : ∀ s ∈ ({c : ℂ | 0 < c.re} ∩ {c : ℂ | c.im < 0}), f s = g s := by
    refine step _ ((convex_halfSpace_re_gt (0 : ℝ)).inter
      (convex_halfSpace_im_lt (0 : ℝ))).isPreconnected ?_ ((2 : ℂ) - Complex.I) ?_ ?_
    · rintro x ⟨hx1, hx2⟩
      refine ⟨hx1, ?_⟩
      rintro rfl
      simp at hx2
    · exact ⟨by norm_num, by norm_num⟩
    · have hm : {z : ℂ | 1 < z.re} ∈ nhds ((2 : ℂ) - Complex.I) :=
        hop1.mem_nhds (by norm_num)
      exact Filter.eventually_of_mem hm (fun z hz => h z hz)
  have h4 : ∀ s ∈ ({c : ℂ | 0 < c.re} ∩ {c : ℂ | c.re < 1}), f s = g s := by
    refine step _ ((convex_halfSpace_re_gt (0 : ℝ)).inter
      (convex_halfSpace_re_lt (1 : ℝ))).isPreconnected ?_ ((1 / 2 : ℂ) + Complex.I) ?_ ?_
    · rintro x ⟨hx1, hx2⟩
      refine ⟨hx1, ?_⟩
      rintro rfl
      simp at hx2
    · refine ⟨?_, ?_⟩
      · show (0 : ℝ) < ((1 / 2 : ℂ) + Complex.I).re
        norm_num
      · show ((1 / 2 : ℂ) + Complex.I).re < (1 : ℝ)
        norm_num
    · have hm : ({c : ℂ | 0 < c.re} ∩ {c : ℂ | 0 < c.im}) ∈ nhds ((1 / 2 : ℂ) + Complex.I) :=
        hT2o.mem_nhds ⟨by show (0 : ℝ) < ((1 / 2 : ℂ) + Complex.I).re; norm_num,
          by show (0 : ℝ) < ((1 / 2 : ℂ) + Complex.I).im; norm_num⟩
      exact Filter.eventually_of_mem hm (fun z hz => h2 z hz)
  rcases lt_trichotomy s.im 0 with him | him | him
  · exact h3 s ⟨hs, him⟩
  · rcases lt_trichotomy s.re 1 with hre | hre | hre
    · exact h4 s ⟨hs, hre⟩
    · exact absurd (Complex.ext (by simpa using hre) (by simpa using him)) hs1
    · exact h s hre
  · exact h2 s ⟨hs, him⟩

private theorem exterior_coprime (I : D.recipe.A.Exterior) :
    I.val ⊔ D.recipe.A.modulus = ⊤ := by
  by_contra h
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal (I.val ⊔ D.recipe.A.modulus) h
  have hmod : D.recipe.A.modulus ≤ p := le_sup_right.trans hle
  have hp0 : p ≠ ⊥ := ne_bot_of_le_ne_bot D.recipe.A.modulus_ne_zero hmod
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨p, hp.isPrime, hp0⟩
  have ht := (D.recipe.A.exterior_iff ⟨I.val, I.property.1⟩).mp I.property.2 v
    (D.recipe.A.modulus_support v hmod)
  have : I.val ⊔ p ≤ p := sup_le (le_sup_left.trans hle) le_rfl
  rw [ht] at this
  exact hp.ne_top (top_unique this)

private theorem LpsiRaw_principal (u : D.Row) (hu : u.u = 1) (s : ℂ) :
    D.LpsiRaw u s = InitialSeparatedEuler.zetaS D.recipe.A s := by
  unfold FixedData.LpsiRaw MaskedHeckeMeromorphic.incompleteL
  have hu' : u.toFrequency.u = 1 := hu
  have hsupport : Function.support (fun I : Ideal (𝓞 F) =>
      MaskedHeckeMeromorphic.coefficient u.toFrequency MaskedHeckeMeromorphic.Row.plus I *
        (Ideal.absNorm I : ℂ) ^ (-s)) ⊆
      {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I ⊔ D.recipe.A.cS = ⊤} := by
    intro I hI
    by_contra hn
    change ¬ (I ≠ ⊥ ∧ I ⊔ D.recipe.A.cS = ⊤) at hn
    apply hI
    simp [MaskedHeckeMeromorphic.coefficient, FrequencyCharacterMasks.plusCoefficient, hn]
  rw [← tsum_subtype_eq_of_support_subset hsupport]
  unfold InitialSeparatedEuler.zetaS
  apply tsum_congr
  intro I
  simp [MaskedHeckeMeromorphic.coefficient, FrequencyCharacterMasks.plusCoefficient,
    I.property.1, I.property.2, FrequencyCharacterMasks.plusExteriorCoefficient, hu']

private theorem LlamRaw_principal (u : D.Row) (hu : u.u = 1) (s : ℂ) :
    D.LlamRaw u s = InitialSeparatedEuler.zetaS D.recipe.A s := by
  unfold FixedData.LlamRaw MaskedHeckeMeromorphic.incompleteL
  have hu' : u.toFrequency.u = 1 := hu
  have hsupport : Function.support (fun I : Ideal (𝓞 F) =>
      MaskedHeckeMeromorphic.coefficient u.toFrequency MaskedHeckeMeromorphic.Row.minus I *
        (Ideal.absNorm I : ℂ) ^ (-s)) ⊆
      {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I ⊔ D.recipe.A.cS = ⊤} := by
    intro I hI
    by_contra hn
    change ¬ (I ≠ ⊥ ∧ I ⊔ D.recipe.A.cS = ⊤) at hn
    apply hI
    simp [MaskedHeckeMeromorphic.coefficient, FrequencyCharacterMasks.minusCoefficient,
      FrequencyCharacterMasks.plusCoefficient, hn]
  rw [← tsum_subtype_eq_of_support_subset hsupport]
  unfold InitialSeparatedEuler.zetaS
  apply tsum_congr
  intro I
  have hη := D.recipe.probe.principal I.val I.property.1 (exterior_coprime D I)
  simp [MaskedHeckeMeromorphic.coefficient, FrequencyCharacterMasks.minusCoefficient,
    FrequencyCharacterMasks.plusCoefficient, I.property.1, I.property.2,
    FrequencyCharacterMasks.plusExteriorCoefficient, hu', hη]

theorem q_principal (u : D.Row) (hu : u.u = 1) : D.q u = 1 := by
  rw [ActualRowCount.eq_principalRow D hu]; exact ActualRowCount.q_principalRow D

theorem Lpsi_principal_eq (u : D.Row) (hu : u.u = 1) (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) :
    D.Lpsi u s = D.zetaSCont s := by
  have h1 : ∀ s : ℂ, 1 < s.re → D.Lpsi u s = D.zetaSCont s := by
    intro s hs
    rw [D.Lpsi_eq_raw u s hs, LpsiRaw_principal D u hu s]
    exact (zetaSCont_eq_zetaS D s hs).symm
  exact eqOn_punctured (D.Lpsi_analyticOnNhd u) (zetaSCont_analytic D)
    h1 s hs hs1

theorem Llam_principal_eq (u : D.Row) (hu : u.u = 1) (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) :
    D.Llam u s = D.zetaSCont s := by
  have h1 : ∀ s : ℂ, 1 < s.re → D.Llam u s = D.zetaSCont s := by
    intro s hs
    rw [D.Llam_eq_raw u s hs, LlamRaw_principal D u hu s]
    exact (zetaSCont_eq_zetaS D s hs).symm
  exact eqOn_punctured (D.Llam_analyticOnNhd u) (zetaSCont_analytic D)
    h1 s hs hs1

theorem Hu_slice_eq_H (u : D.Row) (hu : u.u = 1) (ξ : ℂ) (hξ : 1 < ξ.re) :
    EulerDomain.Hu D u ξ 1 (1 / 6) = Spectral.H D ξ := by
  have h1 : EulerDomain.Hu D u ξ 1 (1 / 6) =
      PrincipalMellinComparison.principalContourCorrection D.recipe ξ 1 (1 / 6) := by
    obtain rfl := ActualRowCount.eq_principalRow D hu
    rfl
  rw [h1]
  exact PrincipalMellinComparison.principalContourCorrection_at_double_residue D.recipe ξ
    (by linarith)

def remainingKernel (u : D.Row) (ξ z : ℂ) (Z : ℝ) : ℂ :=
  (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z) *
    Complex.exp ((ξ + z - 1) ^ 2) * D.M z * (D.q u : ℂ) ^ (-z) *
      (D.zetaSCont (6 * z) * EulerDomain.Hu D u ξ 1 z / D.Llam u ξ)

theorem wResidue_eq (u : D.Row) (hu : u.u = 1) (ξ z : ℂ) (Z : ℝ) (hZ : 0 < Z)
    (hξ : 1 < ξ.re)
    (hz : 1 / 20 - EulerDomain.pad ≤ z.re) (hz6 : 6 * z ≠ 1) :
    wResidueLocal D u ξ z Z = Spectral.RS D * D.W1Hat 1 * remainingKernel D u ξ z Z := by
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hmem : ((ξ, (1 : ℂ), z) : EulerDomain.Coordinates) ∈ EulerDomain.OmegaStar := by
    simp only [EulerDomain.OmegaStar, Set.mem_setOf_eq, Complex.one_re]
    simp only [EulerDomain.pad] at hz
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hHu : ContinuousAt (fun w : ℂ => EulerDomain.Hu D u ξ w z) 1 := by
    have hd := (EulerDomain.Hu_normal_convergence D u).2.2.1
    have hat : DifferentiableAt ℂ
        (fun p : EulerDomain.Coordinates => EulerDomain.Hu D u p.1 p.2.1 p.2.2) (ξ, 1, z) :=
      hd.differentiableAt (EulerDomain.OmegaStar_isOpen.mem_nhds hmem)
    have hc : Continuous fun w : ℂ => ((ξ, w, z) : EulerDomain.Coordinates) := by fun_prop
    exact ContinuousAt.comp (f := fun w : ℂ => ((ξ, w, z) : EulerDomain.Coordinates)) (x := 1)
      hat.continuousAt hc.continuousAt
  have hW : Continuous D.W1Hat :=
    (ProbeSheet.MellinProof.realWeight_mellin_differentiable D.recipe.probe.W1).continuous
  have hpow : ContinuousAt (fun w : ℂ => (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 +
      (Scales.smoothingExponent : ℂ) * z + (Scales.yExponent : ℂ) * (w - 1))) 1 :=
    ContinuousAt.const_cpow (by fun_prop) (Or.inl hZc)
  have hQ := (hpow.mul hW.continuousAt).mul hHu
  have hlim := ((Spectral.RS_spec D).mul (hQ.tendsto.mono_left nhdsWithin_le_nhds)).mul_const
    (Complex.exp ((ξ + z - 1) ^ 2) * D.M z * (D.q u : ℂ) ^ (-z) *
      (D.zetaSCont (6 * z) / D.Llam u ξ))
  have hev : ∀ᶠ w in nhdsWithin (1 : ℂ) {1}ᶜ,
      ((w - 1) * D.zetaSCont w * ((Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 +
          (Scales.smoothingExponent : ℂ) * z + (Scales.yExponent : ℂ) * (w - 1)) * D.W1Hat w *
          EulerDomain.Hu D u ξ w z)) *
        (Complex.exp ((ξ + z - 1) ^ 2) * D.M z * (D.q u : ℂ) ^ (-z) *
          (D.zetaSCont (6 * z) / D.Llam u ξ)) =
      (w - 1) * kernelWith D (rowContLocal D) u ξ w z Z := by
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hpos : ∀ᶠ w in nhdsWithin (1 : ℂ) {1}ᶜ, 0 < w.re :=
      eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds (by simp))
    filter_upwards [hpos, self_mem_nhdsWithin] with w hw hw1
    have hw1' : w ≠ 1 := hw1
    unfold kernelWith rowContLocal
    rw [Lpsi_principal_eq D u hu w hw hw1']
    ring
  unfold wResidueLocal
  refine (Filter.Tendsto.congr' hev hlim).limUnder_eq.trans ?_
  unfold remainingKernel
  first
    | (simp only [Pi.mul_apply, sub_self, mul_zero, add_zero]; ring)
    | (simp only [Pi.mul_apply, sub_self, mul_zero, add_zero]; ring)
    | (beta_reduce; ring_nf)
    | (simp; ring)

theorem remainingKernel_principal (u : D.Row) (hu : u.u = 1) (ξ z : ℂ) (Z : ℝ) :
    remainingKernel D u ξ z Z =
      (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z) *
        Complex.exp ((ξ + z - 1) ^ 2) * D.M z *
          (D.zetaSCont (6 * z) * EulerDomain.Hu D u ξ 1 z / D.Llam u ξ) := by
  unfold remainingKernel
  rw [q_principal D u hu]
  simp

theorem zetaSCont_six_residue :
    Filter.Tendsto (fun z : ℂ => (z - 1 / 6) * D.zetaSCont (6 * z))
      (nhdsWithin (1 / 6 : ℂ) {1 / 6}ᶜ) (nhds (Spectral.RS D / 6)) := by
  have h1 : Filter.Tendsto (fun z : ℂ => 6 * z) (nhds (1 / 6 : ℂ))
      (nhds ((6 : ℂ) * (1 / 6))) :=
    (by fun_prop : Continuous fun z : ℂ => 6 * z).tendsto _
  rw [show (6 : ℂ) * (1 / 6) = 1 by norm_num] at h1
  have hφ : Filter.Tendsto (fun z : ℂ => 6 * z) (nhdsWithin (1 / 6 : ℂ) {1 / 6}ᶜ)
      (nhdsWithin (1 : ℂ) {1}ᶜ) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h1.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
    intro h
    apply hz
    linear_combination h / 6
  have hmain := ((Spectral.RS_spec D).comp hφ).const_mul (1 / 6 : ℂ)
  have key : Spectral.RS D / 6 = 1 / 6 * Spectral.RS D := by ring
  rw [key]
  refine hmain.congr (fun z => ?_)
  simp only [Function.comp]
  ring

theorem zResidue_eq (u : D.Row) (hu : u.u = 1) (ξ : ℂ) (hξ : 1 < ξ.re) (Z : ℝ) (hZ : 0 < Z) :
    zResidueLocal D u ξ Z = Spectral.c₀ D * (Z : ℂ) ^ (ξ - 61 / 100) * Spectral.G D ξ := by
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hne1 : ξ ≠ 1 := fun h => by rw [h] at hξ; simp at hξ
  have h16 : (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) := by
    first | norm_num | simp | (push_cast; ring)
  have h16re : ((1 / 6 : ℂ)).re = 1 / 6 := by rw [h16, Complex.ofReal_re]
  have hmem : ((ξ, (1 : ℂ), (1 / 6 : ℂ)) : EulerDomain.Coordinates) ∈
      EulerDomain.OmegaStar := by
    simp only [EulerDomain.OmegaStar, Set.mem_setOf_eq, Complex.one_re, h16re]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hHuz : ContinuousAt (fun z : ℂ => EulerDomain.Hu D u ξ 1 z) (1 / 6) := by
    have hd := (EulerDomain.Hu_normal_convergence D u).2.2.1
    have hat : DifferentiableAt ℂ
        (fun p : EulerDomain.Coordinates => EulerDomain.Hu D u p.1 p.2.1 p.2.2)
        (ξ, 1, 1 / 6) :=
      hd.differentiableAt (EulerDomain.OmegaStar_isOpen.mem_nhds hmem)
    have hc : Continuous fun z : ℂ => ((ξ, (1 : ℂ), z) : EulerDomain.Coordinates) := by
      fun_prop
    exact ContinuousAt.comp
      (f := fun z : ℂ => ((ξ, (1 : ℂ), z) : EulerDomain.Coordinates)) (x := 1 / 6)
      hat.continuousAt hc.continuousAt
  have hMopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hM : ContinuousAt D.M (1 / 6) :=
    (D.M_differentiableOn.differentiableAt
      (hMopen.mem_nhds (by show (0 : ℝ) < ((1 / 6 : ℂ)).re; rw [h16re]; norm_num))).continuousAt
  have hpow : ContinuousAt (fun z : ℂ => (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 +
      (Scales.smoothingExponent : ℂ) * z)) (1 / 6) :=
    ContinuousAt.const_cpow (by fun_prop) (Or.inl hZc)
  have hexp : ContinuousAt (fun z : ℂ => Complex.exp ((ξ + z - 1) ^ 2)) (1 / 6) :=
    (Complex.continuous_exp.comp (by fun_prop : Continuous fun z : ℂ => (ξ + z - 1) ^ 2)).continuousAt
  have hT : ContinuousAt (fun z : ℂ => (Spectral.RS D * D.W1Hat 1) *
      (((Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z) *
        Complex.exp ((ξ + z - 1) ^ 2) * D.M z * EulerDomain.Hu D u ξ 1 z) / D.Llam u ξ))
      (1 / 6) :=
    ((((hpow.mul hexp).mul hM).mul hHuz).div_const _).const_mul _
  have hlim := (zetaSCont_six_residue D).mul (hT.tendsto.mono_left nhdsWithin_le_nhds)
  have hre : ∀ᶠ z in nhdsWithin (1 / 6 : ℂ) {1 / 6}ᶜ, 1 / 20 - EulerDomain.pad < z.re := by
    have hopen : IsOpen {z : ℂ | 1 / 20 - EulerDomain.pad < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hm : ∀ᶠ z in nhds (1 / 6 : ℂ), 1 / 20 - EulerDomain.pad < z.re :=
      hopen.mem_nhds (by
        show 1 / 20 - EulerDomain.pad < ((1 / 6 : ℂ)).re
        rw [h16re]; simp only [EulerDomain.pad]; norm_num)
    exact eventually_nhdsWithin_of_eventually_nhds hm
  have hev : ∀ᶠ z in nhdsWithin (1 / 6 : ℂ) {1 / 6}ᶜ,
      (z - 1 / 6) * D.zetaSCont (6 * z) * ((Spectral.RS D * D.W1Hat 1) *
      (((Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z) *
        Complex.exp ((ξ + z - 1) ^ 2) * D.M z * EulerDomain.Hu D u ξ 1 z) / D.Llam u ξ)) =
      (z - 1 / 6) * wResidueLocal D u ξ z Z := by
    filter_upwards [hre, self_mem_nhdsWithin] with z hz hz1
    have hz1' : z ≠ 1 / 6 := hz1
    have h6 : 6 * z ≠ 1 := by
      intro h
      apply hz1'
      linear_combination h / 6
    rw [wResidue_eq D u hu ξ z Z hZ hξ hz.le h6, remainingKernel_principal D u hu]
    ring
  unfold zResidueLocal
  refine (Filter.Tendsto.congr' hev hlim).limUnder_eq.trans ?_
  beta_reduce
  have hE : (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * (1 / 6)) =
      (Z : ℂ) ^ (ξ - 61 / 100) := by
    congr 1
    simp only [Scales.xExponent, Scales.smoothingExponent]
    push_cast
    ring
  have hex : Complex.exp ((ξ + 1 / 6 - 1) ^ 2) = Complex.exp ((ξ - 5 / 6) ^ 2) := by
    congr 1
    ring
  rw [hE, hex, Hu_slice_eq_H D u hu ξ hξ, Llam_principal_eq D u hu ξ (by linarith) hne1]
  unfold Spectral.c₀ Spectral.G
  ring

end

end DedekindZetaZeroFree.Quantitative.PrincipalResidueFormulas

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.Poisson.SubpowerBounds
section






namespace DedekindZetaZeroFree.Quantitative.EulerSubpower

open DedekindZetaZeroFree.Quantitative.EulerDomain

noncomputable section

open DedekindZetaZeroFree NumberField

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

private theorem q_eq_exteriorNorm (u : D.Row) :
    D.q u = D.recipe.A.exteriorNorm u.toFrequency.ideal := by
  unfold FixedData.q
  change (Nat.card (D.recipe.A.R ⧸ Ideal.span {u.toFrequency.u}) : ℝ) = _
  rw [u.toFrequency.generates.2, D.recipe.A.exteriorResidue_card] <;> rfl

private theorem subpower_core (δ' : ℝ) (ε : ℝ) (hε : 0 < ε)
    (hgood : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ (u : D.Row) (pr : LocalFiniteSums.ExteriorPrime D.recipe.A),
        (u.toFrequency.j pr).val = 0 → ∀ p ∈ OmegaStarMargin δ',
          ‖CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2 - 1‖ ≤
            C * LocalFiniteSums.Q pr ^ (-1 - δ))
    (hbad' : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ (u : D.Row) (pr : LocalFiniteSums.ExteriorPrime D.recipe.A),
        (u.toFrequency.j pr).val ≠ 0 → ∀ p ∈ OmegaStarMargin δ',
          ‖CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2 - 1‖ ≤
            C * LocalFiniteSums.Q pr ^ (-δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : D.Row, ∀ p ∈ OmegaStarMargin δ',
      Multipliable (fun pr : LocalFiniteSums.ExteriorPrime D.recipe.A =>
        CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2) →
      ‖∏' pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
        CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2‖ ≤
          C * D.q u ^ ε := by
  obtain ⟨Mg, δg, hMg, hδg, hg⟩ := hgood
  obtain ⟨Bb, δb, hBb, hδb, hb⟩ := hbad'
  obtain ⟨K, hK, hsmall⟩ :=
    fixed_small_prime_subpower F D.recipe.A.cS Bb δb ε hBb.le hδb hε
  have hQ : ∀ p : LocalFiniteSums.ExteriorPrime D.recipe.A, 0 < LocalFiniteSums.Q p :=
    fun p => D.recipe.A.exteriorNorm_pos (LocalFiniteSums.primeIdeal p)
  let g : LocalFiniteSums.ExteriorPrime D.recipe.A → ℝ := fun p =>
    Mg * LocalFiniteSums.Q p ^ (-(1 + δg))
  have hg0 : ∀ p, 0 ≤ g p := fun p =>
    mul_nonneg hMg.le (Real.rpow_nonneg (hQ p).le _)
  have hgs : Summable g := by
    let e : LocalFiniteSums.ExteriorPrime D.recipe.A → NonzeroIdeal F :=
      fun p => ⟨p.val.asIdeal, p.val.ne_bot⟩
    have he : Function.Injective e := by
      intro p q hpq
      apply Subtype.ext
      apply IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
      exact congrArg Subtype.val hpq
    have hh := ((ideal_norm_rpow_summable F (1 + δg) (by linarith)).comp_injective he).mul_left Mg
    convert hh using 1 <;> rfl
  have hn (a : ℂ) : ‖a‖ ≤ ‖a - 1‖ + 1 := by
    calc ‖a‖ = ‖(a - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖a - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = ‖a - 1‖ + 1 := by rw [norm_one]
  have hloc : ∀ (u : D.Row) (p : Coordinates), p ∈ OmegaStarMargin δ' →
      ∀ pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
      ‖CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2‖ ≤
        Real.exp (g pr) * (if (u.toFrequency.j pr).val ≠ 0 then
          1 + Bb * LocalFiniteSums.Q pr ^ (-δb) else 1) := by
    intro u p hp pr
    by_cases hj : (u.toFrequency.j pr).val = 0
    · have hj' : ¬ ((u.toFrequency.j pr).val ≠ 0) := not_not.mpr hj
      rw [if_neg hj', mul_one]
      have h1 := hg u pr hj p hp
      rw [show (-1 - δg) = -(1 + δg) by ring] at h1
      have h2 : ‖CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2 - 1‖ ≤ g pr := h1
      have h3 := hn (CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2)
      linarith [Real.add_one_le_exp (g pr)]
    · rw [if_pos hj]
      have h1 := hb u pr hj p hp
      have h3 := hn (CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2)
      have h4 : 1 ≤ Real.exp (g pr) := Real.one_le_exp_iff.mpr (hg0 pr)
      have h5 : 0 ≤ 1 + Bb * LocalFiniteSums.Q pr ^ (-δb) :=
        add_nonneg zero_le_one (mul_nonneg hBb.le (Real.rpow_nonneg (hQ pr).le _))
      calc ‖CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2‖
          ≤ 1 + Bb * LocalFiniteSums.Q pr ^ (-δb) := by linarith
        _ ≤ Real.exp (g pr) * (1 + Bb * LocalFiniteSums.Q pr ^ (-δb)) :=
          le_mul_of_one_le_left h5 h4
  have hfinite : ∀ (u : D.Row) (p : Coordinates), p ∈ OmegaStarMargin δ' →
      ∀ s : Finset (LocalFiniteSums.ExteriorPrime D.recipe.A),
      ‖∏ pr ∈ s, CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2‖ ≤
        (Real.exp (∑' pr, g pr) * K) * D.q u ^ ε := by
    intro u p hp s
    rw [q_eq_exteriorNorm D u]
    let b : Ideal (𝓞 F) → ℝ := fun I => 1 + Bb * idealNorm I ^ (-δb)
    have hb1 : ∀ I, 1 ≤ b I := by
      intro I
      have hp0 : 0 ≤ idealNorm I := by unfold idealNorm; positivity
      dsimp [b]
      nlinarith [Real.rpow_nonneg hp0 (-δb)]
    have hinj : Function.Injective
        (fun pr : LocalFiniteSums.ExteriorPrime D.recipe.A => pr.val.asIdeal) := by
      intro p q hpq
      exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective hpq)
    have ht : (s.filter (fun pr => (u.toFrequency.j pr).val ≠ 0)).image (fun pr => pr.val.asIdeal) ⊆
        idealPrimeSupport u.toFrequency.ideal.val := by
      intro I hI
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hI
      have hj := (Finset.mem_filter.mp hq).2
      simp only [CorrectionFactors.Frequency.j, idealPrimeExponent] at hj
      simpa only [idealPrimeSupport, Multiset.mem_toFinset] using
        Multiset.count_ne_zero.mp hj
    have hbad : (∏ pr ∈ s, if (u.toFrequency.j pr).val ≠ 0 then
        1 + Bb * LocalFiniteSums.Q pr ^ (-δb) else 1) ≤
        K * D.recipe.A.exteriorNorm u.toFrequency.ideal ^ ε := by
      calc (∏ pr ∈ s, if (u.toFrequency.j pr).val ≠ 0 then
            1 + Bb * LocalFiniteSums.Q pr ^ (-δb) else 1)
          = ∏ pr ∈ s.filter (fun pr => (u.toFrequency.j pr).val ≠ 0),
              (1 + Bb * LocalFiniteSums.Q pr ^ (-δb)) := (Finset.prod_filter _ _).symm
        _ = ∏ pr ∈ s.filter (fun pr => (u.toFrequency.j pr).val ≠ 0), b pr.val.asIdeal :=
          Finset.prod_congr rfl (fun pr _ => rfl)
        _ = ∏ I ∈ (s.filter (fun pr => (u.toFrequency.j pr).val ≠ 0)).image
              (fun pr => pr.val.asIdeal), b I :=
          (Finset.prod_image (fun p _ q _ h => hinj h)).symm
        _ ≤ ∏ I ∈ idealPrimeSupport u.toFrequency.ideal.val, b I := by
          apply Finset.prod_le_prod_of_subset_of_one_le₀ ht
          · intro I _; exact zero_le_one.trans (hb1 I)
          · intro I _ _; exact hb1 I
        _ ≤ K * D.recipe.A.exteriorNorm u.toFrequency.ideal ^ ε := hsmall u.toFrequency.ideal
    calc ‖∏ pr ∈ s, CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2‖
        ≤ ∏ pr ∈ s, ‖CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2‖ :=
          Finset.norm_prod_le _ _
      _ ≤ ∏ pr ∈ s, Real.exp (g pr) * (if (u.toFrequency.j pr).val ≠ 0 then
          1 + Bb * LocalFiniteSums.Q pr ^ (-δb) else 1) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun pr _ => hloc u p hp pr)
      _ = Real.exp (∑ pr ∈ s, g pr) * (∏ pr ∈ s, if (u.toFrequency.j pr).val ≠ 0 then
          1 + Bb * LocalFiniteSums.Q pr ^ (-δb) else 1) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      _ ≤ Real.exp (∑' pr, g pr) * (K * D.recipe.A.exteriorNorm u.toFrequency.ideal ^ ε) := by
        apply mul_le_mul
        · exact Real.exp_le_exp.mpr (hgs.sum_le_tsum s (fun pr _ => hg0 pr))
        · exact hbad
        · refine Finset.prod_nonneg (fun pr _ => ?_)
          split_ifs
          · exact add_nonneg zero_le_one
              (mul_nonneg hBb.le (Real.rpow_nonneg (hQ pr).le _))
          · exact zero_le_one
        · exact (Real.exp_pos _).le
      _ = _ := by ring
  refine ⟨Real.exp (∑' pr, g pr) * K, mul_pos (Real.exp_pos _) hK, ?_⟩
  intro u p hp hm
  apply le_of_tendsto' hm.hasProd.norm
  intro s
  simpa only [norm_prod] using hfinite u p hp s

theorem Hu_subpower (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : D.Row, ∀ p ∈ OmegaStarMargin δ,
      p ∈ HuDomain D u ∧ ‖Hu D u p.1 p.2.1 p.2.2‖ ≤ C * D.q u ^ ε := by
  obtain ⟨C, hC, h⟩ := subpower_core D δ ε hε
    (EulerGoodPrime.localFactor_sub_one_le D δ hδ) (EulerBadPrime.localFactor_sub_one_le D δ hδ)
  refine ⟨C, hC, fun u p hp => ?_⟩
  have hm : p ∈ HuDomain D u := (Hu_normal_convergence D u).1 (OmegaStarMargin_subset δ hδ hp)
  exact ⟨hm, h u p hp hm⟩

theorem Hu_subpower_of_subset (T : Set Coordinates) (δ : ℝ) (hδ : 0 < δ)
    (hT : T ⊆ OmegaStarMargin δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : D.Row, ∀ p ∈ T,
      p ∈ HuDomain D u ∧ ‖Hu D u p.1 p.2.1 p.2.2‖ ≤ C * D.q u ^ ε := by
  obtain ⟨C, hC, h⟩ := Hu_subpower D δ hδ ε hε
  exact ⟨C, hC, fun u p hp => h u p (hT hp)⟩

theorem Hu_subpower_paddedBoxes (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : D.Row, ∀ p ∈ paddedBoxes,
      p ∈ HuDomain D u ∧ ‖Hu D u p.1 p.2.1 p.2.2‖ ≤ C * D.q u ^ ε := by
  obtain ⟨δ, hδ, hsub⟩ := paddedBoxes_subset_OmegaStarMargin
  exact Hu_subpower_of_subset D paddedBoxes δ hδ hsub ε hε

theorem Hu_subpower_boxes (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : D.Row, ∀ p ∈ boxes,
      p ∈ HuDomain D u ∧ ‖Hu D u p.1 p.2.1 p.2.2‖ ≤ C * D.q u ^ ε := by
  obtain ⟨C, hC, h⟩ := Hu_subpower_paddedBoxes D ε hε
  exact ⟨C, hC, fun u p hp => h u p (boxes_subset_paddedBoxes hp)⟩

end

end DedekindZetaZeroFree.Quantitative.EulerSubpower

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.Poisson.FrequencyGoodPrimeBounds
section






namespace DedekindZetaZeroFree.Quantitative.RawEulerGood31

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.EulerDomain
open DedekindZetaZeroFree.Quantitative.EulerGoodPrime

variable {F : Type} [Field F] [NumberField F]

section Generic

variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

theorem goodFactor_sub_one_le_five_terms (δ' : ℝ) (hδ' : 0 < δ') :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (C : A.GeneralArithmeticContext σ η hS)
      (pr : LocalFiniteSums.ExteriorPrime A) (uu : A.R), ∀ p ∈ OmegaStarMargin δ',
        ‖CorrectionFactors.goodFactor C pr uu p.1 p.2.1 p.2.2 - 1‖ ≤
          C₀ * (LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re)) * LocalFiniteSums.Q pr ^ (-p.2.1.re) +
            LocalFiniteSums.Q pr ^ (-p.1.re) * LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re)) +
            LocalFiniteSums.Q pr ^ (-p.1.re) * LocalFiniteSums.Q pr ^ (-p.2.1.re) +
            LocalFiniteSums.Q pr * (LocalFiniteSums.Q pr ^ (-p.1.re) *
              LocalFiniteSums.Q pr ^ (-p.2.1.re) * LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re))) +
            LocalFiniteSums.Q pr ^ (4 - 6 * p.1.re - 6 * p.2.2.re)) := by
  have hρ : ((2 : ℝ) ^ δ')⁻¹ < 1 := inv_two_rpow_lt_one δ' hδ'
  have hρ0 : 0 < 1 - ((2 : ℝ) ^ δ')⁻¹ := by linarith
  refine ⟨6 / ((1 - ((2 : ℝ) ^ δ')⁻¹) * (1 - ((2 : ℝ) ^ δ')⁻¹)),
    div_pos (by norm_num) (mul_pos hρ0 hρ0), ?_⟩
  intro C pr uu p hp
  simp only [OmegaStarMargin, Set.mem_setOf_eq] at hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hp
  have hQ2 := Q_ge_two pr
  exact good_bound C pr uu p.1 p.2.1 p.2.2 _ hρ
      (rpow_le_two_inv δ' hδ' _ hQ2 _ (by linarith))
      (rpow_le_two_inv δ' hδ' _ hQ2 _ (by linarith))
      (rpow_le_two_inv δ' hδ' _ hQ2 _ (by linarith))
      (rpow_le_two_inv δ' hδ' _ hQ2 _ (by linarith))

theorem goodFactor_sub_one_le (δ' : ℝ) (hδ' : 0 < δ') :
    ∃ C : ℝ, 0 < C ∧ ∀ (C' : A.GeneralArithmeticContext σ η hS)
      (pr : LocalFiniteSums.ExteriorPrime A) (uu : A.R), ∀ p ∈ OmegaStarMargin δ',
        ‖CorrectionFactors.goodFactor C' pr uu p.1 p.2.1 p.2.2 - 1‖ ≤
          C * LocalFiniteSums.Q pr ^ (-1 - δ') := by
  obtain ⟨C0, hC0, hspec⟩ := goodFactor_sub_one_le_five_terms (A := A) (σ := σ) (η := η)
    (hS := hS) δ' hδ'
  refine ⟨5 * C0, by linarith, ?_⟩
  intro C' pr uu p hp
  have hQ2 := Q_ge_two pr
  have hQ0 := Q_pos pr
  have hQ1 : (1 : ℝ) ≤ LocalFiniteSums.Q pr := by linarith
  have hm : ∀ a : ℝ, a ≤ -1 - δ' →
      LocalFiniteSums.Q pr ^ a ≤ LocalFiniteSums.Q pr ^ (-1 - δ') :=
    fun a ha => Real.rpow_le_rpow_of_exponent_le hQ1 ha
  have hp' := hp
  simp only [OmegaStarMargin, Set.mem_setOf_eq] at hp'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hp'
  have T1 : LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re)) * LocalFiniteSums.Q pr ^ (-p.2.1.re) ≤
      LocalFiniteSums.Q pr ^ (-1 - δ') := by
    rw [← Real.rpow_add hQ0]; exact hm _ (by linarith)
  have T2 : LocalFiniteSums.Q pr ^ (-p.1.re) * LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re)) ≤
      LocalFiniteSums.Q pr ^ (-1 - δ') := by
    rw [← Real.rpow_add hQ0]; exact hm _ (by linarith)
  have T3 : LocalFiniteSums.Q pr ^ (-p.1.re) * LocalFiniteSums.Q pr ^ (-p.2.1.re) ≤
      LocalFiniteSums.Q pr ^ (-1 - δ') := by
    rw [← Real.rpow_add hQ0]; exact hm _ (by linarith)
  have e4 : LocalFiniteSums.Q pr * (LocalFiniteSums.Q pr ^ (-p.1.re) *
      LocalFiniteSums.Q pr ^ (-p.2.1.re) * LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re))) =
      LocalFiniteSums.Q pr ^ (1 + (-p.1.re + -p.2.1.re + -(6 * p.2.2.re))) := by
    rw [Real.rpow_add hQ0, Real.rpow_add hQ0, Real.rpow_add hQ0, Real.rpow_one]
  have T4 : LocalFiniteSums.Q pr * (LocalFiniteSums.Q pr ^ (-p.1.re) *
      LocalFiniteSums.Q pr ^ (-p.2.1.re) * LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re))) ≤
      LocalFiniteSums.Q pr ^ (-1 - δ') := by
    rw [e4]; exact hm _ (by linarith)
  have T5 : LocalFiniteSums.Q pr ^ (4 - 6 * p.1.re - 6 * p.2.2.re) ≤
      LocalFiniteSums.Q pr ^ (-1 - δ') := hm _ (by linarith)
  have hS5 : LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re)) * LocalFiniteSums.Q pr ^ (-p.2.1.re) +
      LocalFiniteSums.Q pr ^ (-p.1.re) * LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re)) +
      LocalFiniteSums.Q pr ^ (-p.1.re) * LocalFiniteSums.Q pr ^ (-p.2.1.re) +
      LocalFiniteSums.Q pr * (LocalFiniteSums.Q pr ^ (-p.1.re) *
        LocalFiniteSums.Q pr ^ (-p.2.1.re) * LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re))) +
      LocalFiniteSums.Q pr ^ (4 - 6 * p.1.re - 6 * p.2.2.re) ≤
      5 * LocalFiniteSums.Q pr ^ (-1 - δ') := by linarith
  calc _ ≤ _ := hspec C' pr uu p hp
    _ ≤ C0 * (5 * LocalFiniteSums.Q pr ^ (-1 - δ')) := mul_le_mul_of_nonneg_left hS5 hC0.le
    _ = 5 * C0 * LocalFiniteSums.Q pr ^ (-1 - δ') := by ring

end Generic

section Raw

variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

open AllRowEuler.InitialSeparation

theorem j_val_eq (U : RawFrequency D.recipe.A)
    (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) :
    (U.j pr).val = idealPrimeExponent pr.val.asIdeal U.ideal.val := rfl

theorem j_eq_zero_iff (U : RawFrequency D.recipe.A)
    (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) :
    (U.j pr).val = 0 ↔
      pr.val.asIdeal ∉ UniqueFactorizationMonoid.normalizedFactors U.ideal.val := by
  rw [j_val_eq D, idealPrimeExponent, Multiset.count_eq_zero]

theorem localCorrection_good_eq (U : RawFrequency D.recipe.A)
    (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) (hj : (U.j pr).val = 0)
    (ξ w z : ℂ) :
    AllRowEuler.InitialSeparation.localCorrection D.context U pr ξ w z =
      CorrectionFactors.goodFactor D.context pr U.u ξ w z := by
  unfold AllRowEuler.InitialSeparation.localCorrection
  rw [if_pos hj]

theorem localCorrection_good_sub_one_le (δ' : ℝ) (hδ' : 0 < δ') :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ (U : RawFrequency D.recipe.A) (pr : LocalFiniteSums.ExteriorPrime D.recipe.A),
        (↑(U.j pr) : ℕ) = (0 : ℕ) → ∀ p ∈ OmegaStarMargin δ',
          ‖AllRowEuler.InitialSeparation.localCorrection D.context U pr p.1 p.2.1 p.2.2 - 1‖ ≤
            C * LocalFiniteSums.Q pr ^ (-1 - δ) := by
  obtain ⟨C, hC, h⟩ := goodFactor_sub_one_le (A := D.recipe.A) (σ := D.recipe.σ)
    (η := D.recipe.target) (hS := D.recipe.traceBad) δ' hδ'
  refine ⟨C, δ', hC, hδ', ?_⟩
  intro U pr hj p hp
  rw [localCorrection_good_eq D U pr hj]
  exact h D.context pr U.u p hp

theorem localCorrection_good_differentiableOn (U : RawFrequency D.recipe.A)
    (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) (hj : (U.j pr).val = 0) :
    DifferentiableOn ℂ
      (fun p : Coordinates =>
        AllRowEuler.InitialSeparation.localCorrection D.context U pr p.1 p.2.1 p.2.2) OmegaStar := by
  refine (DedekindZetaZeroFree.Quantitative.EulerProductAux.goodFactor_differentiableOn_star D.context pr
    U.u).congr ?_
  intro p _
  exact localCorrection_good_eq D U pr hj _ _ _

end Raw

end

end DedekindZetaZeroFree.Quantitative.RawEulerGood31

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.FrequencyCount
section






namespace DedekindZetaZeroFree.Quantitative.RawFrequencyCount

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem freqOrbit_injective (R : PrincipalMellin.ActualRecipe S η) :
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

theorem freqOrbit_norm (R : PrincipalMellin.ActualRecipe S η) (u : Frequency R) :
    frequencyNorm R u =
      ProbeOrbitNormSum.orbitNorm R.A (ProbeOrbitNormSum.orbitMk R.A u.val) := by
  unfold frequencyNorm FiniteTransform.exteriorNorm ProbeOrbitNormSum.orbitNorm
  rw [ProbeOrbitNormSum.orbitIdeal_mk]
  change (Nat.card (R.A.R ⧸ Ideal.span {u.val.val}) : ℝ) =
    R.A.exteriorNorm (ProbeOrbitNormSum.principalExterior R.A u.val)
  rw [(ProbeOrbitNormSum.principalExterior_generates R.A u.val).2, R.A.exteriorResidue_card]
  rfl

theorem one_le_frequencyNorm (R : PrincipalMellin.ActualRecipe S η)
    (u : Frequency R) : 1 ≤ frequencyNorm R u := by
  rw [freqOrbit_norm R u]
  exact idealNorm_ge_one _
    (ProbeOrbitNormSum.orbitIdeal R.A (ProbeOrbitNormSum.orbitMk R.A u.val)).property.1

theorem frequency_count_le (R : PrincipalMellin.ActualRecipe S η) :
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

theorem frequency_count_lt (R : PrincipalMellin.ActualRecipe S η) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X →
      {u : Frequency R | frequencyNorm R u < X}.Finite ∧
      (Set.ncard {u : Frequency R | frequencyNorm R u < X} : ℝ) ≤ K * X := by
  obtain ⟨K, hK, h⟩ := frequency_count_le R
  refine ⟨K, hK, fun X hX => ?_⟩
  obtain ⟨hfin, hcard⟩ := h X hX
  have hsub : {u : Frequency R | frequencyNorm R u < X} ⊆
      {u : Frequency R | frequencyNorm R u ≤ X} :=
    fun _ hu => le_of_lt (Set.mem_setOf_eq.mp hu)
  exact ⟨hfin.subset hsub,
    (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)).trans hcard⟩

theorem frequency_dyad_count (R : PrincipalMellin.ActualRecipe S η) :
    ∃ K : ℝ, 0 < K ∧ ∀ U : ℝ, 1 ≤ U →
      {u : Frequency R | U ≤ frequencyNorm R u ∧ frequencyNorm R u < 2 * U}.Finite ∧
      (Set.ncard {u : Frequency R | U ≤ frequencyNorm R u ∧ frequencyNorm R u < 2 * U} : ℝ)
        ≤ K * U := by
  obtain ⟨K, hK, h⟩ := frequency_count_lt R
  refine ⟨2 * K, by positivity, fun U hU => ?_⟩
  obtain ⟨hfin, hcard⟩ := h (2 * U) (by linarith)
  have hsub : {u : Frequency R | U ≤ frequencyNorm R u ∧ frequencyNorm R u < 2 * U} ⊆
      {u : Frequency R | frequencyNorm R u < 2 * U} := fun _ hu => hu.2
  refine ⟨hfin.subset hsub, ?_⟩
  calc (Set.ncard {u : Frequency R | U ≤ frequencyNorm R u ∧ frequencyNorm R u < 2 * U} : ℝ)
      ≤ (Set.ncard {u : Frequency R | frequencyNorm R u < 2 * U} : ℝ) :=
        Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)
    _ ≤ K * (2 * U) := hcard
    _ = 2 * K * U := by ring

theorem frequency_dyad_count_nonprincipal (R : PrincipalMellin.ActualRecipe S η) :
    ∃ K : ℝ, 0 < K ∧ ∀ U : ℝ, 1 ≤ U →
      {u : Frequency R | u ≠ principalFrequency R ∧
        U ≤ frequencyNorm R u ∧ frequencyNorm R u < 2 * U}.Finite ∧
      (Set.ncard {u : Frequency R | u ≠ principalFrequency R ∧
        U ≤ frequencyNorm R u ∧ frequencyNorm R u < 2 * U} : ℝ) ≤ K * U := by
  obtain ⟨K, hK, h⟩ := frequency_dyad_count R
  refine ⟨K, hK, fun U hU => ?_⟩
  obtain ⟨hfin, hcard⟩ := h U hU
  have hsub : {u : Frequency R | u ≠ principalFrequency R ∧
        U ≤ frequencyNorm R u ∧ frequencyNorm R u < 2 * U} ⊆
      {u : Frequency R | U ≤ frequencyNorm R u ∧ frequencyNorm R u < 2 * U} :=
    fun _ hu => hu.2
  exact ⟨hfin.subset hsub, (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)).trans hcard⟩

theorem exists_dyad (R : PrincipalMellin.ActualRecipe S η) (u : Frequency R) :
    ∃ k : ℕ, (2 : ℝ) ^ k ≤ frequencyNorm R u ∧ frequencyNorm R u < 2 * (2 : ℝ) ^ k := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (one_le_frequencyNorm R u)
    (one_lt_two : (1 : ℝ) < 2)
  exact ⟨n, h1, by rw [pow_succ] at h2; linarith⟩

theorem principal_unique (R : PrincipalMellin.ActualRecipe S η) :
    {u : Frequency R | (u.val.val : R.A.R) = 1} = {principalFrequency R} := by
  ext u
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    apply Subtype.ext
    apply Subtype.ext
    exact h
  · rintro rfl
    rfl

theorem frequencyNorm_principal (R : PrincipalMellin.ActualRecipe S η) :
    frequencyNorm R (principalFrequency R) = 1 :=
  frequencyNorm_principalFrequency R

theorem fixedData_frequency_count_lt (D : FixedData S η) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X →
      {u : Frequency D.recipe | frequencyNorm D.recipe u < X}.Finite ∧
      (Set.ncard {u : Frequency D.recipe | frequencyNorm D.recipe u < X} : ℝ) ≤ K * X :=
  frequency_count_lt D.recipe

theorem fixedData_frequency_dyad_count (D : FixedData S η) :
    ∃ K : ℝ, 0 < K ∧ ∀ U : ℝ, 1 ≤ U →
      {u : Frequency D.recipe |
        U ≤ frequencyNorm D.recipe u ∧ frequencyNorm D.recipe u < 2 * U}.Finite ∧
      (Set.ncard {u : Frequency D.recipe |
        U ≤ frequencyNorm D.recipe u ∧ frequencyNorm D.recipe u < 2 * U} : ℝ) ≤ K * U :=
  frequency_dyad_count D.recipe

end

end DedekindZetaZeroFree.Quantitative.RawFrequencyCount

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.KernelNorm
section








namespace DedekindZetaZeroFree.Quantitative.RawKernelNorm

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

theorem norm_exp_sq (ξ z : ℂ) :
    ‖Complex.exp ((ξ + z - 1) ^ 2)‖ =
      Real.exp ((ξ.re + z.re - 1) ^ 2) * Real.exp (-(ξ.im + z.im) ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp only [pow_two, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.one_re,
    Complex.add_im, Complex.sub_im, Complex.one_im]
  ring

theorem norm_exp_sq_line (ξ : ℂ) (v s : ℝ) :
    ‖Complex.exp ((ξ + ((v : ℂ) + (s : ℂ) * Complex.I) - 1) ^ 2)‖ =
      Real.exp ((ξ.re + v - 1) ^ 2) * Real.exp (-(ξ.im + s) ^ 2) := by
  rw [norm_exp_sq]
  simp

theorem weightModulus_eq (ξ : ℂ) (v y : ℝ) (p : ℝ × ℝ) :
    WeightConvolution.weightModulus D ξ v y p =
      Real.exp ((ξ.re + v - 1) ^ 2) * Real.exp (-(ξ.im + p.1) ^ 2) *
        ‖D.M ((v : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
        ‖D.W1Hat ((y : ℂ) + (p.2 : ℂ) * Complex.I)‖ := by
  unfold WeightConvolution.weightModulus
  rw [norm_mul, norm_mul, norm_exp_sq_line]

theorem frequencyNorm_pos (u : Frequency D.recipe) : 0 < frequencyNorm D.recipe u :=
  lt_of_lt_of_le one_pos (RawFrequencyCount.one_le_frequencyNorm D.recipe u)

theorem norm_rawFactor (u : Frequency D.recipe) (ξ w z : ℂ) :
    ‖RawFixed.FixedData.rawFactor D u ξ w z‖ =
      ‖D.recipe.L (6 * z)‖ * ‖(RawFixed.FixedData.pkg D).plus u w‖ *
        ‖AllRowEuler.InitialSeparation.correctionProduct D.context
          (RawFixed.FixedData.rawFrequency D u) ξ w z‖ *
        ‖(RawFixed.FixedData.pkg D).minus u ξ‖⁻¹ := by
  unfold RawFixed.FixedData.rawFactor
  rw [norm_div, norm_mul, norm_mul, div_eq_mul_inv]

theorem norm_rawKernel (u : Frequency D.recipe) (ξ : ℂ) (v y : ℝ) (p : ℝ × ℝ) (Z : ℝ)
    (hZ : 0 < Z) :
    ‖RawFixed.FixedData.rawKernel D u ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I)
        ((v : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ =
      Z ^ (Scales.kernelExponent ξ.re y v) * frequencyNorm D.recipe u ^ (-v) *
        WeightConvolution.weightModulus D ξ v y p *
        ‖RawFixed.FixedData.rawFactor D u ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I)
          ((v : ℂ) + (p.1 : ℂ) * Complex.I)‖ := by
  have hqc : (0 : ℝ) < frequencyNorm D.recipe u := frequencyNorm_pos D u
  unfold RawFixed.FixedData.rawKernel
  have hre : ∀ A B C X E R : ℂ, A * B * C * X * E * R = A * E * (B * C * X) * R := by
    intro A B C X E R; ring
  have hkey : ∀ A E X R : ℂ, ‖A * E * X * R‖ = ‖A‖ * ‖E‖ * ‖X‖ * ‖R‖ := by
    intro A E X R; simp only [norm_mul]
  rw [hre, hkey]
  unfold WeightConvolution.weightModulus
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hZ, Complex.norm_cpow_eq_rpow_re_of_pos hqc]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im,
    Complex.natCast_re, Complex.natCast_im, Complex.ofReal_natCast]
  simp only [zero_mul, mul_zero, sub_zero, add_zero, zero_add, zero_sub]
  unfold Scales.kernelExponent
  try ring_nf

theorem norm_rawKernel_le (u : Frequency D.recipe) (ξ : ℂ) (v y : ℝ) (p : ℝ × ℝ) (Z : ℝ)
    (hZ : 0 < Z) (B : ℝ)
    (hB : ‖RawFixed.FixedData.rawFactor D u ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I)
          ((v : ℂ) + (p.1 : ℂ) * Complex.I)‖ ≤ B) :
    ‖RawFixed.FixedData.rawKernel D u ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I)
        ((v : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
      Z ^ (Scales.kernelExponent ξ.re y v) * WeightConvolution.weightModulus D ξ v y p *
        frequencyNorm D.recipe u ^ (-v) * B := by
  have hqc : (0 : ℝ) < frequencyNorm D.recipe u := frequencyNorm_pos D u
  rw [norm_rawKernel D u ξ v y p Z hZ]
  have h1 : 0 ≤ Z ^ (Scales.kernelExponent ξ.re y v) := (Real.rpow_pos_of_pos hZ _).le
  have h2 : 0 ≤ frequencyNorm D.recipe u ^ (-v) := (Real.rpow_pos_of_pos hqc _).le
  have h3 : 0 ≤ WeightConvolution.weightModulus D ξ v y p := norm_nonneg _
  calc _ = Z ^ (Scales.kernelExponent ξ.re y v) * WeightConvolution.weightModulus D ξ v y p *
        frequencyNorm D.recipe u ^ (-v) * ‖RawFixed.FixedData.rawFactor D u ξ _ _‖ := by ring
    _ ≤ _ := by gcongr

end

end DedekindZetaZeroFree.Quantitative.RawKernelNorm

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.DyadicRows
section







namespace DedekindZetaZeroFree.Quantitative.RawRowSumDefinitions31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def q (u : Frequency D.recipe) : ℝ := frequencyNorm D.recipe u

def dyadIndex (u : Frequency D.recipe) : ℕ := Nat.log 2 ⌊q D u⌋₊

theorem one_le_q (u : Frequency D.recipe) : (1 : ℝ) ≤ q D u :=
  RawFrequencyCount.one_le_frequencyNorm D.recipe u

theorem dyadIndex_spec (u : Frequency D.recipe) :
    (2 : ℝ) ^ dyadIndex D u ≤ q D u ∧ q D u < (2 : ℝ) ^ (dyadIndex D u + 1) := by
  have h1 := one_le_q D u
  have hn : ⌊q D u⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊q D u⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  constructor
  · have h := Nat.pow_log_le_self 2 hn
    have h2 : ((2 ^ Nat.log 2 ⌊q D u⌋₊ : ℕ) : ℝ) ≤ (⌊q D u⌋₊ : ℝ) := by exact_mod_cast h
    have h3 : (⌊q D u⌋₊ : ℝ) ≤ q D u := Nat.floor_le (by linarith)
    unfold dyadIndex
    push_cast at h2
    linarith
  · have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ⌊q D u⌋₊
    have h2 : ((⌊q D u⌋₊ : ℕ) : ℝ) < ((2 ^ (Nat.log 2 ⌊q D u⌋₊ + 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    have h3 : q D u < (⌊q D u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h4 : (⌊q D u⌋₊ : ℝ) + 1 ≤ ((2 ^ (Nat.log 2 ⌊q D u⌋₊ + 1) : ℕ) : ℝ) := by
      have : ⌊q D u⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊q D u⌋₊ + 1) := h
      exact_mod_cast this
    unfold dyadIndex
    push_cast at h4
    linarith

theorem dyadIndex_spec' (u : Frequency D.recipe) :
    (2 : ℝ) ^ dyadIndex D u ≤ q D u ∧ q D u < 2 * (2 : ℝ) ^ dyadIndex D u := by
  have h := dyadIndex_spec D u
  rw [pow_succ] at h
  exact ⟨h.1, by linarith [h.2]⟩

theorem dyadIndex_eq_of_bounds (u : Frequency D.recipe) (k : ℕ)
    (h1 : (2 : ℝ) ^ k ≤ q D u) (h2 : q D u < (2 : ℝ) ^ (k + 1)) : dyadIndex D u = k := by
  have a1 : 2 ^ k ≤ ⌊q D u⌋₊ := by
    apply Nat.le_floor
    exact_mod_cast h1
  have a2 : ⌊q D u⌋₊ < 2 ^ (k + 1) := by
    apply Nat.floor_lt (by linarith [one_le_q D u]) |>.mpr
    exact_mod_cast h2
  exact Nat.log_eq_of_pow_le_of_lt_pow a1 a2

theorem dyadIndex_unique (u : Frequency D.recipe) (k : ℕ) :
    dyadIndex D u = k ↔ (2 : ℝ) ^ k ≤ q D u ∧ q D u < (2 : ℝ) ^ (k + 1) := by
  constructor
  · rintro rfl
    exact dyadIndex_spec D u
  · exact fun h => dyadIndex_eq_of_bounds D u k h.1 h.2

def rawDyad (k : ℕ) : Set (Frequency D.recipe) := {u | dyadIndex D u = k}

theorem rawDyad_eq (k : ℕ) :
    rawDyad D k = {u : Frequency D.recipe | (2 : ℝ) ^ k ≤ frequencyNorm D.recipe u ∧
      frequencyNorm D.recipe u < 2 * (2 : ℝ) ^ k} := by
  ext u
  simp only [rawDyad, Set.mem_setOf_eq, dyadIndex_unique, pow_succ]
  change _ ≤ q D u ∧ q D u < _ ↔ _ ≤ q D u ∧ q D u < _
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by linarith⟩

theorem mem_rawDyad_self (u : Frequency D.recipe) : u ∈ rawDyad D (dyadIndex D u) := rfl

theorem rawDyad_disjoint {k l : ℕ} (h : k ≠ l) : Disjoint (rawDyad D k) (rawDyad D l) := by
  rw [Set.disjoint_left]
  intro u hk hl
  exact h (hk.symm.trans hl)

theorem iUnion_rawDyad : (⋃ k, rawDyad D k) = Set.univ := by
  ext u
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨_, mem_rawDyad_self D u⟩

theorem rawDyad_finite_card :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, (rawDyad D k).Finite ∧
      (Set.ncard (rawDyad D k) : ℝ) ≤ K * (2 : ℝ) ^ k := by
  obtain ⟨K, hK, h⟩ := RawFrequencyCount.frequency_dyad_count D.recipe
  refine ⟨K, hK, fun k => ?_⟩
  rw [rawDyad_eq]
  exact h _ (one_le_pow₀ (by norm_num))

theorem dyadIndex_principal : dyadIndex D (principalFrequency D.recipe) = 0 := by
  have h : q D (principalFrequency D.recipe) = 1 :=
    RawFrequencyCount.frequencyNorm_principal D.recipe
  unfold dyadIndex
  rw [h]
  simp

theorem rawDyad_zero_nonempty : (rawDyad D 0).Nonempty :=
  ⟨principalFrequency D.recipe, dyadIndex_principal D⟩

theorem q_principal : q D (principalFrequency D.recipe) = 1 :=
  RawFrequencyCount.frequencyNorm_principal D.recipe

theorem finite_q_le (B : ℝ) : {u : Frequency D.recipe | q D u ≤ B}.Finite := by
  obtain ⟨K, hK, h⟩ := RawFrequencyCount.frequency_count_lt D.recipe
  refine ((h (max 1 (B + 1)) (le_max_left _ _)).1).subset ?_
  intro u hu
  have : q D u ≤ B := hu
  change frequencyNorm D.recipe u < _
  exact lt_of_lt_of_le (by change q D u < B + 1; linarith) (le_max_right _ _)

def smallSet (Z : ℝ) : Set (Frequency D.recipe) :=
  {u | u ≠ principalFrequency D.recipe ∧ q D u ≤ Z ^ Scales.smallCutoffExponent}

def mediumSet (Z : ℝ) : Set (Frequency D.recipe) :=
  {u | u ≠ principalFrequency D.recipe ∧ Z ^ Scales.smallCutoffExponent < q D u ∧ q D u ≤ Z ^ Scales.largeCutoffExponent}

def largeSet (Z : ℝ) : Set (Frequency D.recipe) :=
  {u | u ≠ principalFrequency D.recipe ∧ Z ^ Scales.largeCutoffExponent < q D u}

theorem smallSet_finite (Z : ℝ) : (smallSet D Z).Finite :=
  (finite_q_le D (Z ^ Scales.smallCutoffExponent)).subset fun _ h => h.2

theorem mediumSet_finite (Z : ℝ) : (mediumSet D Z).Finite :=
  (finite_q_le D (Z ^ Scales.largeCutoffExponent)).subset fun _ h => h.2.2

theorem nonprincipal_cover (Z : ℝ) :
    {u : Frequency D.recipe | u ≠ principalFrequency D.recipe} =
      smallSet D Z ∪ mediumSet D Z ∪ largeSet D Z := by
  ext u
  simp only [Set.mem_setOf_eq, Set.mem_union, smallSet, mediumSet, largeSet]
  constructor
  · intro h
    by_cases h1 : q D u ≤ Z ^ Scales.smallCutoffExponent
    · exact Or.inl (Or.inl ⟨h, h1⟩)
    · by_cases h2 : q D u ≤ Z ^ Scales.largeCutoffExponent
      · exact Or.inl (Or.inr ⟨h, not_le.mp h1, h2⟩)
      · exact Or.inr ⟨h, not_le.mp h2⟩
  · rintro ((h | h) | h)
    · exact h.1
    · exact h.1
    · exact h.1

theorem small_medium_disjoint (Z : ℝ) : Disjoint (smallSet D Z) (mediumSet D Z) := by
  rw [Set.disjoint_left]
  intro u h1 h2
  exact absurd h1.2 (not_le.mpr h2.2.1)

theorem small_large_disjoint (Z : ℝ) (hZ : 1 ≤ Z) : Disjoint (smallSet D Z) (largeSet D Z) := by
  rw [Set.disjoint_left]
  intro u h1 h2
  have : Z ^ Scales.smallCutoffExponent ≤ Z ^ Scales.largeCutoffExponent :=
    Real.rpow_le_rpow_of_exponent_le hZ (by unfold Scales.smallCutoffExponent Scales.largeCutoffExponent; norm_num)
  linarith [h1.2, h2.2]

theorem medium_large_disjoint (Z : ℝ) : Disjoint (mediumSet D Z) (largeSet D Z) := by
  rw [Set.disjoint_left]
  intro u h1 h2
  exact absurd h1.2.2 (not_le.mpr h2.2)

theorem mem_small_iff (Z : ℝ) (u : Frequency D.recipe) :
    u ∈ smallSet D Z ↔ u ≠ principalFrequency D.recipe ∧ q D u ≤ Z ^ Scales.smallCutoffExponent := Iff.rfl

theorem mem_medium_iff (Z : ℝ) (u : Frequency D.recipe) :
    u ∈ mediumSet D Z ↔
      u ≠ principalFrequency D.recipe ∧ Z ^ Scales.smallCutoffExponent < q D u ∧ q D u ≤ Z ^ Scales.largeCutoffExponent := Iff.rfl

theorem mem_large_iff (Z : ℝ) (u : Frequency D.recipe) :
    u ∈ largeSet D Z ↔ u ≠ principalFrequency D.recipe ∧ Z ^ Scales.largeCutoffExponent < q D u := Iff.rfl

def exceptionalMedium (ρ Z : ℝ) : Set (Frequency D.recipe) :=
  {u | u ∈ mediumSet D Z ∧ u ∈ RawFixed.FixedData.rawExceptionalSet D ρ ((2 : ℝ) ^ dyadIndex D u)}

def goodMedium (ρ Z : ℝ) : Set (Frequency D.recipe) :=
  {u | u ∈ mediumSet D Z ∧ u ∉ RawFixed.FixedData.rawExceptionalSet D ρ ((2 : ℝ) ^ dyadIndex D u)}

theorem exceptionalMedium_subset (ρ Z : ℝ) : exceptionalMedium D ρ Z ⊆ mediumSet D Z :=
  fun _ h => h.1

theorem goodMedium_subset (ρ Z : ℝ) : goodMedium D ρ Z ⊆ mediumSet D Z :=
  fun _ h => h.1

theorem exceptional_good_disjoint (ρ Z : ℝ) :
    Disjoint (exceptionalMedium D ρ Z) (goodMedium D ρ Z) := by
  rw [Set.disjoint_left]
  intro u h1 h2
  exact h2.2 h1.2

theorem exceptional_good_union (ρ Z : ℝ) :
    exceptionalMedium D ρ Z ∪ goodMedium D ρ Z = mediumSet D Z := by
  ext u
  simp only [exceptionalMedium, goodMedium, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    by_cases h' : u ∈ RawFixed.FixedData.rawExceptionalSet D ρ ((2 : ℝ) ^ dyadIndex D u)
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩

theorem exceptionalMedium_finite (ρ Z : ℝ) : (exceptionalMedium D ρ Z).Finite :=
  (mediumSet_finite D Z).subset (exceptionalMedium_subset D ρ Z)

theorem goodMedium_finite (ρ Z : ℝ) : (goodMedium D ρ Z).Finite :=
  (mediumSet_finite D Z).subset (goodMedium_subset D ρ Z)

theorem exceptionalMedium_mem_dyad {ρ Z : ℝ} {u : Frequency D.recipe}
    (h : u ∈ exceptionalMedium D ρ Z) :
    u ∈ RawFixed.FixedData.rawExceptionalSet D ρ ((2 : ℝ) ^ dyadIndex D u) ∧
      u ∈ rawDyad D (dyadIndex D u) := ⟨h.2, rfl⟩

def dyadPiece (a b : ℝ) (k : ℕ) : Set (Frequency D.recipe) :=
  {u | u ≠ principalFrequency D.recipe ∧ a < q D u ∧ q D u ≤ b ∧ dyadIndex D u = k}

theorem dyadPiece_subset_rawDyad (a b : ℝ) (k : ℕ) : dyadPiece D a b k ⊆ rawDyad D k :=
  fun _ h => h.2.2.2

theorem dyadPiece_finite (a b : ℝ) (k : ℕ) : (dyadPiece D a b k).Finite :=
  (finite_q_le D b).subset fun _ h => h.2.2.1

theorem dyadPiece_card_le (a b : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ,
      (Set.ncard (dyadPiece D a b k) : ℝ) ≤ K * (2 : ℝ) ^ k := by
  obtain ⟨K, hK, h⟩ := rawDyad_finite_card D
  refine ⟨K, hK, fun k => le_trans ?_ (h k).2⟩
  exact Nat.cast_le.mpr (Set.ncard_le_ncard (dyadPiece_subset_rawDyad D a b k) (h k).1)

theorem dyadPiece_disjoint (a b : ℝ) {k l : ℕ} (h : k ≠ l) :
    Disjoint (dyadPiece D a b k) (dyadPiece D a b l) :=
  (rawDyad_disjoint D h).mono (dyadPiece_subset_rawDyad D a b k)
    (dyadPiece_subset_rawDyad D a b l)

theorem dyadPiece_empty_of_large (a b : ℝ) {k : ℕ} (hk : b < (2 : ℝ) ^ k) :
    dyadPiece D a b k = ∅ := by
  ext u
  simp only [dyadPiece, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, -, h2, h3⟩
  have := (dyadIndex_spec D u).1
  rw [h3] at this
  linarith

theorem iUnion_dyadPiece (a b : ℝ) :
    (⋃ k, dyadPiece D a b k) =
      {u : Frequency D.recipe | u ≠ principalFrequency D.recipe ∧ a < q D u ∧ q D u ≤ b} := by
  ext u
  simp only [Set.mem_iUnion, dyadPiece, Set.mem_setOf_eq]
  constructor
  · rintro ⟨k, h1, h2, h3, -⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨dyadIndex D u, h1, h2, h3, rfl⟩

theorem mediumSet_eq_iUnion (Z : ℝ) :
    mediumSet D Z = ⋃ k, dyadPiece D (Z ^ Scales.smallCutoffExponent) (Z ^ Scales.largeCutoffExponent) k := by
  rw [iUnion_dyadPiece]
  rfl

theorem smallSet_eq_iUnion (Z : ℝ) :
    smallSet D Z = ⋃ k, dyadPiece D 0 (Z ^ Scales.smallCutoffExponent) k := by
  rw [iUnion_dyadPiece]
  ext u
  simp only [smallSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linarith [one_le_q D u], h2⟩
  · rintro ⟨h1, -, h2⟩
    exact ⟨h1, h2⟩

end

end DedekindZetaZeroFree.Quantitative.RawRowSumDefinitions31

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Conductors.Poisson.LocalTypeCover
section






namespace DedekindZetaZeroFree.Quantitative.RawLocalTupleCover31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation
open DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads
open scoped Classical

section Copied

open DedekindZetaZeroFree.Detector IsDedekindDomain

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem frequency_denominator_full_local_tuples
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F),
      ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S)
    [IsPrincipalIdealRing (S.integer F)]
    (η : PrimitiveFrequencyCharacter F) (hηS : conductorSupportedOn F S η)
    (A : SArithmeticData F) (hAS : (A.Sf : Set (HeightOneSpectrum (𝓞 F))) = S) :
    ∃ L : Set (Detector.FixedSResidue.FullLocalCharacters A), L.Finite ∧
      (∀ σ ∈ L, Detector.FixedSResidue.HasFiniteOrder A σ) ∧
      ∀ (U : FrequencyRepresentatives F S)
        (K : KummerFrequencyFamily F ζ12 ι S U)
        (T : TwistedFrequencyFamily F ζ12 ι S U K η) (u : U.carrier),
        ∃ σ ∈ L, HasFixedFullSLocalTuple F A (T.denominator u) σ := by
  classical
  obtain ⟨P, Q, hfin, hlocal⟩ :=
    frequency_rows_finite_ramified_local_types F ζ12 hζ12 ι S hS hSix η hηS
  let index : {v // v ∈ A.Sf} → S := fun v => ⟨v.val, hAS ▸ v.property⟩
  let R := Set.univ.pi (fun v : {v // v ∈ A.Sf} => Q (index v))
  have hR : R.Finite := Set.Finite.pi (fun v => (hfin (index v)).2)
  let tuple : ((v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ →ₜ* ℂˣ) →
      Detector.FixedSResidue.FullLocalCharacters A :=
    fun δ => (fun _ => 1, fun v => (δ v).toMonoidHom)
  let L := (tuple '' R) ∩ {σ | Detector.FixedSResidue.HasFiniteOrder A σ}
  refine ⟨L, (hR.image tuple).inter_of_left _, fun σ hσ => hσ.2, ?_⟩
  intro U K T u
  choose δ hδmem hδlocal using fun v : {v // v ∈ A.Sf} =>
    (hlocal U K T u (index v)).2
  have hδR : δ ∈ R := by
    intro v hv
    exact hδmem v
  have hfiniteOrder : Detector.FixedSResidue.HasFiniteOrder A (tuple δ) := by
    let χ := T.denominator u
    let hc := primitive12_totallyComplex F ζ12 hζ12
    let k := Nat.card (ClassFieldTheory.RayClassGroup
      (RayClassBridge.narrowIdealModulus F χ.conductor χ.conductor_ne_zero))
    refine ⟨k, RayClassBridge.ideleClassCharacter_exponent_pos F χ.conductor
      χ.conductor_ne_zero, ?_, ?_⟩
    · intro w x
      simp [tuple]
    · intro v x
      have hcan : Conductor.Raw.IsFrequencyLocalComponent F χ v.val
          (Conductor.canonicalFrequencyLocalCharacter F hc χ v.val) :=
        Conductor.LocalTwistSteps.idelic_restriction_is_raw_local_component
          F hc χ v.val _ (by intro x; rfl)
      have heq := Conductor.LocalTwistSteps.raw_local_component_unique
        F χ v.val (δ v) _ (hδlocal v) hcan
      change δ v x ^ k = 1
      rw [heq]
      exact Conductor.canonicalFrequencyLocalCharacter_pow_card F hc χ v.val x
  refine ⟨tuple δ, ⟨⟨δ, hδR, rfl⟩, hfiniteOrder⟩, ?_, ?_⟩
  · intro w
    rfl
  · intro v
    exact ⟨δ v, rfl, hδlocal v⟩

end Copied

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem raw_local_tuple_cover (R : PrincipalMellin.ActualRecipe S η) :
    ∃ L : Set (Detector.FixedSResidue.FullLocalCharacters R.A), L.Finite ∧
      (∀ σ ∈ L, Detector.FixedSResidue.HasFiniteOrder R.A σ) ∧
      ∀ ω : Frequency R → Detector.PrimitiveFrequencyCharacter F,
        (∀ (u : Frequency R) (U : AllRowEuler.InitialSeparation.RawFrequency R.A),
          U.u = u.val.val → ∀ I : R.A.Exterior,
            AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target U I =
              Detector.deletedPrimitiveIdealCoefficient F (ω u)
                (RawHeckeRows.rawDeletionSet U) I.val) →
        ∀ u : Frequency R, ∃ σ ∈ L,
          Detector.HasFixedFullSLocalTuple F R.A (ω u) σ := by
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
  obtain ⟨L, hL, hOrder, hType⟩ :=
    frequency_denominator_full_local_tuples F R.A.zeta12 R.A.primitive_zeta12
      R.σ (R.A.Sf : Set _) R.A.Sf.finite_toSet hSix η0 hη0 R.A rfl
  obtain ⟨_, Ufam, _, hUfam⟩ := RawHeckeRows.actual_context_and_raw_frequencies R
  refine ⟨L, hL, hOrder, ?_⟩
  intro ω hω u
  have hEq : ω u = T.denominator (e u) :=
    MinusArithmetic.deleted_primitive_inducers_eq R.A
      (RawHeckeRows.rawDeletionSet (Ufam u))
      (RawDenominatorExistence.rawDeletionSet_finite R (Ufam u))
      (RawDenominatorExistence.Sf_subset_rawDeletionSet R (Ufam u))
      (ω u) (T.denominator (e u))
      (fun I => (hω u (Ufam u) (hUfam u) I).symm.trans (hT u (Ufam u) (hUfam u) I))
  rw [hEq]
  exact hType V K T (e u)

end

end DedekindZetaZeroFree.Quantitative.RawLocalTupleCover31

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Conductors.Poisson.DenominatorFamily
section









namespace DedekindZetaZeroFree.Quantitative.RawDenominatorFamily31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

structure DenominatorFamily (R : PrincipalMellin.ActualRecipe S η) where

  omega : Frequency R → Detector.PrimitiveFrequencyCharacter F

  distinct : ∀ u v : Frequency R,
    Detector.samePrimitiveFrequencyCharacter F (omega u) (omega v) → u = v

  conductor_bound : ∃ c : ℝ, 0 < c ∧ ∀ u : Frequency R,
    (Ideal.absNorm (omega u).conductor : ℝ) ≤ c * frequencyNorm R u

  raw_minus : ∀ (u : Frequency R) (U : AllRowEuler.InitialSeparation.RawFrequency R.A),
    U.u = u.val.val → ∀ I : R.A.Exterior,
      AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target U I =
        Detector.deletedPrimitiveIdealCoefficient F (omega u)
          (RawHeckeRows.rawDeletionSet U) I.val

variable (R : PrincipalMellin.ActualRecipe S η)

theorem exists_denominatorFamily : Nonempty (DenominatorFamily R) := by
  obtain ⟨ω, h1, h2, h3, h4⟩ := RawDenominatorExistence.raw_denominator_existence R
  exact ⟨⟨ω, h3, h4, h1⟩⟩

def denominatorFamily : DenominatorFamily R := (exists_denominatorFamily R).some

theorem eq_principalFrequency_iff (u : Frequency R) :
    u = principalFrequency R ↔ u.val.val = 1 := by
  constructor
  · rintro rfl
    rfl
  · intro h
    exact Subtype.ext (Subtype.ext h)

theorem frequency_count_lt :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      {u : Frequency R | frequencyNorm R u < X}.Finite ∧
      ((({u : Frequency R | frequencyNorm R u < X}).ncard : ℕ) : ℝ) ≤ C * X :=
  RawFrequencyCount.frequency_count_lt R

theorem frequency_dyad_count :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      {u : Frequency R | U ≤ frequencyNorm R u ∧ frequencyNorm R u < 2 * U}.Finite ∧
      ((({u : Frequency R | U ≤ frequencyNorm R u ∧ frequencyNorm R u < 2 * U}).ncard : ℕ) : ℝ)
        ≤ C * U :=
  RawFrequencyCount.frequency_dyad_count R

def dyadNonprincipal (U : ℝ) : Set (Frequency R) :=
  {u | u ≠ principalFrequency R ∧ U ≤ frequencyNorm R u ∧ frequencyNorm R u < 2 * U}

theorem denominator_conductor_le :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Frequency R,
      (Ideal.absNorm ((denominatorFamily R).omega u).conductor : ℝ) ≤ c * frequencyNorm R u :=
  (denominatorFamily R).conductor_bound

theorem denominator_local_tuples :
    ∃ L : Set (Detector.FixedSResidue.FullLocalCharacters R.A), L.Finite ∧
      (∀ σ ∈ L, Detector.FixedSResidue.HasFiniteOrder R.A σ) ∧
      ∀ u : Frequency R, ∃ σ ∈ L,
        Detector.HasFixedFullSLocalTuple F R.A ((denominatorFamily R).omega u) σ := by
  obtain ⟨L, hL, hord, hcov⟩ := RawLocalTupleCover31.raw_local_tuple_cover R
  exact ⟨L, hL, hord, hcov (denominatorFamily R).omega (denominatorFamily R).raw_minus⟩

theorem raw_conductor_sieve :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (U N : ℝ), 2 ≤ U → 2 ≤ N →
        ∀ (J : Finset (Frequency R)),
          (∀ u ∈ J, U ≤ frequencyNorm R u ∧ frequencyNorm R u < 2 * U) →
          ∀ (B : Finset (Ideal (𝓞 F))),
            (∀ I ∈ B, I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ N) →
            ∀ b : Ideal (𝓞 F) → ℂ,
              (∑ u ∈ J, ‖∑ I ∈ B, b I * ((denominatorFamily R).omega u).character I‖ ^ 2) ≤
                C * (N + U ^ 2) * (N * U) ^ ε * ∑ I ∈ B, ‖b I‖ ^ 2 := by
  intro ε hε
  obtain ⟨c, hc, hcond⟩ := denominator_conductor_le R
  obtain ⟨L, hL, hord, hcov⟩ := denominator_local_tuples R
  obtain ⟨C, hC, h⟩ :=
    AllIdealSieveTransfer31.all_ideal_sieve_transfer_frequency R c hc L hL hord ε hε
  refine ⟨C, hC, fun U N hU hN J hJ B hB b => ?_⟩
  exact h U N hU hN (denominatorFamily R).omega (denominatorFamily R).distinct hcond hcov J
    (fun u hu => (hJ u hu).2) B hB b

theorem raw_conductor_sieve_finsum :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (U N : ℝ), 2 ≤ U → 2 ≤ N →
        ∀ (J : Finset (Frequency R)),
          (∀ u ∈ J, U ≤ frequencyNorm R u ∧ frequencyNorm R u < 2 * U) →
          ∀ b : Ideal (𝓞 F) → ℂ,
            (∀ I, b I ≠ 0 → I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ N) →
              (∑ u ∈ J,
                ‖∑ᶠ I : Ideal (𝓞 F), b I * ((denominatorFamily R).omega u).character I‖ ^ 2) ≤
                C * (N + U ^ 2) * (N * U) ^ ε * ∑ᶠ I : Ideal (𝓞 F), ‖b I‖ ^ 2 := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := raw_conductor_sieve R ε hε
  refine ⟨C, hC, fun U N hU hN J hJ b hb => ?_⟩
  have hfin : {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ Ideal.absNorm I ≤ ⌊N⌋₊}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊N⌋₊).subset (fun I hI => hI.2)
  obtain ⟨B, hmem⟩ : ∃ B : Finset (Ideal (𝓞 F)),
      ∀ I, I ∈ B ↔ I ≠ ⊥ ∧ Ideal.absNorm I ≤ ⌊N⌋₊ :=
    ⟨hfin.toFinset, fun I => hfin.mem_toFinset⟩
  have hB : ∀ I ∈ B, I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ N := by
    intro I hI
    obtain ⟨h1, h2⟩ := (hmem I).1 hI
    refine ⟨h1, le_trans ?_ (Nat.floor_le (by linarith : (0 : ℝ) ≤ N))⟩
    exact Nat.cast_le.mpr h2
  have hsupp : ∀ I, b I ≠ 0 → I ∈ B := by
    intro I hI
    obtain ⟨h1, h2⟩ := hb I hI
    exact (hmem I).2 ⟨h1, Nat.le_floor h2⟩
  have hs1 : ∀ u : Frequency R,
      ∑ᶠ I : Ideal (𝓞 F), b I * ((denominatorFamily R).omega u).character I =
        ∑ I ∈ B, b I * ((denominatorFamily R).omega u).character I := by
    intro u
    apply finsum_eq_sum_of_support_subset
    intro I hI
    have h1 : b I * ((denominatorFamily R).omega u).character I ≠ 0 := hI
    exact Finset.mem_coe.mpr (hsupp I (left_ne_zero_of_mul h1))
  have hs2 : ∑ᶠ I : Ideal (𝓞 F), ‖b I‖ ^ 2 = ∑ I ∈ B, ‖b I‖ ^ 2 := by
    apply finsum_eq_sum_of_support_subset
    intro I hI
    have h1 : ‖b I‖ ^ 2 ≠ 0 := hI
    have h2 : b I ≠ 0 := fun h0 => h1 (by simp [h0])
    exact Finset.mem_coe.mpr (hsupp I h2)
  have hA : ∑ u ∈ J, ‖∑ᶠ I : Ideal (𝓞 F), b I * ((denominatorFamily R).omega u).character I‖ ^ 2
      = ∑ u ∈ J, ‖∑ I ∈ B, b I * ((denominatorFamily R).omega u).character I‖ ^ 2 :=
    Finset.sum_congr rfl (fun u _ => by rw [hs1 u])
  rw [hA, hs2]
  exact h U N hU hN J hJ B hB b

end

end DedekindZetaZeroFree.Quantitative.RawDenominatorFamily31

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Conductors.Poisson.DenominatorIdentification
section







namespace DedekindZetaZeroFree.Quantitative.RawDenominatorPackage31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation
open DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads
open DedekindZetaZeroFree.Quantitative.RawFixed
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

theorem primMinus_eq_denominator (u : Frequency D.recipe) :
    FixedData.primMinus D u = (RawDenominatorFamily31.denominatorFamily D.recipe).omega u := by
  have h := (RawDenominatorFamily31.denominatorFamily D.recipe).raw_minus u
    (FixedData.rawFrequency D u) (FixedData.rawFrequency_u D u)
  exact MinusArithmetic.deleted_primitive_inducers_eq D.recipe.A
    (RawHeckeRows.rawDeletionSet (FixedData.rawFrequency D u))
    (RawDenominatorExistence.rawDeletionSet_finite D.recipe (FixedData.rawFrequency D u))
    (RawDenominatorExistence.Sf_subset_rawDeletionSet D.recipe (FixedData.rawFrequency D u))
    _ _ (fun I => ((FixedData.pkg D).minus_mask u I).symm.trans (h I))

theorem primMinus_same (u : Frequency D.recipe) :
    Detector.samePrimitiveFrequencyCharacter F (FixedData.primMinus D u)
      ((RawDenominatorFamily31.denominatorFamily D.recipe).omega u) := by
  rw [primMinus_eq_denominator D u]
  intro n
  rfl

theorem primMinus_distinct (u v : Frequency D.recipe)
    (h : Detector.samePrimitiveFrequencyCharacter F (FixedData.primMinus D u)
      (FixedData.primMinus D v)) : u = v := by
  rw [primMinus_eq_denominator D u, primMinus_eq_denominator D v] at h
  exact (RawDenominatorFamily31.denominatorFamily D.recipe).distinct u v h

theorem primMinus_character_eq (u : Frequency D.recipe) (I : Ideal (𝓞 F)) :
    (FixedData.primMinus D u).character I =
      ((RawDenominatorFamily31.denominatorFamily D.recipe).omega u).character I := by
  rw [primMinus_eq_denominator D u]

theorem minus_conductor_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Frequency D.recipe,
      (Ideal.absNorm (FixedData.primMinus D u).conductor : ℝ) ≤
        c * frequencyNorm D.recipe u := by
  obtain ⟨c, hc, h⟩ := RawDenominatorFamily31.denominator_conductor_le D.recipe
  refine ⟨c, hc, fun u => ?_⟩
  rw [primMinus_eq_denominator D u]
  exact h u

theorem minus_local_tuples :
    ∃ L : Set (Detector.FixedSResidue.FullLocalCharacters D.recipe.A), L.Finite ∧
      (∀ σ ∈ L, Detector.FixedSResidue.HasFiniteOrder D.recipe.A σ) ∧
      ∀ u : Frequency D.recipe, ∃ σ ∈ L,
        Detector.HasFixedFullSLocalTuple F D.recipe.A (FixedData.primMinus D u) σ := by
  obtain ⟨L, hL, hord, hcov⟩ := RawDenominatorFamily31.denominator_local_tuples D.recipe
  refine ⟨L, hL, hord, fun u => ?_⟩
  rw [primMinus_eq_denominator D u]
  exact hcov u

theorem minus_conductor_sieve :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (U N : ℝ), 2 ≤ U → 2 ≤ N →
        ∀ (J : Finset (Frequency D.recipe)),
          (∀ u ∈ J, U ≤ frequencyNorm D.recipe u ∧ frequencyNorm D.recipe u < 2 * U) →
          ∀ (B : Finset (Ideal (𝓞 F))),
            (∀ I ∈ B, I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ N) →
            ∀ b : Ideal (𝓞 F) → ℂ,
              (∑ u ∈ J, ‖∑ I ∈ B, b I * (FixedData.primMinus D u).character I‖ ^ 2) ≤
                C * (N + U ^ 2) * (N * U) ^ ε * ∑ I ∈ B, ‖b I‖ ^ 2 := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := RawDenominatorFamily31.raw_conductor_sieve D.recipe ε hε
  refine ⟨C, hC, fun U N hU hN J hJ B hB b => ?_⟩
  simp only [primMinus_character_eq D]
  exact h U N hU hN J hJ B hB b

theorem minus_conductor_sieve_finsum :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (U N : ℝ), 2 ≤ U → 2 ≤ N →
        ∀ (J : Finset (Frequency D.recipe)),
          (∀ u ∈ J, U ≤ frequencyNorm D.recipe u ∧ frequencyNorm D.recipe u < 2 * U) →
          ∀ b : Ideal (𝓞 F) → ℂ,
            (∀ I, b I ≠ 0 → I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ N) →
              (∑ u ∈ J,
                ‖∑ᶠ I : Ideal (𝓞 F), b I * (FixedData.primMinus D u).character I‖ ^ 2) ≤
                C * (N + U ^ 2) * (N * U) ^ ε * ∑ᶠ I : Ideal (𝓞 F), ‖b I‖ ^ 2 := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := RawDenominatorFamily31.raw_conductor_sieve_finsum D.recipe ε hε
  refine ⟨C, hC, fun U N hU hN J hJ b hb => ?_⟩
  simp only [primMinus_character_eq D]
  exact h U N hU hN J hJ b hb

end

end DedekindZetaZeroFree.Quantitative.RawDenominatorPackage31

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Conductors.Poisson.FrequencyMaximalSieve
section






namespace DedekindZetaZeroFree.Quantitative.RawDetectorMaximal31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def rowMaximalSum (U N T : ℝ) (b : Ideal (𝓞 F) → ℂ) : ℝ :=
  ∑ᶠ u : Frequency D.recipe,
    if u ≠ principalFrequency D.recipe ∧ U ≤ frequencyNorm D.recipe u ∧
        frequencyNorm D.recipe u < 2 * U then
      detectorHeightPrefixMaximum F b (fun J => (FixedData.primMinus D u).character J) N T
    else 0

private theorem finite_ideals_absNorm_le (F : Type) [Field F] [NumberField F] (M : ℝ) :
    {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ M}.Finite := by
  refine (Ideal.finite_setOfPred_absNorm_le ⌊M⌋₊).subset ?_
  rintro I ⟨-, hI⟩
  exact Nat.le_floor hI

theorem detectorHeightPrefixMaximum_nonneg' (b ω : Ideal (𝓞 F) → ℂ) (N T : ℝ) :
    0 ≤ detectorHeightPrefixMaximum F b ω N T := by
  unfold detectorHeightPrefixMaximum
  apply Real.sSup_nonneg
  rintro v ⟨t, -, rfl⟩
  unfold detectorPrefixMaximum
  apply Real.sSup_nonneg
  rintro w ⟨y, -, rfl⟩
  positivity

theorem detector_maximal_sieve :
    ∃ Clog : ℝ, 0 ≤ Clog ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (U N T : ℝ) (b : Ideal (𝓞 F) → ℂ), 2 ≤ U → 2 ≤ N → 1 ≤ T →
        detectorDyadicSupport F b N →
        rowMaximalSum D U N T b ≤
          C * (T + 1) * (N + U ^ 2) * (N * U) ^ ε * Real.log (2 * N) ^ Clog *
            detectorDyadicCoefficientMass F b N := by
  refine ⟨0, le_rfl, fun ε hε => ?_⟩
  obtain ⟨C₀, hC₀, hact⟩ :=
    RawDenominatorPackage31.minus_conductor_sieve_finsum D (ε / 2) (by linarith)
  obtain ⟨C, hC, hgen⟩ := DedekindZetaZeroFree.detector_maximal_sieve F ε C₀ hε hC₀
  refine ⟨C, hC, ?_⟩
  intro U N T b hU hN hT hsupp
  rw [Real.rpow_zero, mul_one]
  have hN0 : 0 ≤ N := by linarith
  have hT0 : (0 : ℝ) ≤ T + 1 := by linarith
  have hK : 0 ≤ C * (T + 1) * (N + U ^ 2) * (N * U) ^ ε *
      detectorDyadicCoefficientMass F b N :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le hT0) (add_nonneg hN0 (sq_nonneg U)))
      (Real.rpow_nonneg (mul_nonneg hN0 (by linarith)) ε))
      (detectorDyadicCoefficientMass_nonneg F b N)
  have hSieve : ∀ J : Finset (Frequency D.recipe),
      (∀ u ∈ J, U ≤ frequencyNorm D.recipe u ∧ frequencyNorm D.recipe u < 2 * U) →
      ∀ (M : ℝ) (c : Ideal (𝓞 F) → ℂ), 2 ≤ M →
        (∀ I, ¬ (I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ M) → c I = 0) →
        (∑ u : {x // x ∈ J}, ‖∑ᶠ I : Ideal (𝓞 F),
            if I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ M then
              c I * (FixedData.primMinus D u.1).character I else 0‖ ^ 2) ≤
          C₀ * (M + U ^ 2) * (M * U) ^ (ε / 2) *
            (∑ᶠ I : Ideal (𝓞 F), if I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ M then ‖c I‖ ^ 2 else 0) := by
    intro J hJ M c hM _hc
    set c' : Ideal (𝓞 F) → ℂ :=
      fun I => if I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ M then c I else 0 with hc'
    have e1 : ∀ u : Frequency D.recipe,
        (∑ᶠ I : Ideal (𝓞 F), if I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ M then
            c I * (FixedData.primMinus D u).character I else 0) =
          ∑ᶠ I : Ideal (𝓞 F), c' I * (FixedData.primMinus D u).character I := by
      intro u
      refine finsum_congr fun I => ?_
      simp only [hc']
      split_ifs <;> simp
    have e2 : (∑ᶠ I : Ideal (𝓞 F), if I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ M then ‖c I‖ ^ 2 else 0) =
        ∑ᶠ I : Ideal (𝓞 F), ‖c' I‖ ^ 2 := by
      refine finsum_congr fun I => ?_
      simp only [hc']
      split_ifs <;> simp
    have hb' : ∀ I, c' I ≠ 0 → I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ M := by
      intro I hI
      by_contra h
      apply hI
      simp only [hc']
      rw [if_neg h]
    calc (∑ u : {x // x ∈ J}, ‖∑ᶠ I : Ideal (𝓞 F),
            if I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ M then
              c I * (FixedData.primMinus D u.1).character I else 0‖ ^ 2)
        = ∑ u : {x // x ∈ J}, ‖∑ᶠ I : Ideal (𝓞 F),
            c' I * (FixedData.primMinus D u.1).character I‖ ^ 2 :=
          Finset.sum_congr rfl (fun u _ => by rw [e1 u.1])
      _ = ∑ u ∈ J, ‖∑ᶠ I : Ideal (𝓞 F), c' I * (FixedData.primMinus D u).character I‖ ^ 2 :=
          Finset.sum_coe_sort J
            (fun u => ‖∑ᶠ I : Ideal (𝓞 F), c' I * (FixedData.primMinus D u).character I‖ ^ 2)
      _ ≤ C₀ * (M + U ^ 2) * (M * U) ^ (ε / 2) * ∑ᶠ I : Ideal (𝓞 F), ‖c' I‖ ^ 2 :=
          hact U M hU hM J hJ c' hb'
      _ = _ := by rw [e2]
  have hJsum : ∀ J : Finset (Frequency D.recipe),
      (∀ u ∈ J, u ≠ principalFrequency D.recipe ∧ U ≤ frequencyNorm D.recipe u ∧
        frequencyNorm D.recipe u < 2 * U) →
      ∑ u ∈ J, (if u ≠ principalFrequency D.recipe ∧ U ≤ frequencyNorm D.recipe u ∧
          frequencyNorm D.recipe u < 2 * U then
        detectorHeightPrefixMaximum F b (fun I => (FixedData.primMinus D u).character I) N T
        else 0) ≤
        C * (T + 1) * (N + U ^ 2) * (N * U) ^ ε * detectorDyadicCoefficientMass F b N := by
    intro J hJ
    have hc : ∀ u ∈ J, (if u ≠ principalFrequency D.recipe ∧ U ≤ frequencyNorm D.recipe u ∧
          frequencyNorm D.recipe u < 2 * U then
        detectorHeightPrefixMaximum F b (fun I => (FixedData.primMinus D u).character I) N T
        else 0) =
        detectorHeightPrefixMaximum F b (fun I => (FixedData.primMinus D u).character I) N T := by
      intro u hu
      rw [if_pos (hJ u hu)]
    rw [Finset.sum_congr rfl hc, ← Finset.sum_coe_sort J]
    exact hgen {x // x ∈ J} (fun u => fun I => (FixedData.primMinus D u.1).character I)
      U N T b hU hN hT (hSieve J (fun u hu => (hJ u hu).2)) hsupp
  unfold rowMaximalSum
  by_cases hfin : (Function.support fun u : Frequency D.recipe =>
      if u ≠ principalFrequency D.recipe ∧ U ≤ frequencyNorm D.recipe u ∧
          frequencyNorm D.recipe u < 2 * U then
        detectorHeightPrefixMaximum F b (fun I => (FixedData.primMinus D u).character I) N T
      else 0).Finite
  · have hsub : Function.support (fun u : Frequency D.recipe =>
        if u ≠ principalFrequency D.recipe ∧ U ≤ frequencyNorm D.recipe u ∧
            frequencyNorm D.recipe u < 2 * U then
          detectorHeightPrefixMaximum F b (fun I => (FixedData.primMinus D u).character I) N T
        else 0) ⊆ ↑hfin.toFinset :=
      fun u hu => Finset.mem_coe.2 ((Set.Finite.mem_toFinset hfin).2 hu)
    rw [finsum_eq_sum_of_support_subset _ hsub]
    refine hJsum _ (fun u hu => ?_)
    have h1 := (Set.Finite.mem_toFinset hfin).1 hu
    by_contra hn
    exact h1 (if_neg hn)
  · rw [finsum_of_infinite_support hfin]
    exact hK

theorem card_dyad_le_rowMaximalSum (U N T δ : ℝ) (b : Ideal (𝓞 F) → ℂ) (hU : 1 ≤ U)
    (hδ : 0 ≤ δ) (s : Set (Frequency D.recipe))
    (hs : ∀ u ∈ s, u ≠ principalFrequency D.recipe ∧ U ≤ frequencyNorm D.recipe u ∧
      frequencyNorm D.recipe u < 2 * U ∧
      δ ≤ detectorHeightPrefixMaximum F b (fun J => (FixedData.primMinus D u).character J) N T) :
    s.Finite ∧ (s.ncard : ℝ) * δ ≤ rowMaximalSum D U N T b := by
  obtain ⟨K, hK, hcount⟩ := RawFrequencyCount.frequency_dyad_count_nonprincipal D.recipe
  obtain ⟨hfin, -⟩ := hcount U hU
  have hsub : s ⊆ {u : Frequency D.recipe | u ≠ principalFrequency D.recipe ∧
      U ≤ frequencyNorm D.recipe u ∧ frequencyNorm D.recipe u < 2 * U} :=
    fun u hu => ⟨(hs u hu).1, (hs u hu).2.1, (hs u hu).2.2.1⟩
  have hsfin : s.Finite := hfin.subset hsub
  refine ⟨hsfin, ?_⟩
  have hsupp : Function.support (fun u : Frequency D.recipe =>
      if u ≠ principalFrequency D.recipe ∧ U ≤ frequencyNorm D.recipe u ∧
          frequencyNorm D.recipe u < 2 * U then
        detectorHeightPrefixMaximum F b (fun I => (FixedData.primMinus D u).character I) N T
      else 0) ⊆ ↑hfin.toFinset := by
    intro u hu
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra h
    exact hu (if_neg h)
  unfold rowMaximalSum
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  calc (s.ncard : ℝ) * δ = ∑ _u ∈ hsfin.toFinset, δ := by
        rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card s hsfin]
    _ ≤ ∑ u ∈ hsfin.toFinset,
        (if u ≠ principalFrequency D.recipe ∧ U ≤ frequencyNorm D.recipe u ∧
            frequencyNorm D.recipe u < 2 * U then
          detectorHeightPrefixMaximum F b (fun I => (FixedData.primMinus D u).character I) N T
        else 0) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hu' : u ∈ s := (Set.Finite.mem_toFinset hsfin).1 hu
        obtain ⟨h1, h2, h3, h4⟩ := hs u hu'
        rw [if_pos ⟨h1, h2, h3⟩]
        exact h4
    _ ≤ ∑ u ∈ hfin.toFinset,
        (if u ≠ principalFrequency D.recipe ∧ U ≤ frequencyNorm D.recipe u ∧
            frequencyNorm D.recipe u < 2 * U then
          detectorHeightPrefixMaximum F b (fun I => (FixedData.primMinus D u).character I) N T
        else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => ?_)
        · intro u hu
          rw [Set.Finite.mem_toFinset] at hu ⊢
          exact hsub hu
        · split_ifs
          · exact detectorHeightPrefixMaximum_nonneg' b _ N T
          · exact le_rfl

end

end DedekindZetaZeroFree.Quantitative.RawDetectorMaximal31

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.Poisson.Coefficients
section






namespace DedekindZetaZeroFree.Quantitative.DetectorCoefficients

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.DetectorDef
open scoped Classical

variable (F : Type) [Field F] [NumberField F]

private theorem a_eq_trunc (U V : ℝ) (n : Ideal (𝓞 F)) (hpos : 0 < Ideal.absNorm n)
    (hU : (Ideal.absNorm n : ℝ) ≤ U ^ qExp) (hV : (Ideal.absNorm n : ℝ) ≤ V ^ (2 : ℕ)) :
    a F U n = Detector.truncatedIdealMoebius F V n := by
  unfold a Detector.truncatedIdealMoebius
  apply finsum_congr
  intro d
  by_cases h : d ≠ ⊥ ∧ d ∣ n
  · have hle : (Ideal.absNorm d : ℝ) ≤ (Ideal.absNorm n : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hpos (map_dvd Ideal.absNorm h.2)
    rw [if_pos ⟨h.1, h.2, hle.trans hU⟩, if_pos ⟨h.1, h.2, hle.trans hV⟩]
  · rw [if_neg (fun x => h ⟨x.1, x.2.1⟩), if_neg (fun x => h ⟨x.1, x.2.1⟩)]

theorem a_one (U : ℝ) (hU : 2 ≤ U) : a F U 1 = 1 := by
  have hpow : (1 : ℝ) ≤ U ^ qExp := Real.one_le_rpow (by linarith) (by unfold qExp; norm_num)
  rw [a_eq_trunc F U 2 1 (by simp) (by simp [hpow]) (by norm_num)]
  rw [Ideal.one_eq_top]
  exact Detector.truncatedIdealMoebius_top F 2 (le_refl _)

theorem a_eq_zero (U : ℝ) (hU : 2 ≤ U) (n : Ideal (𝓞 F))
    (hn1 : (1 : ℝ) < (Ideal.absNorm n : ℝ))
    (hn : (Ideal.absNorm n : ℝ) ≤ U ^ qExp) : a F U n = 0 := by
  have hpos : 0 < Ideal.absNorm n := by
    have : (0 : ℝ) < Ideal.absNorm n := by linarith
    exact_mod_cast this
  have hn0 : n ≠ ⊥ := by
    rintro rfl
    simp at hpos
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = max 2 (Ideal.absNorm n : ℝ) := ⟨_, rfl⟩
  have hV2 : 2 ≤ V := by rw [hVdef]; exact le_max_left _ _
  have hVn : (Ideal.absNorm n : ℝ) ≤ V := by rw [hVdef]; exact le_max_right _ _
  have hNV : (Ideal.absNorm n : ℝ) ≤ V ^ (2 : ℕ) := by nlinarith [hVn, hV2]
  rw [a_eq_trunc F U V n hpos hn hNV]
  exact Detector.truncatedIdealMoebius_eq_zero F V hV2 n hn0 hn1 hNV

private theorem abs_a_le_count (U : ℝ) (n : Ideal (𝓞 F)) (hn : n ≠ ⊥) :
    |a F U n| ≤ (Detector.idealDivisorCount F n : ℝ) := by
  classical
  let D := (Detector.ideal_divisors_finite F n hn).toFinset
  have hD (d : Ideal (𝓞 F)) : d ∈ D ↔ d ≠ ⊥ ∧ d ∣ n := Set.Finite.mem_toFinset _
  have hsupport : Function.support (fun d : Ideal (𝓞 F) =>
      if d ≠ ⊥ ∧ d ∣ n ∧ (Ideal.absNorm d : ℝ) ≤ U ^ qExp then
        (Detector.idealMoebius F d : ℝ) else 0) ⊆ D := by
    intro d hd
    apply (hD d).mpr
    by_contra hd'
    simp only [Function.mem_support] at hd
    exact hd (if_neg (fun h => hd' ⟨h.1, h.2.1⟩))
  unfold a
  rw [finsum_eq_sum_of_support_subset _ hsupport]
  calc _ ≤ ∑ d ∈ D, |(if d ≠ ⊥ ∧ d ∣ n ∧ (Ideal.absNorm d : ℝ) ≤ U ^ qExp then
        (Detector.idealMoebius F d : ℝ) else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ D, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      split_ifs
      · unfold Detector.idealMoebius UniqueFactorizationMonoid.moebius
        split_ifs <;> simp [Int.cast_pow, abs_pow]
      · simp
    _ = (Detector.idealDivisorCount F n : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      exact (Set.ncard_eq_toFinset_card _ (Detector.ideal_divisors_finite F n hn)).symm

theorem abs_a_le (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : ℝ), 2 ≤ U → ∀ n : Ideal (𝓞 F), n ≠ ⊥ →
      |a F U n| ≤ C * (Ideal.absNorm n : ℝ) ^ η := by
  obtain ⟨C, hC, hbound⟩ := Detector.ideal_divisor_bound F η hη
  exact ⟨C, hC, fun U _ n hn => (abs_a_le_count F U n hn).trans (hbound n hn)⟩

theorem energy_le (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : ℝ), 2 ≤ U → ∀ N : ℝ, 2 ≤ N →
      ∑ᶠ n : Ideal (𝓞 F),
        (if N < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ 2 * N then
          |a F U n| ^ 2 * (Ideal.absNorm n : ℝ) ^ (-2 * σ₀) else 0) ≤
        C * N ^ (1 - 2 * σ₀ + η) := by
  obtain ⟨C₁, hC₁, hA⟩ := abs_a_le F (η / 2) (by linarith)
  obtain ⟨C₂, hC₂1, hCnt, -⟩ := LargeSieve.exists_ideal_count_bound_finset F
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = η - 2 * σ₀ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (2 : ℝ) ^ |t| := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; positivity
  have hK1 : 1 ≤ K := by rw [hK]; exact Real.one_le_rpow (by norm_num) (abs_nonneg _)
  refine ⟨2 * C₁ ^ 2 * C₂ * K, by positivity, ?_⟩
  intro U hU N hN
  have hNpos : 0 < N := by linarith
  have hMpos : 0 ≤ C₁ ^ 2 * K * N ^ t := by
    have := Real.rpow_nonneg hNpos.le t
    positivity
  have hsupp : Function.support (fun n : Ideal (𝓞 F) =>
      if N < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ 2 * N then
        |a F U n| ^ 2 * (Ideal.absNorm n : ℝ) ^ (-2 * σ₀) else 0)
      ⊆ ↑(LargeSieve.boundedNormIdeals F (2 * N)) := by
    intro n hn
    simp only [Function.mem_support] at hn
    have hc : N < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ 2 * N := by
      by_contra hc
      exact hn (if_neg hc)
    rw [Finset.mem_coe, LargeSieve.mem_boundedNormIdeals]
    exact hc.2
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hterm : ∀ n ∈ LargeSieve.boundedNormIdeals F (2 * N),
      (if N < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ 2 * N then
        |a F U n| ^ 2 * (Ideal.absNorm n : ℝ) ^ (-2 * σ₀) else 0) ≤ C₁ ^ 2 * K * N ^ t := by
    intro n _
    split_ifs with hc
    · have h0 : (Ideal.absNorm (⊥ : Ideal (𝓞 F)) : ℝ) = 0 := by simp
      have hn0 : n ≠ ⊥ := by
        rintro rfl
        linarith [hc.1, h0]
      have hNn : (0 : ℝ) < Ideal.absNorm n := by linarith [hc.1]
      have hsq : |a F U n| ^ 2 ≤ (C₁ * (Ideal.absNorm n : ℝ) ^ (η / 2)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hA U hU n hn0) 2
      have hpow : ((Ideal.absNorm n : ℝ) ^ (η / 2)) ^ 2 = (Ideal.absNorm n : ℝ) ^ η := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNn.le]; norm_num
      have hcomb : (Ideal.absNorm n : ℝ) ^ η * (Ideal.absNorm n : ℝ) ^ (-2 * σ₀)
          = (Ideal.absNorm n : ℝ) ^ t := by
        rw [← Real.rpow_add hNn, ht]
        congr 1
        ring
      have hr : (Ideal.absNorm n : ℝ) ^ t ≤ K * N ^ t := by
        rcases le_total t 0 with ht0 | ht0
        · have h1 : (Ideal.absNorm n : ℝ) ^ t ≤ N ^ t :=
            Real.rpow_le_rpow_of_nonpos hNpos hc.1.le ht0
          have h2 : (1 : ℝ) ≤ K := hK1
          calc (Ideal.absNorm n : ℝ) ^ t ≤ N ^ t := h1
            _ ≤ K * N ^ t := le_mul_of_one_le_left (Real.rpow_nonneg hNpos.le t) h2
        · have h1 : (Ideal.absNorm n : ℝ) ^ t ≤ (2 * N) ^ t :=
            Real.rpow_le_rpow hNn.le hc.2 ht0
          rw [Real.mul_rpow (by norm_num) hNpos.le] at h1
          have h2 : (2 : ℝ) ^ t ≤ K := by
            rw [hK]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_abs_self t)
          calc (Ideal.absNorm n : ℝ) ^ t ≤ (2 : ℝ) ^ t * N ^ t := h1
            _ ≤ K * N ^ t := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hNpos.le t)
      calc |a F U n| ^ 2 * (Ideal.absNorm n : ℝ) ^ (-2 * σ₀)
          ≤ (C₁ * (Ideal.absNorm n : ℝ) ^ (η / 2)) ^ 2 * (Ideal.absNorm n : ℝ) ^ (-2 * σ₀) :=
            mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hNn.le _)
        _ = C₁ ^ 2 * ((Ideal.absNorm n : ℝ) ^ η * (Ideal.absNorm n : ℝ) ^ (-2 * σ₀)) := by
            rw [mul_pow, hpow]; ring
        _ = C₁ ^ 2 * (Ideal.absNorm n : ℝ) ^ t := by rw [hcomb]
        _ ≤ C₁ ^ 2 * (K * N ^ t) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = C₁ ^ 2 * K * N ^ t := by ring
    · exact hMpos
  have hcard : ((LargeSieve.boundedNormIdeals F (2 * N)).card : ℝ) ≤ C₂ * (2 * N) :=
    hCnt (2 * N) (by linarith)
  have hexp : N ^ (1 - 2 * σ₀ + η) = N * N ^ t := by
    rw [show 1 - 2 * σ₀ + η = 1 + t by rw [ht]; ring, Real.rpow_add hNpos, Real.rpow_one]
  calc _ ≤ ∑ n ∈ LargeSieve.boundedNormIdeals F (2 * N), C₁ ^ 2 * K * N ^ t :=
        Finset.sum_le_sum hterm
    _ = ((LargeSieve.boundedNormIdeals F (2 * N)).card : ℝ) * (C₁ ^ 2 * K * N ^ t) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C₂ * (2 * N)) * (C₁ ^ 2 * K * N ^ t) :=
        mul_le_mul_of_nonneg_right hcard hMpos
    _ = 2 * C₁ ^ 2 * C₂ * K * N ^ (1 - 2 * σ₀ + η) := by
        rw [hexp]; ring

end

end DedekindZetaZeroFree.Quantitative.DetectorCoefficients

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.Poisson.SmoothingTail
section






namespace DedekindZetaZeroFree.Quantitative.DetectorTail

noncomputable section

open DedekindZetaZeroFree NumberField Filter Topology
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

def smoothedTail (F : Type) [Field F] [NumberField F] (U β γ : ℝ)
    (ω : Detector.PrimitiveFrequencyCharacter F) : ℂ :=
  ∑' n : Ideal (𝓞 F),
    if n ≠ ⊥ ∧ U ^ DetectorDef.r' < (Ideal.absNorm n : ℝ) then
      (DetectorDef.a F U n : ℂ) * ω.character n *
        (Ideal.absNorm n : ℂ) ^ (-((β : ℂ) + (γ : ℂ) * Complex.I)) *
        (Real.exp (-(Ideal.absNorm n : ℝ) / U ^ DetectorDef.r) : ℂ)
    else 0

private lemma r'_sub_r : DetectorDef.r' - DetectorDef.r = 1 / 200 := by
  norm_num [DetectorDef.r, DetectorDef.r']

private lemma exp_neg_mul_cube_le (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-t) * t ^ 3 ≤ 6 := by
  have hfac : t ^ 3 / 6 ≤ Real.exp t := by
    have := Real.pow_div_factorial_le_exp t ht 3
    norm_num [Nat.factorial] at this
    linarith
  have hexpmul : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]; simp
  have hpos : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have h6 : t ^ 3 ≤ 6 * Real.exp t := by linarith
  calc Real.exp (-t) * t ^ 3 ≤ Real.exp (-t) * (6 * Real.exp t) :=
        mul_le_mul_of_nonneg_left h6 hpos
    _ = 6 * (Real.exp (-t) * Real.exp t) := by ring
    _ = 6 := by rw [hexpmul]; ring

private lemma exp_half_mul_cube_le (N Y : ℝ) (hN : 0 ≤ N) (hY : 0 < Y) :
    Real.exp (-(N / (2 * Y))) * N ^ 3 ≤ 48 * Y ^ 3 := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = N / (2 * Y) := ⟨_, rfl⟩
  have hY2 : (2 * Y) ≠ 0 := (mul_pos two_pos hY).ne'
  have hNt : N = t * (2 * Y) := by
    rw [ht, div_mul_cancel₀ _ hY2]
  have ht0 : 0 ≤ t := by
    rw [ht]; exact div_nonneg hN (mul_pos two_pos hY).le
  rw [← ht, hNt]
  have h1 := exp_neg_mul_cube_le t ht0
  have hY3 : 0 ≤ Y ^ 3 := pow_nonneg hY.le 3
  calc Real.exp (-t) * (t * (2 * Y)) ^ 3 = (Real.exp (-t) * t ^ 3) * (8 * Y ^ 3) := by ring
    _ ≤ 6 * (8 * Y ^ 3) := mul_le_mul_of_nonneg_right h1 (by linarith)
    _ = 48 * Y ^ 3 := by ring

private lemma term_bound (U β γ : ℝ) (ω : Detector.PrimitiveFrequencyCharacter F)
    (hU : 2 ≤ U) (hβ : DetectorDef.σ₀ ≤ β) (Ca : ℝ) (hCa : 0 < Ca)
    (hA : ∀ n : Ideal (𝓞 F), n ≠ ⊥ →
      |DetectorDef.a F U n| ≤ Ca * (Ideal.absNorm n : ℝ) ^ (1 / 10 : ℝ))
    (n : Ideal (𝓞 F)) :
    ‖(if n ≠ ⊥ ∧ U ^ DetectorDef.r' < (Ideal.absNorm n : ℝ) then
      (DetectorDef.a F U n : ℂ) * ω.character n *
        (Ideal.absNorm n : ℂ) ^ (-((β : ℂ) + (γ : ℂ) * Complex.I)) *
        (Real.exp (-(Ideal.absNorm n : ℝ) / U ^ DetectorDef.r) : ℂ)
      else 0)‖ ≤
      48 * Ca * U ^ (3 * DetectorDef.r) * Real.exp (-(U ^ (1 / 200 : ℝ)) / 2) *
        (Ideal.absNorm n : ℝ) ^ (-2 : ℝ) := by
  have hU0 : (0 : ℝ) < U := by linarith
  have hE : 0 ≤ Real.exp (-(U ^ (1 / 200 : ℝ)) / 2) := (Real.exp_pos _).le
  have hYpos : 0 < U ^ DetectorDef.r := Real.rpow_pos_of_pos hU0 _
  have hY3 : U ^ (3 * DetectorDef.r) = (U ^ DetectorDef.r) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
    congr 1
    push_cast
    ring
  split_ifs with h
  · obtain ⟨hn, hgt⟩ := h
    have hne : Ideal.absNorm n ≠ 0 := fun h0 => hn (Ideal.absNorm_eq_zero_iff.mp h0)
    have hNnat : 0 < Ideal.absNorm n := Nat.pos_of_ne_zero hne
    have hN1 : (1 : ℝ) ≤ (Ideal.absNorm n : ℝ) := by exact_mod_cast hNnat
    have hN0 : (0 : ℝ) < (Ideal.absNorm n : ℝ) := by linarith
    have hω : ‖ω.character n‖ ≤ 1 :=
      RayUnitary.ray_character_norm_le_one F _ ω.conductor_ne_zero ω.character n
    have hpow : ‖(Ideal.absNorm n : ℂ) ^ (-((β : ℂ) + (γ : ℂ) * Complex.I))‖
        = (Ideal.absNorm n : ℝ) ^ (-β) := by
      rw [Complex.norm_natCast_cpow_of_pos hNnat]
      simp
    have hσ : (0 : ℝ) < DetectorDef.σ₀ := by norm_num [DetectorDef.σ₀]
    have hpow_le : (Ideal.absNorm n : ℝ) ^ (-β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have hpow_nn : 0 ≤ (Ideal.absNorm n : ℝ) ^ (-β) := Real.rpow_nonneg hN0.le _
    have ha : ‖(DetectorDef.a F U n : ℂ)‖ ≤ Ca * (Ideal.absNorm n : ℝ) ^ (1 / 10 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hA n hn
    have hexpn : ‖(Real.exp (-(Ideal.absNorm n : ℝ) / U ^ DetectorDef.r) : ℂ)‖
        = Real.exp (-(Ideal.absNorm n : ℝ) / U ^ DetectorDef.r) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsplitY : U ^ DetectorDef.r' = U ^ (1 / 200 : ℝ) * U ^ DetectorDef.r := by
      rw [← Real.rpow_add hU0, ← r'_sub_r]
      congr 1
      ring
    have hX : U ^ (1 / 200 : ℝ) ≤ (Ideal.absNorm n : ℝ) / U ^ DetectorDef.r := by
      rw [le_div_iff₀ hYpos]
      linarith
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (Ideal.absNorm n : ℝ) / (2 * U ^ DetectorDef.r) := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by
      rw [ht]; exact div_nonneg hN0.le (mul_pos two_pos hYpos).le
    have hEsplit : Real.exp (-(Ideal.absNorm n : ℝ) / U ^ DetectorDef.r)
        = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add, ht]
      congr 1
      ring
    have hExpT : Real.exp (-t) ≤ Real.exp (-(U ^ (1 / 200 : ℝ)) / 2) := by
      apply Real.exp_le_exp.mpr
      have h2 : t = ((Ideal.absNorm n : ℝ) / U ^ DetectorDef.r) / 2 := by
        rw [ht]; ring
      rw [h2]
      linarith
    have hD : Real.exp (-(Ideal.absNorm n : ℝ) / U ^ DetectorDef.r)
        ≤ Real.exp (-(U ^ (1 / 200 : ℝ)) / 2) * Real.exp (-t) := by
      rw [hEsplit]
      exact mul_le_mul_of_nonneg_right hExpT (Real.exp_pos _).le
    have hkey : Real.exp (-t) * (Ideal.absNorm n : ℝ) ^ 3 ≤ 48 * (U ^ DetectorDef.r) ^ 3 := by
      rw [ht]
      exact exp_half_mul_cube_le _ _ hN0.le hYpos
    have hN1' : (Ideal.absNorm n : ℝ) ^ (1 / 10 : ℝ) ≤ (Ideal.absNorm n : ℝ) := by
      calc (Ideal.absNorm n : ℝ) ^ (1 / 10 : ℝ) ≤ (Ideal.absNorm n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = (Ideal.absNorm n : ℝ) := Real.rpow_one _
    have hexp0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have hNm2 : (Ideal.absNorm n : ℝ) ^ (-2 : ℝ) = ((Ideal.absNorm n : ℝ) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hN0.le, Real.rpow_two]
    have hmain : (Ideal.absNorm n : ℝ) ^ (1 / 10 : ℝ) * Real.exp (-t)
        ≤ 48 * (U ^ DetectorDef.r) ^ 3 * (Ideal.absNorm n : ℝ) ^ (-2 : ℝ) := by
      rw [hNm2, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hN0 2)]
      have h2 : (Ideal.absNorm n : ℝ) ^ (1 / 10 : ℝ) * Real.exp (-t)
          ≤ (Ideal.absNorm n : ℝ) * Real.exp (-t) := mul_le_mul_of_nonneg_right hN1' hexp0
      calc (Ideal.absNorm n : ℝ) ^ (1 / 10 : ℝ) * Real.exp (-t) * (Ideal.absNorm n : ℝ) ^ 2
          ≤ (Ideal.absNorm n : ℝ) * Real.exp (-t) * (Ideal.absNorm n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = Real.exp (-t) * (Ideal.absNorm n : ℝ) ^ 3 := by ring
        _ ≤ 48 * (U ^ DetectorDef.r) ^ 3 := hkey
    have hAB : ‖(DetectorDef.a F U n : ℂ)‖ * ‖ω.character n‖ ≤
        Ca * (Ideal.absNorm n : ℝ) ^ (1 / 10 : ℝ) := by
      calc ‖(DetectorDef.a F U n : ℂ)‖ * ‖ω.character n‖
          ≤ (Ca * (Ideal.absNorm n : ℝ) ^ (1 / 10 : ℝ)) * 1 :=
            mul_le_mul ha hω (norm_nonneg _)
              (mul_nonneg hCa.le (Real.rpow_nonneg hN0.le _))
        _ = Ca * (Ideal.absNorm n : ℝ) ^ (1 / 10 : ℝ) := mul_one _
    have hABC : ‖(DetectorDef.a F U n : ℂ)‖ * ‖ω.character n‖ *
        (Ideal.absNorm n : ℝ) ^ (-β) ≤ Ca * (Ideal.absNorm n : ℝ) ^ (1 / 10 : ℝ) := by
      calc ‖(DetectorDef.a F U n : ℂ)‖ * ‖ω.character n‖ * (Ideal.absNorm n : ℝ) ^ (-β)
          ≤ (Ca * (Ideal.absNorm n : ℝ) ^ (1 / 10 : ℝ)) * 1 :=
            mul_le_mul hAB hpow_le hpow_nn (mul_nonneg hCa.le (Real.rpow_nonneg hN0.le _))
        _ = Ca * (Ideal.absNorm n : ℝ) ^ (1 / 10 : ℝ) := mul_one _
    have hL : ‖(DetectorDef.a F U n : ℂ)‖ * ‖ω.character n‖ * (Ideal.absNorm n : ℝ) ^ (-β) *
        Real.exp (-(Ideal.absNorm n : ℝ) / U ^ DetectorDef.r)
        ≤ (Ca * (Ideal.absNorm n : ℝ) ^ (1 / 10 : ℝ)) *
          (Real.exp (-(U ^ (1 / 200 : ℝ)) / 2) * Real.exp (-t)) :=
      mul_le_mul hABC hD (Real.exp_pos _).le (mul_nonneg hCa.le (Real.rpow_nonneg hN0.le _))
    rw [norm_mul, norm_mul, norm_mul, hpow, hexpn]
    calc ‖(DetectorDef.a F U n : ℂ)‖ * ‖ω.character n‖ * (Ideal.absNorm n : ℝ) ^ (-β) *
          Real.exp (-(Ideal.absNorm n : ℝ) / U ^ DetectorDef.r)
        ≤ (Ca * (Ideal.absNorm n : ℝ) ^ (1 / 10 : ℝ)) *
          (Real.exp (-(U ^ (1 / 200 : ℝ)) / 2) * Real.exp (-t)) := hL
      _ = Ca * Real.exp (-(U ^ (1 / 200 : ℝ)) / 2) *
          ((Ideal.absNorm n : ℝ) ^ (1 / 10 : ℝ) * Real.exp (-t)) := by ring
      _ ≤ Ca * Real.exp (-(U ^ (1 / 200 : ℝ)) / 2) *
          (48 * (U ^ DetectorDef.r) ^ 3 * (Ideal.absNorm n : ℝ) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hmain (mul_nonneg hCa.le hE)
      _ = 48 * Ca * U ^ (3 * DetectorDef.r) * Real.exp (-(U ^ (1 / 200 : ℝ)) / 2) *
          (Ideal.absNorm n : ℝ) ^ (-2 : ℝ) := by rw [hY3]; ring
  · simp only [norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCa.le)
      (Real.rpow_nonneg hU0.le _)) hE) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem smoothedTail_bound :
    ∃ C A : ℝ, 0 < C ∧ ∀ (U β γ : ℝ) (ω : Detector.PrimitiveFrequencyCharacter F),
      2 ≤ U → DetectorDef.σ₀ ≤ β → β ≤ 1 →
        ‖smoothedTail F U β γ ω‖ ≤ C * U ^ A * Real.exp (-(U ^ (1 / 200 : ℝ)) / 2) := by
  obtain ⟨Ca, hCa, hA⟩ := DetectorCoefficients.abs_a_le F (1 / 10 : ℝ) (by norm_num)
  have hsum : Summable (fun n : Ideal (𝓞 F) => (Ideal.absNorm n : ℝ) ^ (-2 : ℝ)) :=
    Odlyzko.summable_ideal_absNorm_rpow F (σ := 2) (by norm_num)
  have hS0 : 0 ≤ ∑' n : Ideal (𝓞 F), (Ideal.absNorm n : ℝ) ^ (-2 : ℝ) :=
    tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨48 * Ca * (∑' n : Ideal (𝓞 F), (Ideal.absNorm n : ℝ) ^ (-2 : ℝ)) + 1,
    3 * DetectorDef.r, ?_, ?_⟩
  · have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 48) hCa.le) hS0
    linarith
  intro U β γ ω hU hβ hβ1
  have hU0 : (0 : ℝ) < U := by linarith
  have hE : 0 ≤ Real.exp (-(U ^ (1 / 200 : ℝ)) / 2) := (Real.exp_pos _).le
  have hYE : 0 ≤ U ^ (3 * DetectorDef.r) * Real.exp (-(U ^ (1 / 200 : ℝ)) / 2) :=
    mul_nonneg (Real.rpow_nonneg hU0.le _) hE
  have hdom := hsum.hasSum.mul_left
    (48 * Ca * U ^ (3 * DetectorDef.r) * Real.exp (-(U ^ (1 / 200 : ℝ)) / 2))
  unfold smoothedTail
  have hb := tsum_of_norm_bounded hdom (fun n =>
    term_bound U β γ ω hU hβ Ca hCa (fun n hn => hA U hU n hn) n)
  refine le_trans hb ?_
  nlinarith [hYE, hS0, hCa]

theorem smoothedTail_tendsto_zero :
    ∀ ε : ℝ, 0 < ε → ∃ U₀ : ℝ, 2 ≤ U₀ ∧
      ∀ (U β γ : ℝ) (ω : Detector.PrimitiveFrequencyCharacter F),
        U₀ ≤ U → DetectorDef.σ₀ ≤ β → β ≤ 1 → ‖smoothedTail F U β γ ω‖ < ε := by
  intro ε hε
  obtain ⟨C, A, hC, hbd⟩ := smoothedTail_bound (F := F)
  have hx : Tendsto (fun U : ℝ => U ^ (1 / 200 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hT : Tendsto (fun x : ℝ => x ^ (200 * A) * Real.exp (-(1 / 2) * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (200 * A) (1 / 2) (by norm_num)
  have hlim : Tendsto (fun U : ℝ => C * ((U ^ (1 / 200 : ℝ)) ^ (200 * A) *
      Real.exp (-(1 / 2) * U ^ (1 / 200 : ℝ)))) atTop (𝓝 0) := by
    have h := (hT.comp hx).const_mul C
    rw [mul_zero] at h
    exact h
  have hev := hlim.eventually (gt_mem_nhds hε)
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp hev
  refine ⟨max U₁ 2, le_max_right _ _, ?_⟩
  intro U β γ ω hU hβ hβ1
  have hU2 : 2 ≤ U := le_trans (le_max_right _ _) hU
  have hU1 : U₁ ≤ U := le_trans (le_max_left _ _) hU
  have hU0 : (0 : ℝ) < U := by linarith
  have e1 : (U ^ (1 / 200 : ℝ)) ^ (200 * A) = U ^ A := by
    rw [← Real.rpow_mul hU0.le]
    congr 1
    ring
  have e2 : -(U ^ (1 / 200 : ℝ)) / 2 = -(1 / 2) * U ^ (1 / 200 : ℝ) := by ring
  calc ‖smoothedTail F U β γ ω‖ ≤ C * U ^ A * Real.exp (-(U ^ (1 / 200 : ℝ)) / 2) :=
        hbd U β γ ω hU2 hβ hβ1
    _ = C * ((U ^ (1 / 200 : ℝ)) ^ (200 * A) * Real.exp (-(1 / 2) * U ^ (1 / 200 : ℝ))) := by
        rw [e1, e2]; ring
    _ < ε := hU₁ U hU1

end

end DedekindZetaZeroFree.Quantitative.DetectorTail

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.Poisson.ExceptionalPrefix
section







namespace DedekindZetaZeroFree.Quantitative.DetectorPrefix

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.DetectorDef DedekindZetaZeroFree.Quantitative.DetectorHeight
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

private theorem abel_nat (c : ℕ → ℂ) (w : ℕ → ℝ) (hw : ∀ i, w (i + 1) ≤ w i) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : w 0 ≤ 1) (m : ℕ) :
    ∃ j ≤ m, ‖∑ i ∈ Finset.range m, c i * (w i : ℂ)‖ ≤ ‖∑ i ∈ Finset.range j, c i‖ := by
  set P : ℕ → ℂ := fun j => ∑ i ∈ Finset.range j, c i with hP
  have key : ∀ k, ∑ i ∈ Finset.range k, c i * (w i : ℂ) =
      ∑ i ∈ Finset.range k, P (i + 1) * ((w i - w (i + 1) : ℝ) : ℂ) + P k * (w k : ℂ) := by
    intro k
    induction k with
    | zero => simp [P]
    | succ k ih =>
      have hPk : P (k + 1) = P k + c k := Finset.sum_range_succ _ _
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, hPk]
      push_cast
      ring
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (m + 1)) (fun j => ‖P j‖)
    ⟨0, by simp⟩
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine ⟨j, hjm, ?_⟩
  set M := ‖P j‖ with hM
  have hbound : ∀ i ∈ Finset.range (m + 1), ‖P i‖ ≤ M := fun i hi => hmax i hi
  rw [key m]
  have h1 : ‖∑ i ∈ Finset.range m, P (i + 1) * ((w i - w (i + 1) : ℝ) : ℂ) + P m * (w m : ℂ)‖
      ≤ ∑ i ∈ Finset.range m, M * (w i - w (i + 1)) + M * w m := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hi' : i < m := Finset.mem_range.mp hi
      have hnn : 0 ≤ w i - w (i + 1) := sub_nonneg.mpr (hw i)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right (hbound (i + 1) (Finset.mem_range.mpr (by omega))) hnn
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 m)]
      exact mul_le_mul_of_nonneg_right (hbound m (Finset.mem_range.mpr (by omega))) (hw0 m)
  have h2 : ∑ i ∈ Finset.range m, M * (w i - w (i + 1)) + M * w m = M * w 0 := by
    rw [← Finset.mul_sum, Finset.sum_range_sub']
    ring
  have hM0 : 0 ≤ M := norm_nonneg _
  have h3 : M * w 0 ≤ M := by nlinarith [hw0 0]
  linarith

def prefixSum (F : Type) [Field F] [NumberField F] (U : ℝ) {m : Ideal (𝓞 F)}
    (ω : RayClassCharacter F m) (γ N y : ℝ) : ℂ :=
  ∑ᶠ n : Ideal (𝓞 F),
    if N < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ y then
      ((DetectorDef.a F U n : ℝ) : ℂ) * ω n *
        (Ideal.absNorm n : ℂ) ^ (-((DetectorDef.σ₀ : ℂ) + (γ : ℂ) * Complex.I))
    else 0

private theorem abel_ideal {ι : Type*} (T : Finset ι) (nrm : ι → ℕ) (m : ℕ)
    (hpos : ∀ i ∈ T, 1 ≤ nrm i) (hle : ∀ i ∈ T, nrm i ≤ m) (c : ι → ℂ) (w : ℕ → ℝ)
    (hw : ∀ i, w (i + 1) ≤ w i) (hw0 : ∀ i, 0 ≤ w i) (hw1 : w 0 ≤ 1) :
    ∃ j : ℕ, ‖∑ i ∈ T, c i * (w (nrm i - 1) : ℂ)‖ ≤ ‖∑ i ∈ T, if nrm i ≤ j then c i else 0‖ := by
  obtain ⟨j, hj, hjb⟩ := abel_nat (fun k => ∑ i ∈ T, if nrm i = k + 1 then c i else 0) w hw hw0 hw1 m
  refine ⟨j, ?_⟩
  have e1 : ∑ k ∈ Finset.range m, (∑ i ∈ T, if nrm i = k + 1 then c i else 0) * (w k : ℂ) =
      ∑ i ∈ T, c i * (w (nrm i - 1) : ℂ) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    have hp := hpos i hi
    have hl := hle i hi
    rw [Finset.sum_eq_single (nrm i - 1)]
    · rw [if_pos (show nrm i = nrm i - 1 + 1 by omega)]
    · intro k _ hk
      rw [if_neg (show ¬ nrm i = k + 1 by omega), zero_mul]
    · intro hk
      exfalso
      apply hk
      rw [Finset.mem_range]
      omega
  have e2 : ∑ k ∈ Finset.range j, (∑ i ∈ T, if nrm i = k + 1 then c i else 0) =
      ∑ i ∈ T, if nrm i ≤ j then c i else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    have hp := hpos i hi
    by_cases h : nrm i ≤ j
    · rw [if_pos h, Finset.sum_eq_single (nrm i - 1)]
      · rw [if_pos (show nrm i = nrm i - 1 + 1 by omega)]
      · intro k _ hk
        rw [if_neg (show ¬ nrm i = k + 1 by omega)]
      · intro hk
        exfalso
        apply hk
        rw [Finset.mem_range]
        omega
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      rw [if_neg (show ¬ nrm i = k + 1 by omega)]
  rw [← e1, ← e2]
  exact hjb

private theorem dyad (a0 R B : ℝ) (Qf : ℝ → ℝ → ℂ) (ha0 : 0 < a0) (hB0 : 0 ≤ B)
    (hadd : ∀ N y z, N ≤ y → y ≤ z → Qf N z = Qf N y + Qf y z)
    (hnil : ∀ N y, y ≤ N → Qf N y = 0)
    (hB : ∀ N y, a0 ≤ N → N ≤ R → N ≤ y → y ≤ 2 * N → y ≤ R → ‖Qf N y‖ ≤ B) :
    ∀ k : ℕ, ∀ y, y ≤ a0 * 2 ^ k → y ≤ R → ‖Qf a0 y‖ ≤ k * B := by
  intro k
  induction k with
  | zero =>
    intro y hy _
    rw [hnil a0 y (by simpa using hy)]
    simp
  | succ k ih =>
    intro y hy hyR
    by_cases h : y ≤ a0 * 2 ^ k
    · have h1 := ih y h hyR
      have h2 : (k : ℝ) * B ≤ ((k + 1 : ℕ) : ℝ) * B := by
        push_cast
        nlinarith
      linarith
    · push_neg at h
      have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have hN : a0 ≤ a0 * 2 ^ k := by nlinarith
      have hy2 : y ≤ 2 * (a0 * 2 ^ k) := by
        rw [pow_succ] at hy
        linarith
      have hsplit := hadd a0 (a0 * 2 ^ k) y hN h.le
      have e1 := ih (a0 * 2 ^ k) le_rfl (h.le.trans hyR)
      have e2 := hB (a0 * 2 ^ k) y hN (h.le.trans hyR) h.le hy2 hyR
      rw [hsplit]
      calc ‖Qf a0 (a0 * 2 ^ k) + Qf (a0 * 2 ^ k) y‖
          ≤ ‖Qf a0 (a0 * 2 ^ k)‖ + ‖Qf (a0 * 2 ^ k) y‖ := norm_add_le _ _
        _ ≤ k * B + B := add_le_add e1 e2
        _ = ((k + 1 : ℕ) : ℝ) * B := by push_cast; ring

private def wt (Y e : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ e * Real.exp (-((k : ℝ) + 1) / Y)

private theorem wt_props (Y e : ℝ) (hY : 0 < Y) (he : e ≤ 0) :
    (∀ k, wt Y e (k + 1) ≤ wt Y e k) ∧ (∀ k, 0 ≤ wt Y e k) ∧ wt Y e 0 ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    unfold wt
    push_cast
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : ((k : ℝ) + 1 + 1) ^ e ≤ ((k : ℝ) + 1) ^ e :=
      Real.rpow_le_rpow_of_nonpos hk (by linarith) he
    have hinv : 0 ≤ 1 / Y := by positivity
    have e1 : -((k : ℝ) + 1 + 1) / Y = -((k : ℝ) + 1 + 1) * (1 / Y) := by ring
    have e2 : -((k : ℝ) + 1) / Y = -((k : ℝ) + 1) * (1 / Y) := by ring
    have h2 : Real.exp (-((k : ℝ) + 1 + 1) / Y) ≤ Real.exp (-((k : ℝ) + 1) / Y) := by
      apply Real.exp_le_exp.mpr
      rw [e1, e2]
      nlinarith
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_nonneg hk.le _)
  · intro k
    unfold wt
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact mul_nonneg (Real.rpow_nonneg hk.le _) (Real.exp_pos _).le
  · unfold wt
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, one_mul]
    apply Real.exp_le_one_iff.mpr
    have : (0 : ℝ) ≤ 1 / Y := by positivity
    have e1 : -1 / Y = -(1 / Y) := by ring
    rw [e1]
    linarith

private def Tf (F : Type) [Field F] [NumberField F] (B : ℕ) : Finset (Ideal (𝓞 F)) :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) B).toFinset

private theorem mem_Tf (B : ℕ) (n : Ideal (𝓞 F)) : n ∈ Tf F B ↔ Ideal.absNorm n ≤ B := by
  simp [Tf]

private def term (U β γ : ℝ) {m : Ideal (𝓞 F)} (ω : RayClassCharacter F m)
    (n : Ideal (𝓞 F)) : ℂ :=
  ((DetectorDef.a F U n : ℝ) : ℂ) * ω n *
      (Ideal.absNorm n : ℂ) ^ (-((β : ℂ) + (γ : ℂ) * Complex.I)) *
      ((Real.exp (-(Ideal.absNorm n : ℝ) / U ^ DetectorDef.r) : ℝ) : ℂ)

private theorem term_bot (U β γ : ℝ) (hβ : 0 < β) {m : Ideal (𝓞 F)} (ω : RayClassCharacter F m) :
    term U β γ ω ⊥ = 0 := by
  have h : (-((β : ℂ) + (γ : ℂ) * Complex.I)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  unfold term
  simp [Ideal.absNorm_bot, Complex.zero_cpow h]

private theorem term_unit (U β γ : ℝ) (hU : 2 ≤ U) {m : Ideal (𝓞 F)}
    (ω : RayClassCharacter F m) :
    term U β γ ω 1 = ((Real.exp (-1 / U ^ DetectorDef.r) : ℝ) : ℂ) := by
  have h1 : DetectorDef.a F U 1 = 1 := DetectorCoefficients.a_one F U hU
  have h2 : ω 1 = 1 := by
    rw [Ideal.one_eq_top]
    exact ω.map_top'
  unfold term
  rw [h1, h2]
  simp

private theorem term_mid_zero (U β γ : ℝ) (hU : 2 ≤ U) {m : Ideal (𝓞 F)}
    (ω : RayClassCharacter F m) (n : Ideal (𝓞 F))
    (h1 : (1 : ℝ) < (Ideal.absNorm n : ℝ)) (h2 : (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.qExp) :
    term U β γ ω n = 0 := by
  have := DetectorCoefficients.a_eq_zero F U hU n h1 h2
  unfold term
  rw [this]
  simp

private theorem exp_cube_le (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) * t ^ 3 ≤ 6 := by
  have hfac : t ^ 3 / 6 ≤ Real.exp t := by
    have := Real.pow_div_factorial_le_exp t ht 3
    norm_num [Nat.factorial] at this
    linarith
  have hexpmul : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]; simp
  have hpos : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have h6 : t ^ 3 ≤ 6 * Real.exp t := by linarith
  calc Real.exp (-t) * t ^ 3 ≤ Real.exp (-t) * (6 * Real.exp t) :=
        mul_le_mul_of_nonneg_left h6 hpos
    _ = 6 * (Real.exp (-t) * Real.exp t) := by ring
    _ = 6 := by rw [hexpmul]; ring

private theorem term_norm_le (U β γ : ℝ) (hU : 2 ≤ U) (hβ : DetectorDef.σ₀ ≤ β)
    (ω : Detector.PrimitiveFrequencyCharacter F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : Ideal (𝓞 F),
      ‖term U β γ ω.character n‖ ≤ C * (Ideal.absNorm n : ℝ) ^ (-3 : ℝ) := by
  obtain ⟨Ca, hCa, hA⟩ := DetectorCoefficients.abs_a_le F (1 / 10 : ℝ) (by norm_num)
  have hU0 : (0 : ℝ) < U := by linarith
  have hY : 0 < U ^ DetectorDef.r := Real.rpow_pos_of_pos hU0 _
  refine ⟨Ca * (6 * (U ^ DetectorDef.r) ^ 3), by positivity, ?_⟩
  intro n
  by_cases hn : n = ⊥
  · subst hn
    rw [term_bot U β γ (by have : (0 : ℝ) < DetectorDef.σ₀ := by norm_num [DetectorDef.σ₀]
                           linarith)]
    simp only [norm_zero]
    simp [Ideal.absNorm_bot]
  · have hne : Ideal.absNorm n ≠ 0 := fun h0 => hn (Ideal.absNorm_eq_zero_iff.mp h0)
    have hNnat : 0 < Ideal.absNorm n := Nat.pos_of_ne_zero hne
    have hN1 : (1 : ℝ) ≤ (Ideal.absNorm n : ℝ) := by exact_mod_cast hNnat
    have hN0 : (0 : ℝ) < (Ideal.absNorm n : ℝ) := by linarith
    have hω : ‖ω.character n‖ ≤ 1 :=
      RayUnitary.ray_character_norm_le_one F _ ω.conductor_ne_zero ω.character n
    have hpow : ‖(Ideal.absNorm n : ℂ) ^ (-((β : ℂ) + (γ : ℂ) * Complex.I))‖
        = (Ideal.absNorm n : ℝ) ^ (-β) := by
      rw [Complex.norm_natCast_cpow_of_pos hNnat]
      simp
    have hσ : (0 : ℝ) < DetectorDef.σ₀ := by norm_num [DetectorDef.σ₀]
    have hσ1 : DetectorDef.σ₀ > 1 / 10 := by norm_num [DetectorDef.σ₀]
    have hpow_nn : 0 ≤ (Ideal.absNorm n : ℝ) ^ (-β) := Real.rpow_nonneg hN0.le _
    have hab : |DetectorDef.a F U n| * (Ideal.absNorm n : ℝ) ^ (-β) ≤ Ca := by
      have h1 := hA U hU n hn
      have h2 : (Ideal.absNorm n : ℝ) ^ (1 / 10 : ℝ) * (Ideal.absNorm n : ℝ) ^ (-β) ≤ 1 := by
        rw [← Real.rpow_add hN0]
        exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
      calc |DetectorDef.a F U n| * (Ideal.absNorm n : ℝ) ^ (-β)
          ≤ (Ca * (Ideal.absNorm n : ℝ) ^ (1 / 10 : ℝ)) * (Ideal.absNorm n : ℝ) ^ (-β) :=
            mul_le_mul_of_nonneg_right h1 hpow_nn
        _ = Ca * ((Ideal.absNorm n : ℝ) ^ (1 / 10 : ℝ) * (Ideal.absNorm n : ℝ) ^ (-β)) := by ring
        _ ≤ Ca * 1 := mul_le_mul_of_nonneg_left h2 hCa.le
        _ = Ca := mul_one _
    have hexp : Real.exp (-(Ideal.absNorm n : ℝ) / U ^ DetectorDef.r) ≤
        6 * (U ^ DetectorDef.r) ^ 3 * ((Ideal.absNorm n : ℝ) ^ 3)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hN0 3)]
      have h := exp_cube_le ((Ideal.absNorm n : ℝ) / U ^ DetectorDef.r) (by positivity)
      have e : Real.exp (-(Ideal.absNorm n : ℝ) / U ^ DetectorDef.r) =
          Real.exp (-((Ideal.absNorm n : ℝ) / U ^ DetectorDef.r)) := by
        rw [neg_div]
      rw [e]
      calc Real.exp (-((Ideal.absNorm n : ℝ) / U ^ DetectorDef.r)) * (Ideal.absNorm n : ℝ) ^ 3
          = (Real.exp (-((Ideal.absNorm n : ℝ) / U ^ DetectorDef.r)) *
              ((Ideal.absNorm n : ℝ) / U ^ DetectorDef.r) ^ 3) * (U ^ DetectorDef.r) ^ 3 := by
            field_simp
        _ ≤ 6 * (U ^ DetectorDef.r) ^ 3 :=
            mul_le_mul_of_nonneg_right h (pow_nonneg hY.le 3)
    have hm3 : (Ideal.absNorm n : ℝ) ^ (-3 : ℝ) = ((Ideal.absNorm n : ℝ) ^ 3)⁻¹ := by
      rw [Real.rpow_neg hN0.le]
      congr 1
      exact_mod_cast Real.rpow_natCast (Ideal.absNorm n : ℝ) 3
    have hexpn : ‖((Real.exp (-(Ideal.absNorm n : ℝ) / U ^ DetectorDef.r) : ℝ) : ℂ)‖
        = Real.exp (-(Ideal.absNorm n : ℝ) / U ^ DetectorDef.r) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    unfold term
    rw [norm_mul, norm_mul, norm_mul, hpow, hexpn, Complex.norm_real, Real.norm_eq_abs, hm3]
    have hnn : 0 ≤ Real.exp (-(Ideal.absNorm n : ℝ) / U ^ DetectorDef.r) := (Real.exp_pos _).le
    have h3 : |DetectorDef.a F U n| * ‖ω.character n‖ * (Ideal.absNorm n : ℝ) ^ (-β) ≤ Ca := by
      calc |DetectorDef.a F U n| * ‖ω.character n‖ * (Ideal.absNorm n : ℝ) ^ (-β)
          ≤ |DetectorDef.a F U n| * 1 * (Ideal.absNorm n : ℝ) ^ (-β) := by
            apply mul_le_mul_of_nonneg_right _ hpow_nn
            exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
        _ ≤ Ca := by rw [mul_one]; exact hab
    calc |DetectorDef.a F U n| * ‖ω.character n‖ * (Ideal.absNorm n : ℝ) ^ (-β) *
          Real.exp (-(Ideal.absNorm n : ℝ) / U ^ DetectorDef.r)
        ≤ Ca * (6 * (U ^ DetectorDef.r) ^ 3 * ((Ideal.absNorm n : ℝ) ^ 3)⁻¹) :=
          mul_le_mul h3 hexp hnn hCa.le
      _ = Ca * (6 * (U ^ DetectorDef.r) ^ 3) * ((Ideal.absNorm n : ℝ) ^ 3)⁻¹ := by ring

private theorem summable_ind (U β γ : ℝ) (hU : 2 ≤ U) (hβ : DetectorDef.σ₀ ≤ β)
    (ω : Detector.PrimitiveFrequencyCharacter F) (P : Ideal (𝓞 F) → Prop) [DecidablePred P] :
    Summable (fun n => if P n then term U β γ ω.character n else 0) := by
  obtain ⟨C, hC, hb⟩ := term_norm_le U β γ hU hβ ω
  have hs : Summable (fun n : Ideal (𝓞 F) => (Ideal.absNorm n : ℝ) ^ (-3 : ℝ)) := by
    have := Odlyzko.summable_ideal_absNorm_rpow F (σ := 3) (by norm_num)
    simpa using this
  refine Summable.of_norm_bounded (hs.mul_left C) (fun n => ?_)
  by_cases h : P n
  · rw [if_pos h]; exact hb n
  · rw [if_neg h, norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private def Q (F : Type) [Field F] [NumberField F] (U γ : ℝ) {m : Ideal (𝓞 F)}
    (ω : RayClassCharacter F m) (N y : ℝ) : ℂ :=
  ∑ n ∈ Tf F ⌈U ^ DetectorDef.r'⌉₊,
    if N < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ y then
      ((DetectorDef.a F U n : ℝ) : ℂ) * ω n *
        (Ideal.absNorm n : ℂ) ^ (-((DetectorDef.σ₀ : ℂ) + (γ : ℂ) * Complex.I))
    else 0

private theorem prefixSum_eq_Q (U γ : ℝ) {m : Ideal (𝓞 F)} (ω : RayClassCharacter F m)
    (N y : ℝ) (hy : y ≤ U ^ DetectorDef.r') :
    prefixSum F U ω γ N y = Q F U γ ω N y := by
  unfold prefixSum Q
  apply finsum_eq_sum_of_support_subset
  intro n hn
  rw [Function.mem_support] at hn
  by_contra hnot
  apply hn
  rw [Finset.mem_coe, mem_Tf] at hnot
  rw [if_neg]
  rintro ⟨_, h2⟩
  apply hnot
  have : ((Ideal.absNorm n : ℕ) : ℝ) ≤ (⌈U ^ DetectorDef.r'⌉₊ : ℝ) :=
    h2.trans (hy.trans (Nat.le_ceil _))
  exact_mod_cast this

private theorem Q_add (U γ : ℝ) {m : Ideal (𝓞 F)} (ω : RayClassCharacter F m)
    (N y z : ℝ) (hNy : N ≤ y) (hyz : y ≤ z) :
    Q F U γ ω N z = Q F U γ ω N y + Q F U γ ω y z := by
  unfold Q
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : (Ideal.absNorm n : ℝ) ≤ y
  · have hz : (Ideal.absNorm n : ℝ) ≤ z := h.trans hyz
    have h' : ¬ y < (Ideal.absNorm n : ℝ) := not_lt.mpr h
    simp [h, hz, h']
  · have hlt : y < (Ideal.absNorm n : ℝ) := not_le.mp h
    have hNx : N < (Ideal.absNorm n : ℝ) := lt_of_le_of_lt hNy hlt
    simp [h, hlt, hNx]

private theorem Q_nil (U γ : ℝ) {m : Ideal (𝓞 F)} (ω : RayClassCharacter F m)
    (N y : ℝ) (h : y ≤ N) : Q F U γ ω N y = 0 := by
  unfold Q
  apply Finset.sum_eq_zero
  intro n _
  rw [if_neg]
  rintro ⟨h1, h2⟩
  linarith

private theorem term_eq (U β γ : ℝ) {m : Ideal (𝓞 F)} (ω : RayClassCharacter F m)
    (n : Ideal (𝓞 F)) (hN : 0 < Ideal.absNorm n) :
    term U β γ ω n =
      (((DetectorDef.a F U n : ℝ) : ℂ) * ω n *
        (Ideal.absNorm n : ℂ) ^ (-((DetectorDef.σ₀ : ℂ) + (γ : ℂ) * Complex.I))) *
      ((wt (U ^ DetectorDef.r) (DetectorDef.σ₀ - β) (Ideal.absNorm n - 1) : ℝ) : ℂ) := by
  have hNc : ((Ideal.absNorm n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hcast : (((Ideal.absNorm n - 1 : ℕ) : ℝ) + 1) = (Ideal.absNorm n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hN
  unfold term wt
  rw [hcast]
  have hsplit : (Ideal.absNorm n : ℂ) ^ (-((β : ℂ) + (γ : ℂ) * Complex.I)) =
      (Ideal.absNorm n : ℂ) ^ (-((DetectorDef.σ₀ : ℂ) + (γ : ℂ) * Complex.I)) *
        (Ideal.absNorm n : ℂ) ^ (((DetectorDef.σ₀ - β : ℝ)) : ℂ) := by
    rw [← Complex.cpow_add _ _ hNc]
    congr 1
    push_cast
    ring
  have hc2 : (((Ideal.absNorm n : ℝ) ^ (DetectorDef.σ₀ - β) : ℝ) : ℂ) =
      (Ideal.absNorm n : ℂ) ^ (((DetectorDef.σ₀ - β : ℝ)) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [Complex.ofReal_mul, hc2, hsplit]
  ring

private theorem core (U β γ : ℝ) (ω : Detector.PrimitiveFrequencyCharacter F)
    (hU : 10 ≤ U) (hβ : DetectorDef.σ₀ ≤ β)
    (hsm : ‖smoothedSum F U ω.character β γ‖ ≤ 1 / 4)
    (htail : ‖DetectorTail.smoothedTail F U β γ ω‖ < 1 / 10) :
    ∃ N y : ℝ, U ^ DetectorDef.qExp / 2 < N ∧ N ≤ U ^ DetectorDef.r' ∧ N ≤ y ∧ y ≤ 2 * N ∧
      (1 / 12 : ℝ) / Real.log U ≤ ‖prefixSum F U ω.character γ N y‖ := by
  have hU2 : 2 ≤ U := by linarith
  have hU0 : 0 < U := by linarith
  have hσpos : (0 : ℝ) < DetectorDef.σ₀ := by norm_num [DetectorDef.σ₀]
  have hβpos : 0 < β := by linarith
  have hY : 0 < U ^ DetectorDef.r := Real.rpow_pos_of_pos hU0 _
  have ha0pos : 0 < U ^ DetectorDef.qExp := Real.rpow_pos_of_pos hU0 _
  have ha01 : 1 ≤ U ^ DetectorDef.qExp :=
    Real.one_le_rpow (by linarith) (by norm_num [DetectorDef.qExp])
  have hR1 : (1 : ℝ) ≤ U ^ DetectorDef.r' :=
    Real.one_le_rpow (by linarith) (by norm_num [DetectorDef.r'])
  obtain ⟨M, hMdef⟩ : ∃ M : ℂ, M = ∑ n ∈ Tf F ⌈U ^ DetectorDef.r'⌉₊,
      (if U ^ DetectorDef.qExp < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.r'
        then term U β γ ω.character n else 0) := ⟨_, rfl⟩

  have hdec : smoothedSum F U ω.character β γ =
      ((Real.exp (-1 / U ^ DetectorDef.r) : ℝ) : ℂ) + M +
        DetectorTail.smoothedTail F U β γ ω := by
    have h0 := summable_ind U β γ hU2 hβ ω (fun n => (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.r')
    have h1 := summable_ind U β γ hU2 hβ ω
      (fun n => n ≠ ⊥ ∧ U ^ DetectorDef.r' < (Ideal.absNorm n : ℝ))
    have hpt : ∀ n, term U β γ ω.character n =
        (if (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.r' then term U β γ ω.character n else 0) +
        (if n ≠ ⊥ ∧ U ^ DetectorDef.r' < (Ideal.absNorm n : ℝ)
          then term U β γ ω.character n else 0) := by
      intro n
      by_cases h : (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.r'
      · rw [if_pos h, if_neg (fun hh => absurd hh.2 (not_lt.mpr h)), add_zero]
      · have hn : n ≠ ⊥ := by
          rintro rfl
          apply h
          rw [Ideal.absNorm_bot, Nat.cast_zero]
          exact Real.rpow_nonneg hU0.le _
        rw [if_neg h, if_pos ⟨hn, not_le.mp h⟩, zero_add]
    have e1 : smoothedSum F U ω.character β γ = ∑' n, term U β γ ω.character n := rfl
    have e2 : DetectorTail.smoothedTail F U β γ ω = ∑' n,
        (if n ≠ ⊥ ∧ U ^ DetectorDef.r' < (Ideal.absNorm n : ℝ)
          then term U β γ ω.character n else 0) := rfl
    have e3 : ∑' n, term U β γ ω.character n = ∑' n,
        ((if (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.r' then term U β γ ω.character n else 0) +
        (if n ≠ ⊥ ∧ U ^ DetectorDef.r' < (Ideal.absNorm n : ℝ)
          then term U β γ ω.character n else 0)) := tsum_congr hpt
    have e4 : ∑' n, (if (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.r'
        then term U β γ ω.character n else 0) =
        ∑ n ∈ Tf F ⌈U ^ DetectorDef.r'⌉₊, (if (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.r'
        then term U β γ ω.character n else 0) := by
      apply tsum_eq_sum
      intro n hn
      rw [if_neg]
      intro h
      apply hn
      rw [mem_Tf]
      have : (Ideal.absNorm n : ℝ) ≤ (⌈U ^ DetectorDef.r'⌉₊ : ℝ) := h.trans (Nat.le_ceil _)
      exact_mod_cast this
    have e5 : ∀ n, (if (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.r'
        then term U β γ ω.character n else 0) =
        (if n = 1 then term U β γ ω.character n else 0) +
        (if U ^ DetectorDef.qExp < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.r'
          then term U β γ ω.character n else 0) := by
      intro n
      by_cases hn1 : n = 1
      · subst hn1
        have h1 : ((Ideal.absNorm (1 : Ideal (𝓞 F)) : ℕ) : ℝ) = 1 := by simp
        have h2 : ¬ (U ^ DetectorDef.qExp < 1) := not_lt.mpr ha01
        simp [h1, hR1, h2]
      · by_cases hb : n = ⊥
        · subst hb
          rw [term_bot U β γ hβpos]
          simp
        · have hN : 2 ≤ Ideal.absNorm n := by
            have h0 : Ideal.absNorm n ≠ 0 := fun h => hb (Ideal.absNorm_eq_zero_iff.mp h)
            have h1' : Ideal.absNorm n ≠ 1 := fun h =>
              hn1 ((Ideal.absNorm_eq_one_iff.mp h).trans Ideal.one_eq_top.symm)
            omega
          have hN' : (1 : ℝ) < Ideal.absNorm n := by
            have : (2 : ℝ) ≤ Ideal.absNorm n := by exact_mod_cast hN
            linarith
          by_cases hq : (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.qExp
          · rw [term_mid_zero U β γ hU2 ω.character n hN' hq]
            simp
          · have hq' := not_le.mp hq
            by_cases hr : (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.r'
            · rw [if_pos hr, if_neg hn1, if_pos ⟨hq', hr⟩, zero_add]
            · rw [if_neg hr, if_neg hn1, if_neg (fun h => hr h.2), zero_add]
    have h1mem : (1 : Ideal (𝓞 F)) ∈ Tf F ⌈U ^ DetectorDef.r'⌉₊ := by
      rw [mem_Tf]
      have h3 : (1 : ℝ) ≤ (⌈U ^ DetectorDef.r'⌉₊ : ℝ) := hR1.trans (Nat.le_ceil _)
      have h1 : Ideal.absNorm (1 : Ideal (𝓞 F)) = 1 := by simp
      rw [h1]
      exact_mod_cast h3
    have hs1 : ∑ n ∈ Tf F ⌈U ^ DetectorDef.r'⌉₊, (if n = 1 then term U β γ ω.character n else 0)
        = term U β γ ω.character 1 := by
      rw [Finset.sum_eq_single (1 : Ideal (𝓞 F))]
      · rw [if_pos rfl]
      · intro n _ hn
        rw [if_neg hn]
      · intro h
        exact absurd h1mem h
    have e6 : ∑' n, ((if (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.r' then term U β γ ω.character n else 0) +
        (if n ≠ ⊥ ∧ U ^ DetectorDef.r' < (Ideal.absNorm n : ℝ)
          then term U β γ ω.character n else 0)) =
        ∑' n, (if (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.r' then term U β γ ω.character n else 0) +
        ∑' n, (if n ≠ ⊥ ∧ U ^ DetectorDef.r' < (Ideal.absNorm n : ℝ)
          then term U β γ ω.character n else 0) := h0.tsum_add h1
    rw [e1, e2, e3, e6, e4, Finset.sum_congr rfl (fun n _ => e5 n),
      Finset.sum_add_distrib, hs1, term_unit U β γ hU2 ω.character, hMdef]

  have hE : ‖((Real.exp (-1 / U ^ DetectorDef.r) : ℝ) : ℂ)‖ =
      Real.exp (-1 / U ^ DetectorDef.r) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hYge : 10 ≤ U ^ DetectorDef.r := by
    calc (10 : ℝ) ≤ U := hU
      _ = U ^ (1 : ℝ) := (Real.rpow_one U).symm
      _ ≤ U ^ DetectorDef.r :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [DetectorDef.r])
  have hexp : 9 / 10 ≤ Real.exp (-1 / U ^ DetectorDef.r) := by
    have h := Real.add_one_le_exp (-1 / U ^ DetectorDef.r)
    have h2 : 1 / U ^ DetectorDef.r ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have e : -1 / U ^ DetectorDef.r = -(1 / U ^ DetectorDef.r) := by ring
    linarith
  have hM : 1 / 2 ≤ ‖M‖ := by
    have h1 : ((Real.exp (-1 / U ^ DetectorDef.r) : ℝ) : ℂ) =
        smoothedSum F U ω.character β γ - M - DetectorTail.smoothedTail F U β γ ω := by
      rw [hdec]
      ring
    have h2 : ‖((Real.exp (-1 / U ^ DetectorDef.r) : ℝ) : ℂ)‖ ≤
        ‖smoothedSum F U ω.character β γ‖ + ‖M‖ + ‖DetectorTail.smoothedTail F U β γ ω‖ := by
      calc ‖((Real.exp (-1 / U ^ DetectorDef.r) : ℝ) : ℂ)‖
          = ‖smoothedSum F U ω.character β γ - M - DetectorTail.smoothedTail F U β γ ω‖ :=
            congrArg norm h1
        _ ≤ ‖smoothedSum F U ω.character β γ - M‖ + ‖DetectorTail.smoothedTail F U β γ ω‖ :=
            norm_sub_le _ _
        _ ≤ ‖smoothedSum F U ω.character β γ‖ + ‖M‖ +
            ‖DetectorTail.smoothedTail F U β γ ω‖ := by
            have := norm_sub_le (smoothedSum F U ω.character β γ) M
            linarith
    linarith

  have habel : ∃ y : ℝ, y ≤ U ^ DetectorDef.r' ∧
      ‖M‖ ≤ ‖Q F U γ ω.character (U ^ DetectorDef.qExp) y‖ := by
    have hmid : ∀ n ∈ (Tf F ⌈U ^ DetectorDef.r'⌉₊).filter (fun n =>
        U ^ DetectorDef.qExp < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.r'),
        1 ≤ Ideal.absNorm n := by
      intro n hn
      rw [Finset.mem_filter] at hn
      have h1' : (1 : ℝ) < ((Ideal.absNorm n : ℕ) : ℝ) := lt_of_le_of_lt ha01 hn.2.1
      have : 1 < Ideal.absNorm n := by exact_mod_cast h1'
      omega
    have hle : ∀ n ∈ (Tf F ⌈U ^ DetectorDef.r'⌉₊).filter (fun n =>
        U ^ DetectorDef.qExp < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.r'),
        Ideal.absNorm n ≤ ⌈U ^ DetectorDef.r'⌉₊ := by
      intro n hn
      rw [Finset.mem_filter, mem_Tf] at hn
      exact hn.1
    obtain ⟨hw1, hw2, hw3⟩ := wt_props (U ^ DetectorDef.r) (DetectorDef.σ₀ - β) hY (by linarith)
    obtain ⟨j, hj⟩ := abel_ideal
      ((Tf F ⌈U ^ DetectorDef.r'⌉₊).filter (fun n =>
        U ^ DetectorDef.qExp < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.r'))
      Ideal.absNorm ⌈U ^ DetectorDef.r'⌉₊ hmid hle
      (fun n => ((DetectorDef.a F U n : ℝ) : ℂ) * ω.character n *
        (Ideal.absNorm n : ℂ) ^ (-((DetectorDef.σ₀ : ℂ) + (γ : ℂ) * Complex.I)))
      (wt (U ^ DetectorDef.r) (DetectorDef.σ₀ - β)) hw1 hw2 hw3
    have hMf : M = ∑ n ∈ (Tf F ⌈U ^ DetectorDef.r'⌉₊).filter (fun n =>
        U ^ DetectorDef.qExp < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.r'),
        ((DetectorDef.a F U n : ℝ) : ℂ) * ω.character n *
          (Ideal.absNorm n : ℂ) ^ (-((DetectorDef.σ₀ : ℂ) + (γ : ℂ) * Complex.I)) *
        ((wt (U ^ DetectorDef.r) (DetectorDef.σ₀ - β) (Ideal.absNorm n - 1) : ℝ) : ℂ) := by
      rw [hMdef, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs with h
      · apply term_eq
        have h1' : (1 : ℝ) < ((Ideal.absNorm n : ℕ) : ℝ) := lt_of_le_of_lt ha01 h.1
        have : 1 < Ideal.absNorm n := by exact_mod_cast h1'
        omega
      · rfl
    refine ⟨min (j : ℝ) (U ^ DetectorDef.r'), min_le_right _ _, ?_⟩
    have hQ : ∑ n ∈ (Tf F ⌈U ^ DetectorDef.r'⌉₊).filter (fun n =>
        U ^ DetectorDef.qExp < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.r'),
        (if Ideal.absNorm n ≤ j then ((DetectorDef.a F U n : ℝ) : ℂ) * ω.character n *
          (Ideal.absNorm n : ℂ) ^ (-((DetectorDef.σ₀ : ℂ) + (γ : ℂ) * Complex.I)) else 0) =
        Q F U γ ω.character (U ^ DetectorDef.qExp) (min (j : ℝ) (U ^ DetectorDef.r')) := by
      rw [Finset.sum_filter]
      unfold Q
      apply Finset.sum_congr rfl
      intro n _
      have h3r : (Ideal.absNorm n ≤ j) ↔ ((Ideal.absNorm n : ℝ) ≤ (j : ℝ)) :=
        (Nat.cast_le (α := ℝ)).symm
      simp only [h3r, le_min_iff]
      by_cases h1 : U ^ DetectorDef.qExp < (Ideal.absNorm n : ℝ) <;>
      by_cases h2 : (Ideal.absNorm n : ℝ) ≤ U ^ DetectorDef.r' <;>
      by_cases h3 : (Ideal.absNorm n : ℝ) ≤ (j : ℝ) <;> simp [h1, h2, h3]
    rw [hMf, ← hQ]
    exact hj
  obtain ⟨y', hy'R, hy'⟩ := habel

  have hlog1 : 1 ≤ Real.log U := by
    rw [Real.le_log_iff_exp_le hU0]
    have := Real.exp_one_lt_d9
    linarith
  have hlog2 := Real.log_two_gt_d9
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = ⌈2 * Real.log U⌉₊ := ⟨_, rfl⟩
  have hKge : 2 * Real.log U ≤ K := by rw [hKdef]; exact Nat.le_ceil _
  have hKle : (K : ℝ) < 2 * Real.log U + 1 := by
    rw [hKdef]; exact Nat.ceil_lt_add_one (by linarith)
  have hUK : U ≤ 2 ^ K := by
    have h : Real.log U ≤ Real.log ((2 : ℝ) ^ K) := by
      rw [Real.log_pow]
      nlinarith [mul_nonneg (sub_nonneg.mpr hKge) (by linarith : (0 : ℝ) ≤ Real.log 2),
        mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log U)
          (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)]
    exact (Real.log_le_log_iff hU0 (by positivity)).mp h
  have hRle : U ^ DetectorDef.r' ≤ U ^ DetectorDef.qExp * 2 ^ K := by
    have e : U ^ DetectorDef.r' = U ^ DetectorDef.qExp * U ^ (DetectorDef.r' - DetectorDef.qExp) := by
      rw [← Real.rpow_add hU0]
      congr 1
      ring
    have h2 : U ^ (DetectorDef.r' - DetectorDef.qExp) ≤ U := by
      calc U ^ (DetectorDef.r' - DetectorDef.qExp) ≤ U ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith)
              (by norm_num [DetectorDef.r', DetectorDef.qExp])
        _ = U := Real.rpow_one U
    rw [e]
    calc U ^ DetectorDef.qExp * U ^ (DetectorDef.r' - DetectorDef.qExp)
        ≤ U ^ DetectorDef.qExp * U := mul_le_mul_of_nonneg_left h2 ha0pos.le
      _ ≤ U ^ DetectorDef.qExp * 2 ^ K := mul_le_mul_of_nonneg_left hUK ha0pos.le
  have hB0 : (0 : ℝ) ≤ (1 / 12 : ℝ) / Real.log U := by
    apply div_nonneg (by norm_num)
    linarith
  by_contra hcon
  have hBd : ∀ N y : ℝ, U ^ DetectorDef.qExp ≤ N → N ≤ U ^ DetectorDef.r' → N ≤ y → y ≤ 2 * N →
      y ≤ U ^ DetectorDef.r' → ‖Q F U γ ω.character N y‖ ≤ (1 / 12 : ℝ) / Real.log U := by
    intro N y h1 h2 h3 h4 h5
    by_contra hlt
    push_neg at hlt
    apply hcon
    refine ⟨N, y, by linarith, h2, h3, h4, ?_⟩
    rw [prefixSum_eq_Q U γ ω.character N y h5]
    exact hlt.le
  have hfin := dyad (U ^ DetectorDef.qExp) (U ^ DetectorDef.r') ((1 / 12 : ℝ) / Real.log U)
    (Q F U γ ω.character) ha0pos hB0 (fun N y z h1 h2 => Q_add U γ ω.character N y z h1 h2)
    (fun N y h => Q_nil U γ ω.character N y h) hBd K y' (hy'R.trans hRle) hy'R
  have h4 : (K : ℝ) * ((1 / 12 : ℝ) / Real.log U) ≤ (3 * Real.log U) * ((1 / 12 : ℝ) / Real.log U) :=
    mul_le_mul_of_nonneg_right (by linarith) hB0
  have h5 : (3 * Real.log U) * ((1 / 12 : ℝ) / Real.log U) = 1 / 4 := by
    have : Real.log U ≠ 0 := by linarith
    field_simp
    norm_num
  linarith

theorem detector_prefix (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      ∀ u ∈ exceptionalSet D ρ U, ∀ s : ℂ, IsLZero (D.omega u) s → σ₀ ≤ s.re → s.re ≤ 1 →
        |s.im| ≤ 4 * U ^ ρ →
        ∃ N y : ℝ, U ^ DetectorDef.qExp / 2 < N ∧ N ≤ U ^ DetectorDef.r' ∧ N ≤ y ∧ y ≤ 2 * N ∧
          c₁ / Real.log U ≤ ‖prefixSum F U (D.omega u).character s.im N y‖ := by
  obtain ⟨_, _, _, _, _, hspec⟩ := hρ
  obtain ⟨U₁, hU₁, hH⟩ := hspec (1 / 4) (by norm_num)
  obtain ⟨U₂, hU₂, hT⟩ := DetectorTail.smoothedTail_tendsto_zero (F := F) (1 / 10) (by norm_num)
  refine ⟨1 / 12, by norm_num, max (max U₁ U₂) 10, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro U hU u hu s hs hσ hs1 hγ
  have hUa : U₁ ≤ U := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hU
  have hUb : U₂ ≤ U := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hU
  have hUc : 10 ≤ U := le_trans (le_max_right _ _) hU
  exact core U s.re s.im (D.omega u) hUc hσ (hH U hUa u hu s hs hσ hs1 hγ)
    (hT U s.re s.im (D.omega u) hUb hσ hs1)

end

end DedekindZetaZeroFree.Quantitative.DetectorPrefix

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.Poisson.Exponents
section






namespace DedekindZetaZeroFree.Quantitative.DetectorExponentBookkeeping

open DedekindZetaZeroFree.Quantitative.DetectorDef

theorem log_rpow_le (k δ : ℝ) (hk : 0 < k) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U → Real.log U ^ k ≤ C * U ^ δ := by
  refine ⟨(k / δ) ^ k, by positivity, fun U hU => ?_⟩
  have hU0 : 0 ≤ U := by linarith
  have hL : 0 ≤ Real.log U := Real.log_nonneg hU
  have hkd : 0 < δ / k := by positivity
  have h1 : Real.log U ≤ U ^ (δ / k) / (δ / k) := Real.log_le_rpow_div hU0 hkd
  have e1 : δ / k * k = δ := div_mul_cancel₀ δ hk.ne'
  have e2 : k / δ = (δ / k)⁻¹ := (inv_div δ k).symm
  calc Real.log U ^ k ≤ (U ^ (δ / k) / (δ / k)) ^ k := Real.rpow_le_rpow hL h1 hk.le
    _ = (U ^ (δ / k)) ^ k / (δ / k) ^ k :=
        Real.div_rpow (Real.rpow_nonneg hU0 _) hkd.le k
    _ = U ^ δ / (δ / k) ^ k := by rw [← Real.rpow_mul hU0, e1]
    _ = (k / δ) ^ k * U ^ δ := by
        rw [e2, Real.inv_rpow hkd.le]
        ring

theorem boundB (U M e : ℝ) (hU : 1 ≤ U) (hM1 : U ^ (9 / 5 : ℝ) / 2 ≤ M)
    (hM2 : M ≤ 2 * U ^ (21 / 8 : ℝ)) (he : e = -(75999 / 100000)) :
    (M + U ^ 2) * M ^ e ≤ 4 * U ^ (63203 / 100000 : ℝ) := by
  have hU0 : 0 < U := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM1
  have he0 : e ≤ 0 := by rw [he]; norm_num

  have h1 : M ^ e ≤ (U ^ (9 / 5 : ℝ) / 2) ^ e :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hM1 he0
  have h2 : (U ^ (9 / 5 : ℝ) / 2) ^ e = U ^ (9 / 5 * e) * 2 ^ (-e) := by
    rw [Real.div_rpow (Real.rpow_nonneg hU0.le _) (by norm_num), ← Real.rpow_mul hU0.le,
      Real.rpow_neg (by norm_num), div_eq_mul_inv]
  have h3 : (2 : ℝ) ^ (-e) ≤ 2 := by
    calc (2 : ℝ) ^ (-e) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [he]; norm_num)
      _ = 2 := Real.rpow_one 2
  have hMe : M ^ e ≤ 2 * U ^ (9 / 5 * e) := by
    calc M ^ e ≤ U ^ (9 / 5 * e) * 2 ^ (-e) := h2 ▸ h1
      _ ≤ U ^ (9 / 5 * e) * 2 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hU0.le _)
      _ = 2 * U ^ (9 / 5 * e) := by ring

  have t1 : M * M ^ e ≤ 2 * U ^ (63203 / 100000 : ℝ) := by
    have a1 : M * M ^ e = M ^ (1 + e) := by rw [Real.rpow_add hMpos, Real.rpow_one]
    have he1 : 0 ≤ 1 + e := by rw [he]; norm_num
    have a2 : M ^ (1 + e) ≤ (2 * U ^ (21 / 8 : ℝ)) ^ (1 + e) :=
      Real.rpow_le_rpow hMpos.le hM2 he1
    have a3 : (2 * U ^ (21 / 8 : ℝ)) ^ (1 + e) = 2 ^ (1 + e) * U ^ (21 / 8 * (1 + e)) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hU0.le _), ← Real.rpow_mul hU0.le]
    have a4 : (2 : ℝ) ^ (1 + e) ≤ 2 := by
      calc (2 : ℝ) ^ (1 + e) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [he]; norm_num)
        _ = 2 := Real.rpow_one 2
    have a5 : U ^ (21 / 8 * (1 + e)) ≤ U ^ (63203 / 100000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hU (by rw [he]; norm_num)
    rw [a1]
    calc M ^ (1 + e) ≤ 2 ^ (1 + e) * U ^ (21 / 8 * (1 + e)) := a3 ▸ a2
      _ ≤ 2 * U ^ (63203 / 100000 : ℝ) :=
        mul_le_mul a4 a5 (Real.rpow_nonneg hU0.le _) (by norm_num)

  have t2 : U ^ 2 * M ^ e ≤ 2 * U ^ (63203 / 100000 : ℝ) := by
    have b1 : U ^ 2 = U ^ (2 : ℝ) := (Real.rpow_two U).symm
    have b2 : U ^ (2 : ℝ) * U ^ (9 / 5 * e) = U ^ (2 + 9 / 5 * e) :=
      (Real.rpow_add hU0 _ _).symm
    have b3 : U ^ (2 + 9 / 5 * e) ≤ U ^ (63203 / 100000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hU (by rw [he]; norm_num)
    calc U ^ 2 * M ^ e ≤ U ^ 2 * (2 * U ^ (9 / 5 * e)) :=
          mul_le_mul_of_nonneg_left hMe (by positivity)
      _ = 2 * (U ^ (2 : ℝ) * U ^ (9 / 5 * e)) := by rw [b1]; ring
      _ = 2 * U ^ (2 + 9 / 5 * e) := by rw [b2]
      _ ≤ 2 * U ^ (63203 / 100000 : ℝ) := by linarith
  calc (M + U ^ 2) * M ^ e = M * M ^ e + U ^ 2 * M ^ e := by ring
    _ ≤ 4 * U ^ (63203 / 100000 : ℝ) := by linarith

theorem boundC (U M : ℝ) (hU : 1 ≤ U) (hMpos : 0 < M) (hM2 : M ≤ 2 * U ^ (21 / 8 : ℝ)) :
    (M * U) ^ (1 / 100000 : ℝ) ≤ 2 * U ^ ((21 / 8 + 1) / 100000 : ℝ) := by
  have hU0 : 0 < U := by linarith
  have h1 : M * U ≤ 2 * U ^ (21 / 8 + 1 : ℝ) := by
    rw [Real.rpow_add_one hU0.ne']
    have := mul_le_mul_of_nonneg_right hM2 hU0.le
    linarith
  have h2 : (2 : ℝ) ^ (1 / 100000 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 100000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h3 : (21 / 8 + 1 : ℝ) * (1 / 100000) = (21 / 8 + 1) / 100000 := by ring
  calc (M * U) ^ (1 / 100000 : ℝ) ≤ (2 * U ^ (21 / 8 + 1 : ℝ)) ^ (1 / 100000 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ = 2 ^ (1 / 100000 : ℝ) * (U ^ (21 / 8 + 1 : ℝ)) ^ (1 / 100000 : ℝ) :=
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hU0.le _)
    _ = 2 ^ (1 / 100000 : ℝ) * U ^ ((21 / 8 + 1 : ℝ) * (1 / 100000)) := by
        rw [← Real.rpow_mul hU0.le]
    _ = 2 ^ (1 / 100000 : ℝ) * U ^ ((21 / 8 + 1) / 100000 : ℝ) := by rw [h3]
    _ ≤ 2 * U ^ ((21 / 8 + 1) / 100000 : ℝ) :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hU0.le _)

theorem boundD (U M Clog : ℝ) (hClog : 0 ≤ Clog) (hU : 8 ≤ U) (hL2 : 2 ≤ Real.log U)
    (hM4 : 4 ≤ M) (hM2 : M ≤ 2 * U ^ (21 / 8 : ℝ)) :
    Real.log (2 * M) ^ Clog ≤ 6 ^ Clog * Real.log U ^ Clog := by
  have hU0 : 0 < U := by linarith
  have hlog0 : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
  have h1 : Real.log (2 * M) ≤ 6 * Real.log U := by
    have h2 : 2 * M ≤ 4 * U ^ (21 / 8 : ℝ) := by linarith
    have h3 : Real.log (2 * M) ≤ Real.log (4 * U ^ (21 / 8 : ℝ)) :=
      Real.log_le_log (by linarith) h2
    have h4 : Real.log (4 * U ^ (21 / 8 : ℝ)) = Real.log 4 + 21 / 8 * Real.log U := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hU0 _).ne', Real.log_rpow hU0]
    have h5 : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  calc Real.log (2 * M) ^ Clog ≤ (6 * Real.log U) ^ Clog := Real.rpow_le_rpow hlog0 h1 hClog
    _ = 6 ^ Clog * Real.log U ^ Clog := Real.mul_rpow (by norm_num) (by linarith)

theorem detector_exponent_bookkeeping (c₁ Cs Ce Clog ρ : ℝ) (hc₁ : 0 < c₁) (hCs : 0 < Cs)
    (hCe : 0 < Ce) (hClog : 0 ≤ Clog) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 10000) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ U₂ : ℝ, 8 ≤ U₂ ∧ ∀ U : ℝ, U₂ ≤ U → ∀ M : ℝ,
      U ^ qExp / 2 ≤ M → M ≤ 2 * U ^ r' →
      (6 * Real.log U) * ((3 * Real.log U / c₁) ^ 2 *
        (Cs * (4 * U ^ ρ + 1) * (M + U ^ 2) * (M * U) ^ (1 / 100000 : ℝ) *
          Real.log (2 * M) ^ Clog * (Ce * M ^ (1 - 2 * σ₀ + 1 / 100000)))) ≤
        C₂ * U ^ DetectorDef.α := by
  have hr : r' = 21 / 8 := rfl
  have hq : qExp = 9 / 5 := rfl
  have hσ : σ₀ = 22 / 25 := rfl
  have hα : DetectorDef.α = 317 / 500 := rfl
  obtain ⟨CL, hCL, hLb⟩ := log_rpow_le (3 + Clog) (1 / 1000) (by linarith) (by norm_num)
  have hKc : 0 < 54 / c₁ ^ 2 * Cs * Ce := by positivity
  refine ⟨54 / c₁ ^ 2 * Cs * Ce * 40 * 6 ^ Clog * CL, by positivity, 8, le_rfl, ?_⟩
  intro U hU M hM1 hM2
  rw [hq] at hM1
  rw [hr] at hM2
  rw [hα]
  have hU1 : 1 ≤ U := by linarith
  have hU0 : 0 < U := by linarith
  have hL2 : 2 ≤ Real.log U := by
    have h1 : Real.log 8 ≤ Real.log U := Real.log_le_log (by norm_num) hU
    have h2 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have h3 := Real.log_two_gt_d9
    linarith
  have hLpos : 0 < Real.log U := by linarith
  have hUq : U ≤ U ^ (9 / 5 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hU1 (show (1 : ℝ) ≤ 9 / 5 by norm_num)
    rwa [Real.rpow_one] at this
  have hM4 : 4 ≤ M := by linarith
  have hMpos : 0 < M := by linarith
  have hA : 4 * U ^ ρ + 1 ≤ 5 * U ^ ρ := by
    have := Real.one_le_rpow hU1 hρ0.le
    linarith
  have hB := boundB U M (1 - 2 * σ₀ + 1 / 100000) hU1 hM1 hM2 (by rw [hσ]; norm_num)
  have hC := boundC U M hU1 hMpos hM2
  have hD := boundD U M Clog hClog hU hL2 hM4 hM2
  have hUρ : 0 ≤ U ^ ρ := Real.rpow_nonneg hU0.le _
  have hUβ : 0 ≤ U ^ (63203 / 100000 : ℝ) := Real.rpow_nonneg hU0.le _
  have hUγ : 0 ≤ U ^ ((21 / 8 + 1) / 100000 : ℝ) := Real.rpow_nonneg hU0.le _
  have hLC : 0 ≤ 6 ^ Clog * Real.log U ^ Clog :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hLpos.le _)
  have hApos : 0 ≤ 4 * U ^ ρ + 1 := by linarith
  have hBnn : 0 ≤ (M + U ^ 2) * M ^ (1 - 2 * σ₀ + 1 / 100000) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hMpos.le _)
  have hCnn : 0 ≤ (M * U) ^ (1 / 100000 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hprod : (4 * U ^ ρ + 1) * ((M + U ^ 2) * M ^ (1 - 2 * σ₀ + 1 / 100000)) *
        (M * U) ^ (1 / 100000 : ℝ) * Real.log (2 * M) ^ Clog ≤
      (5 * U ^ ρ) * (4 * U ^ (63203 / 100000 : ℝ)) *
        (2 * U ^ ((21 / 8 + 1) / 100000 : ℝ)) * (6 ^ Clog * Real.log U ^ Clog) := by
    refine mul_le_mul (mul_le_mul (mul_le_mul hA hB hBnn (by positivity)) hC hCnn
      (by positivity)) hD (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (by positivity)
  have hLL : Real.log U ^ 3 * Real.log U ^ Clog = Real.log U ^ (3 + Clog) := by
    rw [Real.rpow_add hLpos, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hLb' := hLb U hU1
  have hP : U ^ ρ * U ^ (63203 / 100000 : ℝ) * U ^ ((21 / 8 + 1) / 100000 : ℝ) *
      U ^ (1 / 1000 : ℝ) ≤ U ^ (317 / 500 : ℝ) := by
    rw [← Real.rpow_add hU0, ← Real.rpow_add hU0, ← Real.rpow_add hU0]
    exact Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)
  have hL3 : 0 ≤ Real.log U ^ 3 := by positivity
  calc (6 * Real.log U) * ((3 * Real.log U / c₁) ^ 2 *
        (Cs * (4 * U ^ ρ + 1) * (M + U ^ 2) * (M * U) ^ (1 / 100000 : ℝ) *
          Real.log (2 * M) ^ Clog * (Ce * M ^ (1 - 2 * σ₀ + 1 / 100000))))
      = (54 / c₁ ^ 2 * Cs * Ce) * (Real.log U ^ 3 *
        ((4 * U ^ ρ + 1) * ((M + U ^ 2) * M ^ (1 - 2 * σ₀ + 1 / 100000)) *
        (M * U) ^ (1 / 100000 : ℝ) * Real.log (2 * M) ^ Clog)) := by ring
    _ ≤ (54 / c₁ ^ 2 * Cs * Ce) * (Real.log U ^ 3 *
        ((5 * U ^ ρ) * (4 * U ^ (63203 / 100000 : ℝ)) *
        (2 * U ^ ((21 / 8 + 1) / 100000 : ℝ)) * (6 ^ Clog * Real.log U ^ Clog))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hL3) hKc.le
    _ = (54 / c₁ ^ 2 * Cs * Ce * 40 * 6 ^ Clog) * (Real.log U ^ (3 + Clog) *
        (U ^ ρ * U ^ (63203 / 100000 : ℝ) * U ^ ((21 / 8 + 1) / 100000 : ℝ))) := by
        rw [← hLL]; ring
    _ ≤ (54 / c₁ ^ 2 * Cs * Ce * 40 * 6 ^ Clog) * ((CL * U ^ (1 / 1000 : ℝ)) *
        (U ^ ρ * U ^ (63203 / 100000 : ℝ) * U ^ ((21 / 8 + 1) / 100000 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLb' (by positivity))
          (by positivity)
    _ = (54 / c₁ ^ 2 * Cs * Ce * 40 * 6 ^ Clog * CL) * (U ^ ρ * U ^ (63203 / 100000 : ℝ) *
        U ^ ((21 / 8 + 1) / 100000 : ℝ) * U ^ (1 / 1000 : ℝ)) := by ring
    _ ≤ (54 / c₁ ^ 2 * Cs * Ce * 40 * 6 ^ Clog * CL) * U ^ (317 / 500 : ℝ) :=
        mul_le_mul_of_nonneg_left hP (by positivity)

end DedekindZetaZeroFree.Quantitative.DetectorExponentBookkeeping

end
