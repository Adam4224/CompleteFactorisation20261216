-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0678
public import DZ436.P0685
public import DZ436.P0645
public import DZ436.P0683
public import DZ436.P0684
public import DZ436.P0686
public import DZ436.P0302

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllFrequencies.LargeFrequencyShift
section








namespace DedekindZetaZeroFree.Quantitative.RawLargeRowShift31

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory Set Filter Complex
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawFixed.FixedData
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

theorem rawKernel_analytic_z (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) (ξ w : ℂ) (hξ : ξ.re = 4) (hw : w.re = 4) :
    AnalyticOnNhd ℂ (fun z : ℂ => rawKernel D u ξ w z Z) {z : ℂ | 1 / 6 < z.re} :=
  DedekindZetaZeroFree.Quantitative.RawLargeZControls31.rawKernel_analytic_z D u hu Z hZ ξ w hξ hw

theorem rawKernel_majorant_right (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℝ × ℝ × ℝ → ℝ, Integrable g ∧ (∀ p, 0 ≤ g p) ∧
      ∀ (u : Frequency D.recipe), u ≠ principalFrequency D.recipe →
      ∀ (Z : ℝ), 2 ≤ Z → ∀ σ ∈ Icc (2 : ℝ) Scales.tailShift, ∀ t : ℝ × ℝ × ℝ,
        ‖rawKernel D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
            ((σ : ℂ) + (t.2.2 : ℂ) * I) Z‖ ≤
          Z ^ (Scales.kernelExponent 4 4 σ) * frequencyNorm D.recipe u ^ (-σ + ε) * g t := by
  obtain ⟨C, hC, H⟩ := DedekindZetaZeroFree.Quantitative.RawLargeZControls31.rawKernel_product_majorant D ε hε
  have h1 : Integrable (fun x : ℝ => ((1 + |x|) ^ 2)⁻¹) := by
    have := integrable_one_add_norm (μ := volume) (E := ℝ) (r := 2) (by norm_num)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs]
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
  have hG : Integrable (fun p : ℝ × ℝ × ℝ =>
      ((1 + |p.1|) ^ 2)⁻¹ * (((1 + |p.2.1|) ^ 2)⁻¹ * ((1 + |p.2.2|) ^ 2)⁻¹)) := by
    have h2 : Integrable (fun q : ℝ × ℝ => ((1 + |q.1|) ^ 2)⁻¹ * ((1 + |q.2|) ^ 2)⁻¹)
        (volume.prod volume) := Integrable.mul_prod h1 h1
    exact Integrable.mul_prod h1 h2
  refine ⟨fun p => C * (((1 + |p.1|) ^ 2)⁻¹ * (((1 + |p.2.1|) ^ 2)⁻¹ * ((1 + |p.2.2|) ^ 2)⁻¹)),
    hG.const_mul C, fun p => mul_nonneg hC.le (by positivity), fun u hu Z hZ σ hσ t => ?_⟩
  have e1 : ((4 : ℂ) + (t.1 : ℂ) * I).im = t.1 := by simp
  have e2 : ((4 : ℂ) + (t.2.1 : ℂ) * I).im = t.2.1 := by simp
  have e3 : ((σ : ℂ) + (t.2.2 : ℂ) * I).im = t.2.2 := by simp
  have key := H u hu Z hZ σ hσ ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
    ((σ : ℂ) + (t.2.2 : ℂ) * I) (by simp) (by simp) (by simp)
  rw [e1, e2, e3] at key
  dsimp only
  refine key.trans (le_of_eq ?_)
  ring

theorem rawKernel_integrable_line (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 2 ≤ Z) (ξ w : ℂ) (hξ : ξ.re = 4) (hw : w.re = 4) (σ : ℝ)
    (hσ : σ ∈ Icc (2 : ℝ) Scales.tailShift) :
    Integrable (fun t : ℝ => rawKernel D u ξ w ((σ : ℂ) + (t : ℂ) * I) Z) :=
  DedekindZetaZeroFree.Quantitative.RawLargeZControls31.rawKernel_integrable_line D u hu Z hZ ξ w hξ hw σ hσ

theorem rawKernel_horizontal_tendsto_zero (u : Frequency D.recipe)
    (hu : u ≠ principalFrequency D.recipe) (Z : ℝ) (hZ : 2 ≤ Z) (ξ w : ℂ) (hξ : ξ.re = 4)
    (hw : w.re = 4) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in (2 : ℝ)..Scales.tailShift,
        rawKernel D u ξ w ((x : ℂ) + ((ε * T : ℝ) : ℂ) * I) Z) atTop (𝓝 0) :=
  DedekindZetaZeroFree.Quantitative.RawLargeZControls31.rawKernel_horizontal_tendsto_zero D u hu Z hZ ξ w hξ hw ε hε

theorem raw_z_shift (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 2 ≤ Z) (ξ w : ℂ) (hξ : ξ.re = 4) (hw : w.re = 4) :
    Iz D u ξ w 2 Z = Iz D u ξ w Scales.tailShift Z :=
  DedekindZetaZeroFree.Quantitative.RawLargeZControls31.Iz_shift_two_R D u hu Z hZ ξ w hξ hw

private lemma cvi_congr {σ : ℝ} {f g : ℂ → ℂ}
    (h : ∀ t : ℝ, f ((σ : ℂ) + (t : ℂ) * Complex.I) = g ((σ : ℂ) + (t : ℂ) * Complex.I)) :
    comparisonVerticalIntegral σ f = comparisonVerticalIntegral σ g := by
  unfold comparisonVerticalIntegral
  simp only [h]

theorem raw_Iwz_shift (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 2 ≤ Z) (ξ : ℂ) (hξ : ξ.re = 4) :
    Iwz D u ξ 4 2 Z = Iwz D u ξ 4 Scales.tailShift Z := by
  unfold Iwz
  refine cvi_congr (fun t => ?_)
  exact raw_z_shift D u hu Z hZ ξ _ hξ (by simp)

theorem raw_initialRowIntegral_shift (u : Frequency D.recipe)
    (hu : u ≠ principalFrequency D.recipe) (Z : ℝ) (hZ : 2 ≤ Z) :
    initialRowIntegral D u Z = triple D u 4 4 Scales.tailShift Z := by
  unfold initialRowIntegral triple
  refine cvi_congr (fun t => ?_)
  exact raw_Iwz_shift D u hu Z hZ _ (by simp)

theorem raw_large_triple_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Frequency D.recipe), u ≠ principalFrequency D.recipe →
      ∀ (Z : ℝ), 2 ≤ Z →
      Integrable (fun t : ℝ × ℝ × ℝ =>
        rawKernel D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
          (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) Z) ∧
      ∫ t : ℝ × ℝ × ℝ, ‖rawKernel D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
          (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) Z‖ ≤
        C * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) *
          frequencyNorm D.recipe u ^ (-Scales.tailShift + ε) := by
  obtain ⟨C, hC, H⟩ := DedekindZetaZeroFree.Quantitative.RawLargeZControls31.triple_norm_le D ε hε
  refine ⟨C, hC, fun u hu Z hZ => ?_⟩
  obtain ⟨h1, h2⟩ := H u hu Z hZ
  refine ⟨h1, h2.trans ?_⟩
  have hZ0 : 0 < Z := by linarith
  have hE : Z ^ (Scales.kernelExponent 4 4 Scales.tailShift) ≤ Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    unfold Scales.kernelExponent Scales.xExponent Scales.yExponent Scales.smoothingExponent
    linarith
  have hq : 0 ≤ frequencyNorm D.recipe u ^ (-Scales.tailShift + ε) :=
    Real.rpow_nonneg (by linarith [RawFrequencyCount.one_le_frequencyNorm D.recipe u]) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hC.le) hq

private lemma iter_triple (g : ℝ → ℝ → ℝ → ℂ)
    (hg : MeasureTheory.Integrable (fun t : ℝ × ℝ × ℝ => g t.1 t.2.1 t.2.2)) :
    ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, g a b c = ∫ t : ℝ × ℝ × ℝ, g t.1 t.2.1 t.2.2 := by
  have h1 : ∀ᵐ a : ℝ ∂MeasureTheory.volume,
      MeasureTheory.Integrable (fun y : ℝ × ℝ => g a y.1 y.2) MeasureTheory.volume :=
    MeasureTheory.Integrable.prod_right_ae hg
  calc ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, g a b c
      = ∫ a : ℝ, ∫ y : ℝ × ℝ, g a y.1 y.2 := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [h1] with a ha
        exact (MeasureTheory.integral_prod (fun y : ℝ × ℝ => g a y.1 y.2) ha).symm
    _ = ∫ t : ℝ × ℝ × ℝ, g t.1 t.2.1 t.2.2 :=
        (MeasureTheory.integral_prod (fun t : ℝ × ℝ × ℝ => g t.1 t.2.1 t.2.2) hg).symm

theorem raw_large_row_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Frequency D.recipe), u ≠ principalFrequency D.recipe →
      ∀ (Z : ℝ), 2 ≤ Z →
        initialRowIntegral D u Z = triple D u 4 4 Scales.tailShift Z ∧
        ‖initialRowIntegral D u Z‖ ≤
          C * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) *
            frequencyNorm D.recipe u ^ (-Scales.tailShift + ε) := by
  obtain ⟨C0, hC0, H⟩ := raw_large_triple_bound D ε hε
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ‖(2 * (Real.pi : ℂ))⁻¹‖ *
      (‖(2 * (Real.pi : ℂ))⁻¹‖ * ‖(2 * (Real.pi : ℂ))⁻¹‖) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨(A + 1) * C0, by positivity, fun u hu Z hZ => ⟨raw_initialRowIntegral_shift D u hu Z hZ, ?_⟩⟩
  obtain ⟨hint, hb⟩ := H u hu Z hZ
  rw [raw_initialRowIntegral_shift D u hu Z hZ]
  have h := iter_triple (fun a b c => rawKernel D u ((4 : ℂ) + (a : ℂ) * Complex.I)
    ((4 : ℂ) + (b : ℂ) * Complex.I) (((Scales.tailShift : ℝ) : ℂ) + (c : ℂ) * Complex.I) Z) hint
  have hval : triple D u 4 4 Scales.tailShift Z =
      (2 * (Real.pi : ℂ))⁻¹ * ((2 * (Real.pi : ℂ))⁻¹ * ((2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ × ℝ × ℝ,
          rawKernel D u ((4 : ℂ) + (t.1 : ℂ) * Complex.I) ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
            (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * Complex.I) Z)) := by
    rw [← h]
    simp only [triple, Iwz, Iz, comparisonVerticalIntegral, MeasureTheory.integral_const_mul,
      Complex.ofReal_ofNat]
  rw [hval]
  simp only [norm_mul]
  have h1 := (MeasureTheory.norm_integral_le_integral_norm _).trans hb
  have hn : 0 ≤ ‖(2 * (Real.pi : ℂ))⁻¹‖ := norm_nonneg _
  have hB : 0 ≤ C0 * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) *
      frequencyNorm D.recipe u ^ (-Scales.tailShift + ε) := by
    have := hb
    exact le_trans (MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)) this
  calc ‖(2 * (Real.pi : ℂ))⁻¹‖ * (‖(2 * (Real.pi : ℂ))⁻¹‖ * (‖(2 * (Real.pi : ℂ))⁻¹‖ *
        ‖∫ t : ℝ × ℝ × ℝ, rawKernel D u ((4 : ℂ) + (t.1 : ℂ) * Complex.I)
          ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
          (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * Complex.I) Z‖))
      = A * ‖∫ t : ℝ × ℝ × ℝ, rawKernel D u ((4 : ℂ) + (t.1 : ℂ) * Complex.I)
          ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
          (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * Complex.I) Z‖ := by rw [hA]; ring
    _ ≤ A * (C0 * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) *
          frequencyNorm D.recipe u ^ (-Scales.tailShift + ε)) := mul_le_mul_of_nonneg_left h1 hA0
    _ ≤ (A + 1) * (C0 * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) *
          frequencyNorm D.recipe u ^ (-Scales.tailShift + ε)) :=
        mul_le_mul_of_nonneg_right (by linarith) hB
    _ = _ := by ring

theorem raw_rows_large (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      Summable (fun u : {u : Frequency D.recipe //
          u ≠ principalFrequency D.recipe ∧ Z ^ Scales.largeCutoffExponent < frequencyNorm D.recipe u} =>
        ‖initialRowIntegral D u.1 Z‖) ∧
      ‖∑' u : {u : Frequency D.recipe //
          u ≠ principalFrequency D.recipe ∧ Z ^ Scales.largeCutoffExponent < frequencyNorm D.recipe u},
        initialRowIntegral D u.1 Z‖ ≤ C * Z ^ (Scales.mainExponent - 1481 / 2500 + ε) := by
  set ε₀ : ℝ := min ε 1 with hε₀def
  have hε₀ : 0 < ε₀ := lt_min hε one_pos
  have hε₀ε : ε₀ ≤ ε := min_le_left _ _
  have hRv : Scales.tailShift = 50000 := by norm_num [Scales.tailShift]
  obtain ⟨Cr, hCr, Hr⟩ := raw_large_row_bound D ε₀ hε₀
  obtain ⟨K, hK, hcount⟩ := DedekindZetaZeroFree.Quantitative.RawFrequencyCount.fixedData_frequency_count_lt D
  have hfin : ∀ Y : ℝ, {u : Frequency D.recipe | frequencyNorm D.recipe u ≤ Y}.Finite :=
    fun Y => (hcount (max Y 1 + 1) (by linarith [le_max_right Y 1])).1.subset
      (fun u hu => lt_of_le_of_lt (le_trans (show frequencyNorm D.recipe u ≤ Y from hu)
        (le_max_left Y 1)) (lt_add_one _))
  have hK' : ∀ Y : ℝ, 1 ≤ Y → (({u : Frequency D.recipe | frequencyNorm D.recipe u ≤ Y} :
      Set (Frequency D.recipe)).ncard : ℝ) ≤ (2 * K) * Y := by
    intro Y hY
    have hsub : {u : Frequency D.recipe | frequencyNorm D.recipe u ≤ Y} ⊆
        {u : Frequency D.recipe | frequencyNorm D.recipe u < Y + 1} :=
      fun u hu => lt_of_le_of_lt (show frequencyNorm D.recipe u ≤ Y from hu) (lt_add_one _)
    have h1 := (hcount (Y + 1) (by linarith)).2
    have h2 : ({u : Frequency D.recipe | frequencyNorm D.recipe u ≤ Y} :
        Set (Frequency D.recipe)).ncard ≤
        ({u : Frequency D.recipe | frequencyNorm D.recipe u < Y + 1} :
          Set (Frequency D.recipe)).ncard :=
      Set.ncard_le_ncard hsub (hcount (Y + 1) (by linarith)).1
    have h3 : ((({u : Frequency D.recipe | frequencyNorm D.recipe u ≤ Y} :
        Set (Frequency D.recipe)).ncard : ℕ) : ℝ) ≤
        ((({u : Frequency D.recipe | frequencyNorm D.recipe u < Y + 1} :
          Set (Frequency D.recipe)).ncard : ℕ) : ℝ) := by exact_mod_cast h2
    nlinarith [mul_nonneg hK.le (sub_nonneg.2 hY)]
  have hε₀1 : ε₀ ≤ 1 := min_le_right _ _
  have hp : (1 : ℝ) < Scales.tailShift - ε₀ := by rw [hRv]; linarith
  obtain ⟨Ct, hCt, Ht⟩ := FrequencyPowerTails.tail_dominated (frequencyNorm D.recipe)
    (Scales.tailShift - ε₀) (2 * K) hp hfin hK'
  refine ⟨Cr * Ct, mul_pos hCr hCt, fun Z hZ => ?_⟩
  have hZ0 : 0 < Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hX : 1 ≤ Z ^ Scales.largeCutoffExponent := Real.one_le_rpow hZ1 (by norm_num [Scales.largeCutoffExponent])
  have hB : 0 ≤ Cr * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) :=
    (mul_pos hCr (Real.rpow_pos_of_pos hZ0 _)).le
  have hsum := Ht (Z ^ Scales.largeCutoffExponent) hX _ hB
    {u : Frequency D.recipe | u ≠ principalFrequency D.recipe ∧ Z ^ Scales.largeCutoffExponent < frequencyNorm D.recipe u}
    (fun u => ‖initialRowIntegral D u Z‖)
    (fun u hu => hu.2)
    (fun u hu => by
      refine ⟨norm_nonneg _, ?_⟩
      have hr := Hr u hu.1 Z hZ
      have hneg : -Scales.tailShift + ε₀ = -(Scales.tailShift - ε₀) := by ring
      rw [hneg] at hr
      calc ‖initialRowIntegral D u Z‖ ≤ Cr * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) *
            frequencyNorm D.recipe u ^ (-(Scales.tailShift - ε₀)) := hr.2
        _ = _ := by ring)
  refine ⟨hsum.1, ?_⟩
  have hpow : Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) *
      (Z ^ Scales.largeCutoffExponent) ^ (1 - (Scales.tailShift - ε₀)) ≤ Z ^ (Scales.mainExponent - 1481 / 2500 + ε) := by
    rw [← Real.rpow_mul hZ0.le, ← Real.rpow_add hZ0]
    apply Real.rpow_le_rpow_of_exponent_le hZ1
    unfold Scales.largeCutoffExponent Scales.mainExponent
    rw [hRv]
    linarith
  refine (norm_tsum_le_tsum_norm (f := fun u : ↥{u : Frequency D.recipe | u ≠
      principalFrequency D.recipe ∧ Z ^ Scales.largeCutoffExponent < frequencyNorm D.recipe u} =>
      initialRowIntegral D u.1 Z) hsum.1).trans (hsum.2.trans ?_)
  calc _ = (Cr * Ct) * (Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) *
      (Z ^ Scales.largeCutoffExponent) ^ (1 - (Scales.tailShift - ε₀))) := by ring
    _ ≤ (Cr * Ct) * Z ^ (Scales.mainExponent - 1481 / 2500 + ε) :=
        mul_le_mul_of_nonneg_left hpow (mul_pos hCr hCt).le

theorem raw_rows_large_contribution :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖∑' u : {u : Frequency D.recipe //
          u ≠ principalFrequency D.recipe ∧ Z ^ Scales.largeCutoffExponent < frequencyNorm D.recipe u},
        initialRowIntegral D u.1 Z‖ ≤ C * Z ^ (717 / 2000 : ℝ) := by
  obtain ⟨C, hC, h⟩ := raw_rows_large D (1 / 100) (by norm_num)
  refine ⟨C, hC, fun Z hZ => ?_⟩
  refine (h Z hZ).2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  norm_num [Scales.mainExponent]

end

end DedekindZetaZeroFree.Quantitative.RawLargeRowShift31

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.FrequencySumBound
section










namespace DedekindZetaZeroFree.Quantitative.RawOmittedRowsAssembly31

open DedekindZetaZeroFree
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawRowSumDefinitions31

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem large_norm_le (D : DedekindZetaZeroFree.Quantitative.FixedData S η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      Summable (fun u : ↥(largeSet D Z) =>
        ‖RawFixed.FixedData.initialRowIntegral D u.1 Z‖) ∧
      ∑' u : ↥(largeSet D Z), ‖RawFixed.FixedData.initialRowIntegral D u.1 Z‖ ≤
        C * Z ^ ((717 : ℝ) / 2000) := by
  obtain ⟨C0, hC0, H⟩ := RawLargeRowShift31.raw_large_row_bound D 1 one_pos
  obtain ⟨K, hK0, hK⟩ := RawFrequencyCount.frequency_count_lt D.recipe
  have hcount : ∀ Y : ℝ, 1 ≤ Y →
      ((({a : Frequency D.recipe | q D a ≤ Y}).ncard : ℕ) : ℝ) ≤ (2 * K) * Y := by
    intro Y hY
    have hsub : {a : Frequency D.recipe | q D a ≤ Y} ⊆
        {u : Frequency D.recipe | frequencyNorm D.recipe u < Y + 1} := by
      intro u hu
      have h1 : frequencyNorm D.recipe u ≤ Y := hu
      show frequencyNorm D.recipe u < Y + 1
      linarith
    have h1 := (hK (Y + 1) (by linarith)).1
    have h2 := (hK (Y + 1) (by linarith)).2
    calc ((({a : Frequency D.recipe | q D a ≤ Y}).ncard : ℕ) : ℝ)
        ≤ ((({u : Frequency D.recipe | frequencyNorm D.recipe u < Y + 1}).ncard : ℕ) : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hsub h1
      _ ≤ K * (Y + 1) := h2
      _ ≤ (2 * K) * Y := by nlinarith
  have hp : (1 : ℝ) < Scales.tailShift - 1 := by unfold Scales.tailShift; norm_num
  obtain ⟨Ct, hCt, ht⟩ := FrequencyPowerTails.tail_dominated (q D) (Scales.tailShift - 1) (2 * K) hp
    (fun Y => finite_q_le D Y) hcount
  refine ⟨C0 * Ct, mul_pos hC0 hCt, fun Z hZ => ?_⟩
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hZ1 : (1 : ℝ) ≤ Z := by linarith
  have hX : (1 : ℝ) ≤ Z ^ Scales.largeCutoffExponent :=
    Real.one_le_rpow hZ1 (by unfold Scales.largeCutoffExponent; norm_num)
  have hB : 0 ≤ C0 * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) := by positivity
  have hbound : ∀ a ∈ largeSet D Z,
      0 ≤ ‖RawFixed.FixedData.initialRowIntegral D a Z‖ ∧
      ‖RawFixed.FixedData.initialRowIntegral D a Z‖ ≤
        (C0 * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift)) *
          q D a ^ (-(Scales.tailShift - 1)) := by
    intro a ha
    refine ⟨norm_nonneg _, ?_⟩
    have h := (H a ha.1 Z hZ).2
    have hq : (-(Scales.tailShift - 1)) = -Scales.tailShift + 1 := by ring
    show _ ≤ _ * frequencyNorm D.recipe a ^ (-(Scales.tailShift - 1))
    rw [hq]
    exact h
  obtain ⟨hsum, hle⟩ := ht (Z ^ Scales.largeCutoffExponent) hX _ hB (largeSet D Z)
    (fun u => ‖RawFixed.FixedData.initialRowIntegral D u Z‖)
    (fun a ha => ha.2) (fun a ha => hbound a ha)
  have hcomb : C0 * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) * Ct *
      (Z ^ Scales.largeCutoffExponent) ^ (1 - (Scales.tailShift - 1)) =
      (C0 * Ct) * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift +
        Scales.largeCutoffExponent * (1 - (Scales.tailShift - 1))) := by
    have e1 : (Z ^ Scales.largeCutoffExponent) ^ (1 - (Scales.tailShift - 1)) =
        Z ^ (Scales.largeCutoffExponent * (1 - (Scales.tailShift - 1))) := (Real.rpow_mul hZ0.le _ _).symm
    have e2 : Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift +
        Scales.largeCutoffExponent * (1 - (Scales.tailShift - 1))) =
        Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) *
          Z ^ (Scales.largeCutoffExponent * (1 - (Scales.tailShift - 1))) := Real.rpow_add hZ0 _ _
    rw [e1, e2]
    ring
  have hfin : Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift +
      Scales.largeCutoffExponent * (1 - (Scales.tailShift - 1))) ≤ Z ^ ((717 : ℝ) / 2000) :=
    Real.rpow_le_rpow_of_exponent_le hZ1 (by unfold Scales.tailShift Scales.largeCutoffExponent; norm_num)
  refine ⟨hsum, ?_⟩
  calc ∑' u : ↥(largeSet D Z), ‖RawFixed.FixedData.initialRowIntegral D u.1 Z‖
      ≤ C0 * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) * Ct *
          (Z ^ Scales.largeCutoffExponent) ^ (1 - (Scales.tailShift - 1)) := hle
    _ = (C0 * Ct) * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift +
        Scales.largeCutoffExponent * (1 - (Scales.tailShift - 1))) := hcomb
    _ ≤ (C0 * Ct) * Z ^ ((717 : ℝ) / 2000) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)

theorem rawOmittedSum_bound (D : DedekindZetaZeroFree.Quantitative.FixedData S η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖PoissonFrequencyDecomposition.omittedSum D Z‖ ≤ C * Z ^ (717 / 2000 : ℝ) := by
  obtain ⟨A, ρ, hA, hconv, hρ, -⟩ := RawDetector31.detector_exists D
  obtain ⟨Cs, hCs, hs⟩ := RawSmallRowsSum31.smallRows_norm_tsum_le D
  obtain ⟨Ce, hCe, Ze, hZe, he⟩ :=
    RawExceptionalRowsSum31.exceptionalRows_norm_tsum_le D A ρ hA hconv hρ
  obtain ⟨Cg, hCg, Zg, hZg, hg⟩ := RawGoodRowsSum31.raw_good_rows_sum_abs D A ρ hA hconv hρ
  obtain ⟨Cl, hCl, hl⟩ := large_norm_le D
  have hbd : ∀ Z : ℝ, max Ze Zg ≤ Z →
      ‖PoissonFrequencyDecomposition.omittedSum D Z‖ ≤
        (Cs + Ce + Cg + Cl) * Z ^ ((717 : ℝ) / 2000) := by
    intro Z hZ
    have hZ2 : 2 ≤ Z := le_trans hZe (le_trans (le_max_left _ _) hZ)
    have hZe' : Ze ≤ Z := le_trans (le_max_left _ _) hZ
    have hZg' : Zg ≤ Z := le_trans (le_max_right _ _) hZ
    have hZpos : 0 < Z := by linarith
    obtain ⟨hsE, hE⟩ := he Z hZe'
    obtain ⟨hsG, hG⟩ := hg Z hZg'
    obtain ⟨hsS, hS⟩ := hs Z hZ2
    obtain ⟨hsL, hL⟩ := hl Z hZ2
    have hrow : ∀ u : Frequency D.recipe,
        RawInitialKernel31.rawinitialRowIntegral D u Z =
          RawFixed.FixedData.initialRowIntegral D u Z :=
      fun u => (RawInitialKernel31.initialRowIntegral_eq D u Z hZpos).symm
    rw [RawInitialKernel31.omittedSum_eq_twisted D Z hZpos]
    simp only [hrow]
    set G : Frequency D.recipe → ℝ := fun u => ‖RawFixed.FixedData.initialRowIntegral D u Z‖
      with hGdef
    have hG0 : ∀ u, 0 ≤ G u := fun u => norm_nonneg _
    set T : Set (Frequency D.recipe) := {u | u ≠ principalFrequency D.recipe} with hTdef
    set sm := smallSet D Z with hsmdef
    set ex := exceptionalMedium D ρ Z with hexdef
    set gd := goodMedium D ρ Z with hgdef
    set lg := largeSet D Z with hlgdef
    have key : ∀ u ∈ T, u ∈ sm ∨ u ∈ ex ∨ u ∈ gd ∨ u ∈ lg := by
      intro u hu
      have h1 : u ∈ {u : Frequency D.recipe | u ≠ principalFrequency D.recipe} := hu
      rw [nonprincipal_cover D Z] at h1
      rcases h1 with (h1 | h1) | h1
      · exact Or.inl h1
      · have h2 : u ∈ exceptionalMedium D ρ Z ∪ goodMedium D ρ Z := by
          rw [exceptional_good_union D ρ Z]; exact h1
        rcases h2 with h2 | h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h1))
    have hI : ∀ s : Set (Frequency D.recipe), ∀ u, 0 ≤ s.indicator G u :=
      fun s u => Set.indicator_nonneg (fun v _ => hG0 v) u
    have hcover : ∀ u, T.indicator G u ≤
        sm.indicator G u + ex.indicator G u + gd.indicator G u + lg.indicator G u := by
      intro u
      by_cases hu : u ∈ T
      · rcases key u hu with h | h | h | h
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem h]
          linarith [hI ex u, hI gd u, hI lg u]
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem h]
          linarith [hI sm u, hI gd u, hI lg u]
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem h]
          linarith [hI sm u, hI ex u, hI lg u]
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem h]
          linarith [hI sm u, hI ex u, hI gd u]
      · rw [Set.indicator_of_notMem hu]
        linarith [hI sm u, hI ex u, hI gd u, hI lg u]
    have hsmS : Summable (sm.indicator G) := (summable_subtype_iff_indicator).mp hsS
    have hexS : Summable (ex.indicator G) := (summable_subtype_iff_indicator).mp hsE
    have hgdS : Summable (gd.indicator G) := (summable_subtype_iff_indicator).mp hsG
    have hlgS : Summable (lg.indicator G) := (summable_subtype_iff_indicator).mp hsL
    have hsumFour : Summable (fun u => sm.indicator G u + ex.indicator G u + gd.indicator G u +
        lg.indicator G u) := ((hsmS.add hexS).add hgdS).add hlgS
    have hTS : Summable (T.indicator G) :=
      Summable.of_nonneg_of_le (fun u => hI T u) hcover hsumFour
    have hVS : Summable (fun f : TwistedProbeRowDefinitions.TwistedRow D => G f.val) := by
      refine Summable.of_nonneg_of_le (fun f => hG0 f.val) (fun f => ?_)
        (hTS.comp_injective Subtype.val_injective)
      have hmem : f.val ∈ T := RawInitialKernel31.twisted_ne_principal D f
      show G f.val ≤ T.indicator G f.val
      rw [Set.indicator_of_mem hmem]
    have hle1 : ∑' f : TwistedProbeRowDefinitions.TwistedRow D, G f.val ≤ ∑' u, T.indicator G u :=
      Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun c hc => hI T c)
        (fun f => by
          have hmem : f.val ∈ T := RawInitialKernel31.twisted_ne_principal D f
          show G f.val ≤ T.indicator G f.val
          rw [Set.indicator_of_mem hmem])
        hVS hTS
    have hS' : ∑' u : ↥sm, G u ≤ Cs * Z ^ ((717 : ℝ) / 2000) := hS
    have hE' : ∑' u : ↥ex, G u ≤ Ce * Z ^ ((717 : ℝ) / 2000) := hE
    have hG' : ∑' u : ↥gd, G u ≤ Cg * Z ^ ((717 : ℝ) / 2000) := hG
    have hL' : ∑' u : ↥lg, G u ≤ Cl * Z ^ ((717 : ℝ) / 2000) := hL
    have hT1 : ∑' u : ↥sm, G u = ∑' u, sm.indicator G u := tsum_subtype sm G
    have hT2 : ∑' u : ↥ex, G u = ∑' u, ex.indicator G u := tsum_subtype ex G
    have hT3 : ∑' u : ↥gd, G u = ∑' u, gd.indicator G u := tsum_subtype gd G
    have hT4 : ∑' u : ↥lg, G u = ∑' u, lg.indicator G u := tsum_subtype lg G
    have hsplit : ∑' u, (sm.indicator G u + ex.indicator G u + gd.indicator G u +
        lg.indicator G u) = ∑' u, sm.indicator G u + ∑' u, ex.indicator G u +
        ∑' u, gd.indicator G u + ∑' u, lg.indicator G u := by
      rw [Summable.tsum_add ((hsmS.add hexS).add hgdS) hlgS,
        Summable.tsum_add (hsmS.add hexS) hgdS, Summable.tsum_add hsmS hexS]
    have hmain : ∑' u, T.indicator G u ≤ ∑' u, sm.indicator G u + ∑' u, ex.indicator G u +
        ∑' u, gd.indicator G u + ∑' u, lg.indicator G u := by
      rw [← hsplit]
      exact hTS.tsum_le_tsum hcover hsumFour
    have hnormle : ‖∑' f : TwistedProbeRowDefinitions.TwistedRow D,
        RawFixed.FixedData.initialRowIntegral D f.val Z‖ ≤ ∑' f : TwistedProbeRowDefinitions.TwistedRow D, G f.val :=
      norm_tsum_le_tsum_norm (f := fun f : TwistedProbeRowDefinitions.TwistedRow D =>
        RawFixed.FixedData.initialRowIntegral D f.val Z) hVS
    have hfin : ∑' u, sm.indicator G u + ∑' u, ex.indicator G u +
        ∑' u, gd.indicator G u + ∑' u, lg.indicator G u ≤
        (Cs + Ce + Cg + Cl) * Z ^ ((717 : ℝ) / 2000) := by
      rw [← hT1, ← hT2, ← hT3, ← hT4]
      have : (Cs + Ce + Cg + Cl) * Z ^ ((717 : ℝ) / 2000) =
          Cs * Z ^ ((717 : ℝ) / 2000) + Ce * Z ^ ((717 : ℝ) / 2000) +
          Cg * Z ^ ((717 : ℝ) / 2000) + Cl * Z ^ ((717 : ℝ) / 2000) := by ring
      rw [this]
      linarith
    linarith
  obtain ⟨C', hC', h'⟩ := RawCompactScale31.omittedSum_bound_all_of_bound_ge D
    (by norm_num : (0 : ℝ) < 717 / 2000) (le_max_of_le_left hZe) hbd
  exact ⟨C', hC', h'⟩

end DedekindZetaZeroFree.Quantitative.RawOmittedRowsAssembly31

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.NonprincipalSumBound
section






namespace DedekindZetaZeroFree.Quantitative.OmittedProbeBound

open DedekindZetaZeroFree

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem omittedSum_bound (D : FixedData S η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖PoissonFrequencyDecomposition.omittedSum D Z‖ ≤ C * Z ^ (717 / 2000 : ℝ) :=
  RawOmittedRowsAssembly31.rawOmittedSum_bound D

end DedekindZetaZeroFree.Quantitative.OmittedProbeBound

end

-- Begin source: DedekindZetaZeroFree.Moments.Comparison.QuantitativePoissonComparison
section








namespace DedekindZetaZeroFree.Quantitative.Compare

noncomputable section

open DedekindZetaZeroFree NumberField
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem c₀_ne_zero : Spectral.c₀ D ≠ 0 :=
  (Principal.principal_comparison D).1

theorem Iscale_sub_main_le :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖D.Iscale Z - Spectral.c₀ D * Spectral.f D Z‖ ≤ C * Z ^ (717 / 2000 : ℝ) := by
  obtain ⟨-, hJ, ⟨Cw, hCw, hw⟩, ⟨Cz, hCz, hz⟩, -, -⟩ := Principal.principal_comparison D
  obtain ⟨Cr, hCr, hr⟩ := Rows.nonprincipalSum_bound D
  obtain ⟨Co, hCo, ho⟩ := OmittedProbeBound.omittedSum_bound D
  have hrep : ∀ u : D.Row, u ∈ PoissonIdentity.repRows D := fun u => by
    rw [PoissonIdentity.repRows_eq_univ D]
    exact Set.mem_univ u
  have hset : ∀ k : ℕ, (PoissonKernel.dyadRows D ((2 : ℝ) ^ k) ∩ PoissonIdentity.repRows D) \
      PoissonKernel.principalRows D = Rows.nonprincipalDyad D k := by
    intro k
    ext u
    simp [Rows.nonprincipalDyad, PoissonKernel.principalRows, hrep u] <;> tauto
  have hprin : PoissonKernel.principalRows D ∩ PoissonIdentity.repRows D =
      PoissonKernel.principalRows D := by
    ext u; simp [hrep u]
  have hid : ∀ Z : ℝ, 2 ≤ Z → D.Iscale Z = PoissonKernel.Jpr D Z + Rows.nonprincipalSum D Z +
      PoissonFrequencyDecomposition.omittedSum D Z := by
    intro Z hZ
    have hZ0 : (0 : ℝ) < Z := by linarith
    have h2 : Rows.nonprincipalSum D Z = ∑' k : ℕ,
        PoissonKernel.J D ((PoissonKernel.dyadRows D ((2 : ℝ) ^ k) ∩ PoissonIdentity.repRows D) \
          PoissonKernel.principalRows D) 4 4 2 Z := by
      unfold Rows.nonprincipalSum Rows.dyadIntegral
      exact tsum_congr (fun k => by rw [hset k])
    rw [PoissonIdentity.Iscale_eq_principal_add_nonprincipal D Z hZ0,
      (PoissonIdentity.nonprincipal_eq_sum_dyads D Z hZ0).2, hprin, h2]
    try rfl
  have hexp1 : ∀ Z : ℝ, 2 ≤ Z → Z ^ (Scales.mainExponent - 37749867 / 1000000000) ≤ Z ^ (717 / 2000 : ℝ) := by
    intro Z hZ
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    norm_num [Scales.mainExponent]
  have hexp2 : ∀ Z : ℝ, 2 ≤ Z → Z ^ (Scales.mainExponent - 384999 / 10000000) ≤ Z ^ (717 / 2000 : ℝ) := by
    intro Z hZ
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    norm_num [Scales.mainExponent]
  refine ⟨Cw + Cz + Cr + Co, by positivity, fun Z hZ => ?_⟩
  have h1 : D.Iscale Z - Spectral.c₀ D * Spectral.f D Z =
      PrincipalWShift.Rw D Z + PrincipalZShift.Rz D Z + Rows.nonprincipalSum D Z +
        PoissonFrequencyDecomposition.omittedSum D Z := by
    rw [hid Z hZ, hJ Z hZ]; ring
  rw [h1]
  have hp : 0 ≤ Z ^ (717 / 2000 : ℝ) := Real.rpow_nonneg (by linarith) _
  have a1 := (hw Z hZ).trans (mul_le_mul_of_nonneg_left (hexp1 Z hZ) hCw.le)
  have a2 := (hz Z hZ).trans (mul_le_mul_of_nonneg_left (hexp2 Z hZ) hCz.le)
  have a3 := hr Z hZ
  have a4 := ho Z hZ
  calc _ ≤ ‖PrincipalWShift.Rw D Z‖ + ‖PrincipalZShift.Rz D Z‖ + ‖Rows.nonprincipalSum D Z‖ +
        ‖PoissonFrequencyDecomposition.omittedSum D Z‖ :=
        (norm_add_le _ _).trans (add_le_add norm_add₃_le le_rfl)
    _ ≤ _ := by nlinarith [a1, a2, a3, a4]

end

end DedekindZetaZeroFree.Quantitative.Compare

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.Growth
section







namespace DedekindZetaZeroFree.Quantitative.Spectral

open DedekindZetaZeroFree NumberField

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem f_growth (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 < Cε ∧ ∀ Z : ℝ, 2 ≤ Z → ‖f D Z‖ ≤ Cε * Z ^ ((287 / 800 : ℝ) + ε) := by
  obtain ⟨C1, hC1, h1⟩ := DedekindZetaZeroFree.Quantitative.Compare.Iscale_sub_main_le D
  obtain ⟨C2, hC2, h2⟩ := DedekindZetaZeroFree.Quantitative.FixedData.Iscale_bound D ε hε
  have hc : 0 < ‖c₀ D‖ := norm_pos_iff.mpr (DedekindZetaZeroFree.Quantitative.Compare.c₀_ne_zero D)
  refine ⟨(C1 + C2) / ‖c₀ D‖, div_pos (by linarith) hc, ?_⟩
  intro Z hZ
  have hZ0 : 0 < Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hexp : (717 / 2000 : ℝ) ≤ 287 / 800 + ε := by linarith
  have hpow : Z ^ (717 / 2000 : ℝ) ≤ Z ^ ((287 / 800 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hZ1 hexp
  have hnonneg : 0 ≤ Z ^ ((287 / 800 : ℝ) + ε) := Real.rpow_nonneg hZ0.le _
  have hI : ‖D.Iscale Z‖ ≤ C2 * Z ^ ((287 / 800 : ℝ) + ε) := h2 Z hZ
  have hM := h1 Z hZ
  have key := norm_sub_le (D.Iscale Z) (D.Iscale Z - c₀ D * f D Z)
  have e : D.Iscale Z - (D.Iscale Z - c₀ D * f D Z) = c₀ D * f D Z := by ring
  rw [e] at key
  rw [norm_mul] at key
  have hC1' : C1 * Z ^ (717 / 2000 : ℝ) ≤ C1 * Z ^ ((287 / 800 : ℝ) + ε) :=
    mul_le_mul_of_nonneg_left hpow hC1.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith

theorem g_growth (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 < Cε ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖((Z : ℂ) ^ (((61 / 100 : ℝ)) : ℂ)) * f D Z‖ ≤ Cε * Z ^ (31 / 32 + ε) := by
  obtain ⟨C, hC, h⟩ := f_growth D ε hε
  refine ⟨C, hC, fun Z hZ => ?_⟩
  have hZ0 : 0 < Z := by linarith
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hZ0]
  simp only [Complex.ofReal_re]
  have hfz := h Z hZ
  have e : Z ^ (31 / 32 + ε) = Z ^ (61 / 100 : ℝ) * Z ^ ((287 / 800 : ℝ) + ε) := by
    rw [← Real.rpow_add hZ0]
    congr 1
    ring
  have hw : 0 ≤ Z ^ (61 / 100 : ℝ) := Real.rpow_nonneg hZ0.le _
  calc Z ^ (61 / 100 : ℝ) * ‖f D Z‖ ≤ Z ^ (61 / 100 : ℝ) * (C * Z ^ ((287 / 800 : ℝ) + ε)) :=
        mul_le_mul_of_nonneg_left hfz hw
    _ = C * Z ^ (31 / 32 + ε) := by rw [e]; ring

end DedekindZetaZeroFree.Quantitative.Spectral

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.Holomorphy
section








namespace DedekindZetaZeroFree.Quantitative.MellinHolomorphic

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory Asymptotics Filter Set Topology
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

private lemma g_eq_flat_on :
    EqOn (MellinTransform.g D) (TransformFlat.g D) (Ioi (0 : ℝ)) := by
  intro Z hZ
  have hZ' : (0 : ℝ) < Z := hZ
  simp only [MellinTransform.g, TransformFlat.g, if_pos hZ']
  rw [Complex.ofReal_cpow hZ'.le]
  norm_num

private lemma g_top (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ Z in atTop, ‖MellinTransform.g D Z‖ ≤ C * Z ^ (31 / 32 + ε) := by
  obtain ⟨C, _, h⟩ := Spectral.g_growth D ε hε
  refine ⟨C, eventually_atTop.2 ⟨2, fun Z hZ => ?_⟩⟩
  have hZ0 : (0 : ℝ) < Z := by linarith
  have e : MellinTransform.g D Z = (Z : ℂ) ^ (((61 / 100 : ℝ)) : ℂ) * Spectral.f D Z := by
    simp only [MellinTransform.g, if_pos hZ0]
    norm_num
  rw [e]
  exact h Z hZ

private lemma mellin_props (z : ℂ) (hz : z.re < -(31 / 32)) :
    MellinConvergent (MellinTransform.g D) z ∧
      DifferentiableAt ℂ (mellin (MellinTransform.g D)) z := by
  set ε : ℝ := (-(31 / 32) - z.re) / 4 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  set a : ℝ := -(31 / 32 + ε) with ha
  set b : ℝ := z.re - 1 with hb
  have hza : z.re < a := by rw [ha, hεdef]; linarith
  have hbz : b < z.re := by rw [hb]; linarith
  have hloc : LocallyIntegrableOn (MellinTransform.g D) (Ioi (0 : ℝ)) := by
    refine LocallyIntegrableOn.congr ?_ (TransformFlat.g_locallyIntegrableOn D)
    exact (ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun Z hZ => (g_eq_flat_on D hZ).symm)
  have htop : MellinTransform.g D =O[atTop] (fun x : ℝ => x ^ (-a)) := by
    obtain ⟨C, hC⟩ := g_top D ε hε
    have hneg : -a = 31 / 32 + ε := by rw [ha]; ring
    rw [hneg]
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC, eventually_gt_atTop 0] with Z hZ hZ0
    have hp : 0 ≤ Z ^ (31 / 32 + ε) := Real.rpow_nonneg hZ0.le _
    rw [Real.norm_of_nonneg hp]
    exact hZ
  have hbot : MellinTransform.g D =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-b)) := by
    have h0 := TransformFlat.g_isBigO_zero D (-b)
    exact h0.congr' (eventually_nhdsWithin_of_forall fun Z hZ => (g_eq_flat_on D hZ).symm)
      EventuallyEq.rfl
  exact ⟨mellinConvergent_of_isBigO_rpow hloc htop hza hbot hbz,
    mellin_differentiableAt_of_isBigO_rpow hloc htop hza hbot hbz⟩

theorem T_integrable (s : ℂ) (hs : 31 / 32 < s.re) :
    IntegrableOn (fun Z : ℝ =>
      Spectral.f D Z * (Z : ℂ) ^ (-s + 61 / 100) / (Z : ℂ)) (Set.Ioi 0) := by
  have hc : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) • MellinTransform.g D t) (Ioi 0) :=
    (mellin_props D (-s) (by rw [Complex.neg_re]; linarith)).1
  refine IntegrableOn.congr_fun hc (fun t ht => ?_) measurableSet_Ioi
  have ht' : (0 : ℝ) < t := ht
  have hne : (t : ℂ) ≠ 0 := by exact_mod_cast ht'.ne'
  have h1 : (t : ℂ) ^ (-s - 1) = (t : ℂ) ^ (-s) / (t : ℂ) := by
    rw [Complex.cpow_sub _ _ hne, Complex.cpow_one]
  have h2 : (t : ℂ) ^ (-s + 61 / 100) = (t : ℂ) ^ (-s) * (t : ℂ) ^ (61 / 100 : ℂ) :=
    Complex.cpow_add _ _ hne
  simp only [MellinTransform.g, if_pos ht', smul_eq_mul]
  rw [h1, h2]
  ring

theorem T_mellinConvergent (s : ℂ) (hs : 31 / 32 < s.re) :
    MellinConvergent (MellinTransform.g D) (-s) :=
  (mellin_props D (-s) (by rw [Complex.neg_re]; linarith)).1

theorem T_differentiableOn :
    DifferentiableOn ℂ (MellinTransform.T D) {s : ℂ | 31 / 32 < s.re} := by
  intro s hs
  have hs' : 31 / 32 < s.re := hs
  have h := (mellin_props D (-s) (by rw [Complex.neg_re]; linarith)).2
  have hneg : DifferentiableAt ℂ (fun s : ℂ => -s) s := by fun_prop
  have h2 : DifferentiableAt ℂ (fun s : ℂ => mellin (MellinTransform.g D) (-s)) s :=
    h.comp s hneg
  exact h2.differentiableWithinAt

end

end DedekindZetaZeroFree.Quantitative.MellinHolomorphic

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.AxisIdentity
section







namespace DedekindZetaZeroFree.Quantitative.MellinAxis

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem T_eq_G_axis (t : ℝ) :
    MellinTransform.T D (2 + (t : ℂ) * Complex.I) = Spectral.G D (2 + (t : ℂ) * Complex.I) := by
  have hg_cont : ContinuousOn (MellinTransform.g D) (Set.Ioi (0 : ℝ)) := by
    refine (TransformFlat.g_continuousOn D).congr ?_
    intro Z hZ
    have hZ' : (0 : ℝ) < Z := hZ
    have h1 : ((Z ^ (61 / 100 : ℝ) : ℝ) : ℂ) = (Z : ℂ) ^ (61 / 100 : ℂ) := by
      rw [Complex.ofReal_cpow hZ'.le]
      congr 1
      norm_num
    simp only [MellinTransform.g, TransformFlat.g, if_pos hZ']
    rw [h1]
  have hg_mellin : MellinConvergent (MellinTransform.g D) (-((2 : ℝ) : ℂ)) := by
    simpa using MellinHolomorphic.T_mellinConvergent D 2 (by norm_num)
  have hG_cont : Continuous (fun t : ℝ => Spectral.G D (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    apply (SpectralData.G_differentiableOn D).continuousOn.comp_continuous
    · fun_prop
    · intro t; simp
  have hG_int : Integrable (fun t : ℝ => Spectral.G D (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    simpa only [Complex.ofReal_one, Complex.one_cpow, one_mul] using
      SpectralData.f_integrable D 1 one_pos
  have hg_inv : ∀ x : ℝ, 0 < x → MellinTransform.g D x =
      mellinInv (-2) (fun z : ℂ => Spectral.G D (-z)) x := by
    intro x hx
    have hx' : MellinTransform.g D x = (x : ℂ) ^ (61 / 100 : ℂ) * Spectral.f D x := by
      simp [MellinTransform.g, hx]
    rw [hx', SpectralData.rpow_mul_f D x hx]
    have hint : (∫ t : ℝ, (x : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          Spectral.G D (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ y : ℝ, (x : ℂ) ^ (-(((-2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
          Spectral.G D (-(((-2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
      rw [← integral_neg_eq_self (fun y : ℝ => (x : ℂ) ^ (-(((-2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
          Spectral.G D (-(((-2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)))]
      congr 1
      funext t
      push_cast
      ring_nf
    unfold mellinInv comparisonVerticalIntegral
    beta_reduce
    rw [hint]
    simp only [smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  have h := mellin_converse_axis_inversion 2 (MellinTransform.g D) (Spectral.G D) (by norm_num)
    hg_cont hg_mellin hG_int hG_cont hg_inv
  simpa [MellinTransform.T] using h t

theorem zetaS_mul_T_axis (t : ℝ) :
    D.zetaSCont (2 + (t : ℂ) * Complex.I) * MellinTransform.T D (2 + (t : ℂ) * Complex.I) =
      Complex.exp ((2 + (t : ℂ) * Complex.I - 5 / 6) ^ 2) *
        Spectral.H D (2 + (t : ℂ) * Complex.I) := by
  have hre : 1 < (2 + (t : ℂ) * Complex.I).re := by simp
  have hL : D.zetaSCont (2 + (t : ℂ) * Complex.I) ≠ 0 :=
    (PrincipalMellin.actual_principal_spectral_properties S η D.recipe).2.2.2.2 _ hre
  rw [T_eq_G_axis D t]
  unfold Spectral.G
  field_simp

end

end DedekindZetaZeroFree.Quantitative.MellinAxis

end
