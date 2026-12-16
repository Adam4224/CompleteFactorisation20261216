-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0679
public import DZ436.P0670
public import DZ436.P0684
public import DZ436.P0678
public import DZ436.P0680
public import DZ436.P0434
public import DZ436.P0683

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.TwistedRows
section






namespace DedekindZetaZeroFree.Quantitative.TwistedProbeRowDefinitions

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

abbrev TwistedRow : Type :=
  {f : PrincipalMellinComparison.Frequency D.recipe //
    f ∉ Set.range (PoissonInitialBridge.toProbeFrequency D)}

def rawIntegrand (f : PrincipalMellinComparison.Frequency D.recipe) (Z : ℝ)
    (t : ℝ × ℝ × ℝ) : ℂ :=
  ∑' a : ExteriorSquarefreeIdeal D.recipe.A.cS × D.recipe.A.Exterior ×
      D.recipe.A.Exterior × D.recipe.A.Exterior,
    NormalizedProbe.initialTripleMellinSummand D.recipe.probe
      (Scales.xScale Z) (Scales.yScale Z) Z (f, a) t

def rawRowIntegral (f : PrincipalMellinComparison.Frequency D.recipe) (Z : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∫ t : ℝ × ℝ × ℝ, rawIntegrand D f Z t

def omittedSum (Z : ℝ) : ℂ :=
  ∑' f : TwistedRow D, rawRowIntegral D f.val Z

def omittedKernel (Z : ℝ) (t : ℝ × ℝ × ℝ) : ℂ :=
  ∑' f : TwistedRow D, rawIntegrand D f.val Z t

end

end DedekindZetaZeroFree.Quantitative.TwistedProbeRowDefinitions

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.InitialKernel
section









namespace DedekindZetaZeroFree.Quantitative.RawInitialKernel31

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory
open DedekindZetaZeroFree.PrincipalMellinComparison
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def rawInitialIntegrand (u : Frequency D.recipe) (Z : ℝ) (t : ℝ × ℝ × ℝ) : ℂ :=
  RawFixed.FixedData.rawKernel D u ((4 : ℂ) + (t.1 : ℂ) * Complex.I)
    ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I) ((2 : ℂ) + (t.2.2 : ℂ) * Complex.I) Z

def rawinitialRowIntegral (u : Frequency D.recipe) (Z : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∫ t : ℝ × ℝ × ℝ, rawInitialIntegrand D u Z t

theorem separatedSeries_eq_rawFactor (u : Frequency D.recipe) (ξ w z : ℂ)
    (hξ : ξ.re = 4) (hw : w.re = 4) (hz : z.re = 2) :
    separatedSeries D.recipe u ξ w z = RawFixed.FixedData.rawFactor D u ξ w z := by
  let P := RawFixed.FixedData.pkg D
  have h : RawFrequencyPublicBridge.Bridge D P.U P.P P.M P.plus P.minus :=
    { raw_u := P.U_u
      finite := P.deletion_finite
      plus_coeff := P.plus_mask
      minus_coeff := P.minus_mask
      plus_nonprincipal := fun v hv => (P.nonprincipal v hv).1
      minus_nonprincipal := fun v hv => (P.nonprincipal v hv).2
      plus_diff := fun v hv => P.plus_diff v (P.nonprincipal v hv).1
      minus_diff := fun v hv => P.minus_diff v (P.nonprincipal v hv).2
      plus_series := P.plus_eq
      minus_series := P.minus_eq }
  exact RawFrequencyPublicBridge.Bridge.quotient_right_eq h u ξ w z hξ hw hz

abbrev AIdx : Type :=
  ExteriorSquarefreeIdeal D.recipe.A.cS × D.recipe.A.Exterior × D.recipe.A.Exterior ×
    D.recipe.A.Exterior

private theorem exterior_countable' : Countable D.recipe.A.Exterior := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have he := (DedekindZetaZeroFree.ProbeExteriorIdealCount.ideal_norm_summable F
    D.recipe.A.cS 2 (by norm_num)).countable_support
  have hall : Function.support (fun I : D.recipe.A.Exterior => (idealNorm I.val) ^ (-(2 : ℝ))) =
      Set.univ := by
    ext I
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (Real.rpow_pos_of_pos (D.recipe.A.exteriorNorm_pos I) _).ne'
  rw [hall] at he
  exact Set.countable_univ_iff.mp he

private theorem aIndex_countable' : Countable (AIdx D) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI := exterior_countable' D
  letI : Countable (ExteriorSquarefreeIdeal D.recipe.A.cS) := by
    change Countable {I : D.recipe.A.Exterior // Squarefree I.val}
    infer_instance
  infer_instance

private theorem integral_three' {f : (ℝ × ℝ × ℝ) → ℂ} (hf : Integrable f) :
    (∫ t : ℝ × ℝ × ℝ, f t) =
      ∫ x : ℝ, ∫ y : ℝ, ∫ z : ℝ, f (x, y, z) := by
  rw [MeasureTheory.Measure.volume_eq_prod] at hf
  rw [MeasureTheory.Measure.volume_eq_prod, integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with x hx
  rw [MeasureTheory.Measure.volume_eq_prod] at hx
  exact integral_prod _ hx

theorem frequencyNorm_pos' (u : Frequency D.recipe) : 0 < frequencyNorm D.recipe u := by
  rw [← RawFixed.FixedData.rawFrequency_norm D u]
  exact_mod_cast D.recipe.A.exteriorNorm_pos _

theorem rawKernel_eq_tsum (u : Frequency D.recipe) (Z : ℝ) (hZ : 0 < Z) (ξ w z : ℂ)
    (hξ : ξ.re = 4) (hw : w.re = 4) (hz : z.re = 2) :
    RawFixed.FixedData.rawKernel D u ξ w z Z =
      ∑' a : AIdx D, NormalizedProbe.tripleMellinWeight D.recipe.probe (Scales.xScale Z) (Scales.yScale Z)
        Z ξ w z * NormalizedProbe.weightedSeparatedSummand D.recipe.probe (u, a) ξ w z := by
  have hq := frequencyNorm_pos' D u
  rw [tsum_mul_left]
  have hs : ∑' a : AIdx D, NormalizedProbe.weightedSeparatedSummand D.recipe.probe (u, a) ξ w z =
      comparisonRealPower (frequencyNorm D.recipe u) (-z) * separatedSeries D.recipe u ξ w z := by
    simp only [NormalizedProbe.weightedSeparatedSummand, tsum_mul_left]
    rfl
  rw [hs, PoissonInitialBridge.tripleMellinWeight_eq D Z hZ ξ w z]
  unfold RawFixed.FixedData.rawKernel
  rw [← separatedSeries_eq_rawFactor D u ξ w z hξ hw hz,
    PoissonInitialBridge.cpow_eq_comparisonRealPower hq]
  ring

theorem rawInitialIntegrand_eq_twisted (u : Frequency D.recipe) (Z : ℝ) (hZ : 0 < Z)
    (t : ℝ × ℝ × ℝ) :
    rawInitialIntegrand D u Z t = TwistedProbeRowDefinitions.rawIntegrand D u Z t := by
  have h1 : (NormalizedProbe.initialMellinPoint t).1.re = 4 := by
    simp [NormalizedProbe.initialMellinPoint]
  have h2 : (NormalizedProbe.initialMellinPoint t).2.1.re = 4 := by
    simp [NormalizedProbe.initialMellinPoint]
  have h3 : (NormalizedProbe.initialMellinPoint t).2.2.re = 2 := by
    simp [NormalizedProbe.initialMellinPoint]
  exact rawKernel_eq_tsum D u Z hZ _ _ _ h1 h2 h3

private theorem rawInit_eq_tsum (u : Frequency D.recipe) (Z : ℝ) (hZ : 0 < Z)
    (t : ℝ × ℝ × ℝ) :
    rawInitialIntegrand D u Z t = ∑' a : AIdx D,
      NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z (u, a) t :=
  rawInitialIntegrand_eq_twisted D u Z hZ t

theorem rawInitialIntegrand_integrable (u : Frequency D.recipe) (Z : ℝ) (hZ : 0 < Z) :
    Integrable (rawInitialIntegrand D u Z) := by
  obtain ⟨hmaj, hint, hsum⟩ := PoissonInitialBridge.initial_majorant D Z hZ
  letI := aIndex_countable' D
  have heq : rawInitialIntegrand D u Z = fun t => ∑' a : AIdx D,
      NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z (u, a) t :=
    funext fun t => rawInit_eq_tsum D u Z hZ t
  rw [heq]
  refine hmaj.mono' (AEStronglyMeasurable.tsum (fun a => (hint (u, a)).1)) ?_
  refine Filter.Eventually.of_forall (fun t => ?_)
  have hd : NormalizedProbe.initialMellinPoint t ∈ NormalizedProbe.separatedSeriesDomain := by
    norm_num [NormalizedProbe.initialMellinPoint, NormalizedProbe.separatedSeriesDomain,
      Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
  have hn := (NormalizedProbe.separatedSeries_absolute_locallyUniform D.recipe.probe).1
    (NormalizedProbe.initialMellinPoint t) hd
  have htn : Summable (fun i : NormalizedProbe.MellinSeriesIndex D.recipe.probe =>
      ‖NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z i t‖) := by
    simpa only [NormalizedProbe.initialTripleMellinSummand, norm_mul] using
      hn.mul_left (‖NormalizedProbe.tripleMellinWeight D.recipe.probe (Scales.xScale Z) (Scales.yScale Z) Z
        (NormalizedProbe.initialMellinPoint t).1
        (NormalizedProbe.initialMellinPoint t).2.1 (NormalizedProbe.initialMellinPoint t).2.2‖)
  have hinj : Function.Injective (fun a : AIdx D =>
      ((u, a) : NormalizedProbe.MellinSeriesIndex D.recipe.probe)) :=
    fun a b h => (Prod.mk.inj h).2
  calc ‖∑' a : AIdx D, NormalizedProbe.initialTripleMellinSummand D.recipe.probe
          (Scales.xScale Z) (Scales.yScale Z) Z (u, a) t‖
      ≤ ∑' a : AIdx D, ‖NormalizedProbe.initialTripleMellinSummand D.recipe.probe
          (Scales.xScale Z) (Scales.yScale Z) Z (u, a) t‖ :=
        norm_tsum_le_tsum_norm (htn.comp_injective hinj)
    _ ≤ ∑' i : NormalizedProbe.MellinSeriesIndex D.recipe.probe,
          ‖NormalizedProbe.initialTripleMellinSummand D.recipe.probe
          (Scales.xScale Z) (Scales.yScale Z) Z i t‖ :=
        (htn.comp_injective hinj).tsum_le_tsum_of_inj _ hinj (fun _ _ => norm_nonneg _)
          (fun _ => le_rfl) htn
    _ = NormalizedProbe.initialAbsoluteMellinMajorant D.recipe.probe
          (Scales.xScale Z) (Scales.yScale Z) Z t := by
      simp only [NormalizedProbe.initialTripleMellinSummand,
        NormalizedProbe.initialAbsoluteMellinMajorant, norm_mul, tsum_mul_left]

theorem rawInitialIntegrand_norm_summable (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun u : Frequency D.recipe => ∫ t : ℝ × ℝ × ℝ, ‖rawInitialIntegrand D u Z t‖) := by
  obtain ⟨hmaj, hint, hsum⟩ := PoissonInitialBridge.initial_majorant D Z hZ
  letI := aIndex_countable' D
  have hfib : ∀ u : Frequency D.recipe, ∫ t : ℝ × ℝ × ℝ, ‖rawInitialIntegrand D u Z t‖ ≤
      ∑' a : AIdx D, ∫ t : ℝ × ℝ × ℝ, ‖NormalizedProbe.initialTripleMellinSummand
        D.recipe.probe (Scales.xScale Z) (Scales.yScale Z) Z (u, a) t‖ := by
    intro u
    simp_rw [rawInit_eq_tsum D u Z hZ]
    exact (PoissonInitialBridge.integrable_tsum_norm_bound
      (fun a : AIdx D => NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z (u, a))
      (fun a => hint _) (hsum.prod_factor _)).2
  exact Summable.of_nonneg_of_le (fun u => integral_nonneg fun t => norm_nonneg _) hfib hsum.prod

theorem initialRowIntegral_eq (u : Frequency D.recipe) (Z : ℝ) (hZ : 0 < Z) :
    RawFixed.FixedData.initialRowIntegral D u Z = rawinitialRowIntegral D u Z := by
  have hint := rawInitialIntegrand_integrable D u Z hZ
  unfold rawinitialRowIntegral
  rw [integral_three' hint]
  simp only [RawFixed.FixedData.initialRowIntegral, RawFixed.FixedData.triple,
    RawFixed.FixedData.Iwz, RawFixed.FixedData.Iz, comparisonVerticalIntegral,
    rawInitialIntegrand, integral_const_mul, Complex.ofReal_ofNat]
  ring

theorem rawinitialRowIntegral_eq_twisted (u : Frequency D.recipe) (Z : ℝ) (hZ : 0 < Z) :
    rawinitialRowIntegral D u Z = TwistedProbeRowDefinitions.rawRowIntegral D u Z := by
  unfold rawinitialRowIntegral TwistedProbeRowDefinitions.rawRowIntegral
  congr 1
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun t => rawInitialIntegrand_eq_twisted D u Z hZ t)

theorem twisted_ne_principal (f : TwistedProbeRowDefinitions.TwistedRow D) :
    f.val ≠ principalFrequency D.recipe := by
  intro h
  apply f.property
  refine ⟨ActualRowCount.principalRow D, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  have h1 : (principalFrequency D.recipe).val.val = 1 := rfl
  have h2 : (f.val).val.val = 1 := by rw [h]; exact h1
  rw [h2]
  exact ActualRowCount.principalRow_u D

def omitEquiv : TwistedProbeRowDefinitions.TwistedRow D × AIdx D ≃
    ↥(PoissonFrequencyDecomposition.allowedIndices D)ᶜ where
  toFun p := ⟨(p.1.val, p.2), by
    intro h
    obtain ⟨u, hu⟩ := h
    exact p.1.property ⟨u, hu⟩⟩
  invFun i := (⟨i.1.1, by
    intro h
    obtain ⟨u, hu⟩ := h
    exact i.2 ⟨u, hu⟩⟩, i.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem tsum_omit (g : ↥(PoissonFrequencyDecomposition.allowedIndices D)ᶜ → ℂ)
    (hg : Summable g) :
    ∑' i, g i = ∑' f : TwistedProbeRowDefinitions.TwistedRow D, ∑' a : AIdx D,
      g (omitEquiv D (f, a)) := by
  rw [← (omitEquiv D).tsum_eq g]
  have hg' : Summable (fun p => g (omitEquiv D p)) := (omitEquiv D).summable_iff.mpr hg
  exact hg'.tsum_prod' (fun f => hg'.prod_factor f)

theorem omittedSum_eq_twisted (Z : ℝ) (hZ : 0 < Z) :
    PoissonFrequencyDecomposition.omittedSum D Z =
      ∑' f : TwistedProbeRowDefinitions.TwistedRow D, rawinitialRowIntegral D f.val Z := by
  letI := aIndex_countable' D
  obtain ⟨-, hint, hsum⟩ := PoissonInitialBridge.initial_majorant D Z hZ
  have hOsum : Summable (fun i : ↥(PoissonFrequencyDecomposition.allowedIndices D)ᶜ =>
      ∫ t : ℝ × ℝ × ℝ, ‖NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z i.val t‖) := hsum.subtype _
  have hOsum' : Summable (fun i : ↥(PoissonFrequencyDecomposition.allowedIndices D)ᶜ =>
      (2 * (Real.pi : ℂ))⁻¹ ^ 3 *
      ∫ t : ℝ × ℝ × ℝ, NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z i.val t) := by
    refine (hOsum.mul_left ‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖).of_norm_bounded (fun i => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
  unfold PoissonFrequencyDecomposition.omittedSum
  rw [tsum_omit D _ hOsum']
  refine tsum_congr fun f => ?_
  have h := integral_tsum_of_summable_integral_norm (fun a : AIdx D => hint (f.val, a))
    (hsum.prod_factor f.val)
  have hrow : ∫ t : ℝ × ℝ × ℝ, rawInitialIntegrand D f.val Z t =
      ∑' a : AIdx D, ∫ t : ℝ × ℝ × ℝ, NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z (f.val, a) t := by
    calc ∫ t : ℝ × ℝ × ℝ, rawInitialIntegrand D f.val Z t
        = ∫ t : ℝ × ℝ × ℝ, ∑' a : AIdx D, NormalizedProbe.initialTripleMellinSummand
            D.recipe.probe (Scales.xScale Z) (Scales.yScale Z) Z (f.val, a) t :=
          integral_congr_ae
            (Filter.Eventually.of_forall fun t => rawInit_eq_tsum D f.val Z hZ t)
      _ = _ := h.symm
  unfold rawinitialRowIntegral
  rw [hrow, tsum_mul_left]
  rfl

end

end DedekindZetaZeroFree.Quantitative.RawInitialKernel31

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.CompactScaleBound
section






namespace DedekindZetaZeroFree.Quantitative.RawCompactScale31

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawInitialKernel31
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def Einit : ℝ := Scales.kernelExponent 4 4 2

theorem Einit_pos : 0 < Einit := by
  unfold Einit Scales.kernelExponent Scales.xExponent Scales.smoothingExponent Scales.yExponent; norm_num

theorem norm_rawKernel_scale (u : Frequency D.recipe) (ξ w z : ℂ)
    (hξ : ξ.re = 4) (hw : w.re = 4) (hz : z.re = 2) (Z : ℝ) (hZ : 0 < Z) :
    ‖RawFixed.FixedData.rawKernel D u ξ w z Z‖ =
      (Z / 2) ^ Einit * ‖RawFixed.FixedData.rawKernel D u ξ w z 2‖ := by
  set s : ℂ := ((Scales.xExponent / 2 : ℝ) : ℂ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z + (Scales.yExponent : ℂ) * (w - 1)
    with hs
  set Rst : ℂ := Complex.exp ((ξ + z - 1) ^ 2) * D.M z * D.W1Hat w *
    (frequencyNorm D.recipe u : ℂ) ^ (-z) * RawFixed.FixedData.rawFactor D u ξ w z with hR
  have hK : ∀ Y : ℝ, RawFixed.FixedData.rawKernel D u ξ w z Y = (Y : ℂ) ^ s * Rst := by
    intro Y
    unfold RawFixed.FixedData.rawKernel
    rw [hs, hR]
    ring
  have hre : s.re = Einit := by
    rw [hs]
    simp [Einit, Scales.kernelExponent, hξ, hw, hz]
  have hN : ∀ Y : ℝ, 0 < Y →
      ‖RawFixed.FixedData.rawKernel D u ξ w z Y‖ = Y ^ Einit * ‖Rst‖ := by
    intro Y hY
    rw [hK, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY, hre]
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [hN Z hZ, hN 2 h2, Real.div_rpow hZ.le h2.le]
  have : (0 : ℝ) < 2 ^ Einit := Real.rpow_pos_of_pos h2 _
  field_simp

theorem norm_rawInitialIntegrand_scale (u : Frequency D.recipe) (Z : ℝ) (hZ : 0 < Z)
    (t : ℝ × ℝ × ℝ) :
    ‖rawInitialIntegrand D u Z t‖ = (Z / 2) ^ Einit * ‖rawInitialIntegrand D u 2 t‖ := by
  unfold rawInitialIntegrand
  exact norm_rawKernel_scale D u _ _ _ (by simp) (by simp) (by simp) Z hZ

theorem integral_norm_rawInitialIntegrand_scale (u : Frequency D.recipe) (Z : ℝ) (hZ : 0 < Z) :
    ∫ t : ℝ × ℝ × ℝ, ‖rawInitialIntegrand D u Z t‖ =
      (Z / 2) ^ Einit * ∫ t : ℝ × ℝ × ℝ, ‖rawInitialIntegrand D u 2 t‖ := by
  rw [← integral_const_mul]
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun t => norm_rawInitialIntegrand_scale D u Z hZ t)

theorem norm_rawinitialRowIntegral_le (u : Frequency D.recipe) (Z : ℝ) :
    ‖rawinitialRowIntegral D u Z‖ ≤
      ‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖ * ∫ t : ℝ × ℝ × ℝ, ‖rawInitialIntegrand D u Z t‖ := by
  unfold rawinitialRowIntegral
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)

theorem omittedSum_norm_le_scale :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : ℝ, 0 < Z →
      ‖PoissonFrequencyDecomposition.omittedSum D Z‖ ≤ C * (Z / 2) ^ Einit := by
  have hsum := rawInitialIntegrand_norm_summable D 2 (by norm_num)
  set c : ℝ := ‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖
  refine ⟨c * ∑' f : TwistedProbeRowDefinitions.TwistedRow D,
    ∫ t : ℝ × ℝ × ℝ, ‖rawInitialIntegrand D f.val 2 t‖,
    mul_nonneg (norm_nonneg _) (tsum_nonneg fun f => integral_nonneg fun t => norm_nonneg _),
    fun Z hZ => ?_⟩
  have hsub : Summable (fun f : TwistedProbeRowDefinitions.TwistedRow D =>
      ∫ t : ℝ × ℝ × ℝ, ‖rawInitialIntegrand D f.val 2 t‖) :=
    hsum.comp_injective Subtype.val_injective
  have hmaj : Summable (fun f : TwistedProbeRowDefinitions.TwistedRow D =>
      c * ((Z / 2) ^ Einit * ∫ t : ℝ × ℝ × ℝ, ‖rawInitialIntegrand D f.val 2 t‖)) :=
    (hsub.mul_left ((Z / 2) ^ Einit)).mul_left c
  rw [omittedSum_eq_twisted D Z hZ]
  have hle : ∀ f : TwistedProbeRowDefinitions.TwistedRow D,
      ‖rawinitialRowIntegral D f.val Z‖ ≤
        c * ((Z / 2) ^ Einit * ∫ t : ℝ × ℝ × ℝ, ‖rawInitialIntegrand D f.val 2 t‖) := by
    intro f
    refine (norm_rawinitialRowIntegral_le D f.val Z).trans ?_
    rw [integral_norm_rawInitialIntegrand_scale D f.val Z hZ]
  refine (norm_tsum_le_tsum_norm (hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hle)).trans ?_
  refine ((hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hle).tsum_le_tsum hle hmaj).trans ?_
  rw [tsum_mul_left, tsum_mul_left]
  apply le_of_eq
  ring

theorem omittedSum_norm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖PoissonFrequencyDecomposition.omittedSum D Z‖ ≤ C * Z ^ Scales.kernelExponent 4 4 2 := by
  obtain ⟨C, hC, h⟩ := omittedSum_norm_le_scale D
  have h2 : (0 : ℝ) < 2 ^ Einit := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨(C + 1) / 2 ^ Einit, by positivity, fun Z hZ => ?_⟩
  have hZ0 : 0 < Z := by linarith
  refine (h Z hZ0).trans ?_
  rw [Real.div_rpow hZ0.le (by norm_num)]
  change C * (Z ^ Einit / 2 ^ Einit) ≤ (C + 1) / 2 ^ Einit * Z ^ Einit
  have : (0 : ℝ) ≤ Z ^ Einit := Real.rpow_nonneg hZ0.le _
  rw [mul_div_assoc', div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ h2.le
  nlinarith

theorem omittedSum_locally_bounded (T : ℝ) (hT : 2 ≤ T) :
    ∃ M : ℝ, ∀ Z : ℝ, 2 ≤ Z → Z ≤ T → ‖PoissonFrequencyDecomposition.omittedSum D Z‖ ≤ M := by
  obtain ⟨C, hC, h⟩ := omittedSum_norm_le D
  refine ⟨C * T ^ Scales.kernelExponent 4 4 2, fun Z hZ hZT => (h Z hZ).trans ?_⟩
  have hE : 0 < Scales.kernelExponent 4 4 2 := Einit_pos
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by linarith) hZT hE.le) hC.le

theorem bound_all_of_bound_ge {f : ℝ → ℂ} {p Z₀ C : ℝ} (hp : 0 < p) (hZ₀ : 2 ≤ Z₀)
    (hloc : ∀ T : ℝ, 2 ≤ T → ∃ M : ℝ, ∀ Z : ℝ, 2 ≤ Z → Z ≤ T → ‖f Z‖ ≤ M)
    (hbd : ∀ Z : ℝ, Z₀ ≤ Z → ‖f Z‖ ≤ C * Z ^ p) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ Z : ℝ, 2 ≤ Z → ‖f Z‖ ≤ C' * Z ^ p := by
  obtain ⟨M, hM⟩ := hloc Z₀ hZ₀
  have h2 : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨max C 0 + |M| / 2 ^ p + 1, by positivity, fun Z hZ => ?_⟩
  have hZp : 0 ≤ Z ^ p := Real.rpow_nonneg (by linarith) _
  have hpos : 0 ≤ |M| / 2 ^ p := by positivity
  by_cases hZZ : Z₀ ≤ Z
  · refine (hbd Z hZZ).trans ?_
    nlinarith [le_max_left C 0, le_max_right C 0]
  · have hZZ' : Z ≤ Z₀ := (not_le.mp hZZ).le
    have h1 := hM Z hZ hZZ'
    have h3 : (2 : ℝ) ^ p ≤ Z ^ p := Real.rpow_le_rpow (by norm_num) hZ hp.le
    have h4 : |M| / 2 ^ p * 2 ^ p ≤ |M| / 2 ^ p * Z ^ p :=
      mul_le_mul_of_nonneg_left h3 hpos
    rw [div_mul_cancel₀ _ h2.ne'] at h4
    have := le_abs_self M
    nlinarith [le_max_right C 0, le_max_left C 0]

theorem omittedSum_bound_all_of_bound_ge {p Z₀ C : ℝ} (hp : 0 < p) (hZ₀ : 2 ≤ Z₀)
    (hbd : ∀ Z : ℝ, Z₀ ≤ Z → ‖PoissonFrequencyDecomposition.omittedSum D Z‖ ≤ C * Z ^ p) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖PoissonFrequencyDecomposition.omittedSum D Z‖ ≤ C' * Z ^ p :=
  bound_all_of_bound_ge hp hZ₀ (omittedSum_locally_bounded D) hbd

end

end DedekindZetaZeroFree.Quantitative.RawCompactScale31

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllFrequencies.LargeZControls
section










namespace DedekindZetaZeroFree.Quantitative.RawLargeZControls31

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory Set Filter Complex
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawFixed.FixedData
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

theorem right_bounds :
    ∃ C : ℝ, 0 < C ∧ (∀ (u : Frequency D.recipe) (w : ℂ), 4 ≤ w.re →
        (pkg D).plus u w ≠ 0 ∧ ‖(pkg D).plus u w‖ ≤ C ∧ ‖((pkg D).plus u w)⁻¹‖ ≤ C) ∧
      (∀ (u : Frequency D.recipe) (ξ : ℂ), 4 ≤ ξ.re →
        (pkg D).minus u ξ ≠ 0 ∧ ‖(pkg D).minus u ξ‖ ≤ C ∧ ‖((pkg D).minus u ξ)⁻¹‖ ≤ C) ∧
      (∀ z : ℂ, 2 ≤ z.re →
        D.recipe.L (6 * z) ≠ 0 ∧ ‖D.recipe.L (6 * z)‖ ≤ C ∧ ‖(D.recipe.L (6 * z))⁻¹‖ ≤ C) := by
  obtain ⟨C1, h1, H1⟩ := RawRightHecke31.plus_right D 4 (by norm_num)
  obtain ⟨C2, h2, H2⟩ := RawRightHecke31.minus_right D 4 (by norm_num)
  obtain ⟨C3, h3, H3⟩ := RawRightHecke31.recipe_L_right D 2 (by norm_num)
  refine ⟨max C1 (max C2 C3), lt_max_of_lt_left h1, fun u w hw => ?_, fun u ξ hξ => ?_,
    fun z hz => ?_⟩
  · obtain ⟨a, b, c⟩ := H1 u w hw
    exact ⟨a, b.trans (le_max_left _ _), c.trans (le_max_left _ _)⟩
  · obtain ⟨a, b, c⟩ := H2 u ξ hξ
    exact ⟨a, b.trans ((le_max_left _ _).trans (le_max_right _ _)),
      c.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  · obtain ⟨a, b, c⟩ := H3 z hz
    exact ⟨a, b.trans ((le_max_right _ _).trans (le_max_right _ _)),
      c.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private lemma mem_OmegaStar_line (p : EulerDomain.Coordinates) (h1 : p.1.re = 4)
    (h2 : p.2.1.re = 4) (h3 : 1 / 6 < p.2.2.re) : p ∈ EulerDomain.OmegaStar := by
  show 0 < p.1.re ∧ 0 < p.2.1.re ∧ 0 < p.2.2.re ∧ 1 < 6 * p.2.2.re + p.2.1.re ∧
    1 < p.1.re + 6 * p.2.2.re ∧ 1 < p.1.re + p.2.1.re ∧ 2 < p.1.re + p.2.1.re + 6 * p.2.2.re ∧
    5 < 6 * p.1.re + 6 * p.2.2.re ∧ 1 / 2 < p.1.re ∧ 2 < 3 * p.1.re ∧
    5 / 2 < 3 * p.1.re + p.2.1.re
  rw [h1, h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma freq_pos (u : Frequency D.recipe) : 0 < frequencyNorm D.recipe u := by
  rw [← rawFrequency_norm D u]
  exact_mod_cast D.recipe.A.exteriorNorm_pos _

theorem rawEuler_right (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Frequency D.recipe) (ξ w z : ℂ), ξ.re = 4 → w.re = 4 → 2 ≤ z.re →
      ‖AllRowEuler.InitialSeparation.correctionProduct D.context (rawFrequency D u) ξ w z‖ ≤
        C * frequencyNorm D.recipe u ^ ε := by
  obtain ⟨C, hC, h⟩ := RawEulerProduct31.correctionProduct_subpower_boxes D ε hε
  refine ⟨C, hC, fun u ξ w z hξ hw hz => ?_⟩
  have hp : ((ξ, w, z) : EulerDomain.Coordinates) ∈ EulerDomain.boxes := by
    refine Or.inr ?_
    show Scales.rightLine ≤ ξ.re ∧ (1 : ℝ) ≤ w.re ∧ (1 / 20 : ℝ) ≤ z.re
    rw [hξ, hw]
    refine ⟨?_, by norm_num, by linarith⟩
    norm_num [Scales.rightLine, Scales.contourOffset]
  have h1 := (h (rawFrequency D u) (ξ, w, z) hp).2
  rw [rawFrequency_norm D u] at h1
  exact h1

theorem rawKernel_analytic_z (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) (ξ w : ℂ) (hξ : ξ.re = 4) (hw : w.re = 4) :
    AnalyticOnNhd ℂ (fun z : ℂ => rawKernel D u ξ w z Z) {z : ℂ | 1 / 6 < z.re} := by
  have hopen : IsOpen {z : ℂ | 1 / 6 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro z hz
  have hz' : (1 / 6 : ℝ) < z.re := hz
  apply DifferentiableAt.differentiableWithinAt
  obtain ⟨C, hC, -, H2, -⟩ := right_bounds D
  have hmem : ((ξ, w, z) : EulerDomain.Coordinates) ∈ EulerDomain.OmegaStar :=
    mem_OmegaStar_line _ hξ hw hz'
  have hd := RawKernelRegularity31.rawKernel_differentiableAt D u hu Z hZ (ξ, w, z) hmem hz'
    (H2 u ξ hξ.ge).1
  have h3 : DifferentiableAt ℂ (fun z : ℂ => ((ξ, w, z) : ℂ × ℂ × ℂ)) z :=
    (differentiableAt_const ξ).prodMk ((differentiableAt_const w).prodMk differentiableAt_id)
  exact hd.comp z h3

theorem rawKernel_differentiableOn_z (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) (ξ w : ℂ) (hξ : ξ.re = 4) (hw : w.re = 4) :
    DifferentiableOn ℂ (fun z : ℂ => rawKernel D u ξ w z Z) {z : ℂ | 1 / 6 < z.re} :=
  (rawKernel_analytic_z D u hu Z hZ ξ w hξ hw).differentiableOn

private lemma exp_norm_bound (ξ : ℂ) (v s B : ℝ) (hB : (ξ.re + v - 1) ^ 2 ≤ B) :
    ‖Complex.exp ((ξ + ((v : ℂ) + (s : ℂ) * I) - 1) ^ 2)‖ ≤
      Real.exp B * Real.exp (-(ξ.im + s) ^ 2) := by
  rw [Complex.norm_exp]
  have hre : ((ξ + ((v : ℂ) + (s : ℂ) * I) - 1) ^ 2).re =
      (ξ.re + v - 1) ^ 2 - (ξ.im + s) ^ 2 := by
    simp [pow_two] <;> ring
  rw [hre, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma key_ineq (A B Cc s : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ Cc)
    (hAs : A ≤ (1 + |s|) * Cc) :
    Real.exp (-s ^ 2) * ((Cc ^ 4)⁻¹ * (B ^ 2)⁻¹) ≤
      2 * ((A ^ 2)⁻¹ * ((B ^ 2)⁻¹ * (Cc ^ 2)⁻¹)) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hC0 : 0 < Cc := by linarith
  have he : Real.exp (-s ^ 2) * (1 + |s|) ^ 2 ≤ 2 := by
    have h1 : (1 + |s|) ^ 2 ≤ 2 * Real.exp (s ^ 2) := by
      have := Real.add_one_le_exp (s ^ 2)
      nlinarith [sq_abs s, abs_nonneg s, sq_nonneg (|s| - 1)]
    calc Real.exp (-s ^ 2) * (1 + |s|) ^ 2 ≤ Real.exp (-s ^ 2) * (2 * Real.exp (s ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 2 := by rw [mul_left_comm, ← Real.exp_add]; simp
  have hA2 : A ^ 2 ≤ ((1 + |s|) * Cc) ^ 2 := pow_le_pow_left₀ (by linarith) hAs 2
  have h2 : Real.exp (-s ^ 2) * A ^ 2 ≤ 2 * Cc ^ 2 := by
    calc Real.exp (-s ^ 2) * A ^ 2 ≤ Real.exp (-s ^ 2) * (((1 + |s|) * Cc) ^ 2) :=
          mul_le_mul_of_nonneg_left hA2 (Real.exp_pos _).le
      _ = (Real.exp (-s ^ 2) * (1 + |s|) ^ 2) * Cc ^ 2 := by ring
      _ ≤ 2 * Cc ^ 2 := mul_le_mul_of_nonneg_right he (by positivity)
  have e1 : Real.exp (-s ^ 2) * ((Cc ^ 4)⁻¹ * (B ^ 2)⁻¹) = Real.exp (-s ^ 2) / (Cc ^ 4 * B ^ 2) := by
    rw [div_eq_mul_inv, mul_inv]
  have e2 : 2 * ((A ^ 2)⁻¹ * ((B ^ 2)⁻¹ * (Cc ^ 2)⁻¹)) = 2 / (A ^ 2 * (B ^ 2 * Cc ^ 2)) := by
    rw [div_eq_mul_inv, mul_inv, mul_inv]
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  calc Real.exp (-s ^ 2) * (A ^ 2 * (B ^ 2 * Cc ^ 2))
      = (Real.exp (-s ^ 2) * A ^ 2) * (B ^ 2 * Cc ^ 2) := by ring
    _ ≤ (2 * Cc ^ 2) * (B ^ 2 * Cc ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 * (Cc ^ 4 * B ^ 2) := by ring

private lemma hI_inv_sq : Integrable (fun x : ℝ => ((1 + |x|) ^ 2)⁻¹) := by
  have h0 : Integrable (fun x : ℝ => (1 + |x|) ^ (-2 : ℝ)) := by
    have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num)
    simpa [Real.norm_eq_abs] using this
  refine h0.congr (Filter.Eventually.of_forall fun x => ?_)
  show (1 + |x|) ^ (-2 : ℝ) = ((1 + |x|) ^ 2)⁻¹
  rw [Real.rpow_neg (by positivity), Real.rpow_two]

private theorem rawKernel_norm_eq (u : Frequency D.recipe) (hq : 0 < frequencyNorm D.recipe u)
    (ξ : ℂ) (v y : ℝ) (p : ℝ × ℝ) (Z : ℝ) (hZ : 0 < Z) :
    ‖rawKernel D u ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I) ((v : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ =
      Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * v + Scales.yExponent * (y - 1)) *
        frequencyNorm D.recipe u ^ (-v) *
        WeightConvolution.weightModulus D ξ v y p *
        ‖rawFactor D u ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I)
          ((v : ℂ) + (p.1 : ℂ) * Complex.I)‖ := by
  unfold rawKernel
  have hZc : (0 : ℝ) < Z := hZ
  have hqc : (0 : ℝ) < frequencyNorm D.recipe u := hq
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

private theorem rawFactor_norm_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Frequency D.recipe) (ξ w z : ℂ), ξ.re = 4 → w.re = 4 →
      2 ≤ z.re → ‖rawFactor D u ξ w z‖ ≤ C * frequencyNorm D.recipe u ^ ε := by
  obtain ⟨C, hC, hp, hm, hL⟩ := right_bounds D
  obtain ⟨CE, hCE, hE⟩ := rawEuler_right D ε hε
  refine ⟨C * C * CE * C, by positivity, fun u ξ w z hξ hw hz => ?_⟩
  have hq0 := freq_pos D u
  have e : ‖rawFactor D u ξ w z‖ = ‖D.recipe.L (6 * z)‖ * ‖(pkg D).plus u w‖ *
      ‖AllRowEuler.InitialSeparation.correctionProduct D.context (rawFrequency D u) ξ w z‖ *
      ‖((pkg D).minus u ξ)⁻¹‖ := by
    unfold rawFactor
    simp only [div_eq_mul_inv, norm_mul]
  have h6 : 2 ≤ (6 * z).re := by
    have : (6 * z).re = 6 * z.re := by simp
    rw [this]; linarith
  have h1 : ‖D.recipe.L (6 * z)‖ ≤ C := (hL z hz).2.1
  have h2 : ‖(pkg D).plus u w‖ ≤ C := (hp u w hw.ge).2.1
  have h4 : ‖((pkg D).minus u ξ)⁻¹‖ ≤ C := (hm u ξ hξ.ge).2.2
  have h3 := hE u ξ w z hξ hw hz
  rw [e]
  calc _ ≤ C * C * (CE * frequencyNorm D.recipe u ^ ε) * C :=
        mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hC.le) h3 (norm_nonneg _)
          (by positivity)) h4 (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem rawKernel_bound_explicit (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (u : Frequency D.recipe) (Z : ℝ), 2 ≤ Z → ∀ σ ∈ Icc (2 : ℝ) Scales.tailShift,
      ∀ t : ℝ × ℝ × ℝ,
        ‖rawKernel D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
            ((σ : ℂ) + (t.2.2 : ℂ) * I) Z‖ ≤
          Z ^ (Scales.kernelExponent 4 4 σ) * frequencyNorm D.recipe u ^ (-σ + ε) *
            (c * (((1 + |t.1|) ^ 2)⁻¹ * (((1 + |t.2.1|) ^ 2)⁻¹ * ((1 + |t.2.2|) ^ 2)⁻¹))) := by
  obtain ⟨Cf, hCf0, hCf⟩ := rawFactor_norm_le D ε hε
  obtain ⟨CM, hCM⟩ := D.M_vertical_decay 2 Scales.tailShift (by norm_num)
    (by norm_num [Scales.tailShift]) 4
  obtain ⟨CW, hCW⟩ := D.W1Hat_vertical_decay 4 4 le_rfl 2
  refine ⟨2 * Real.exp ((Scales.tailShift + 3) ^ 2) * |CM| * |CW| * Cf, by positivity, ?_⟩
  intro u Z hZ σ hσ t
  have hZ0 : 0 < Z := by linarith
  have hq0 : 0 < frequencyNorm D.recipe u := freq_pos D u
  have hσ1 : 2 ≤ σ := hσ.1
  have hσ2 : σ ≤ Scales.tailShift := hσ.2
  obtain ⟨t1, t2, t3⟩ := t
  dsimp only
  have hK := rawKernel_norm_eq D u hq0 ((4 : ℂ) + (t1 : ℂ) * I) σ 4 (t3, t2) Z hZ0
  dsimp only at hK
  simp only [Complex.ofReal_ofNat] at hK
  have hre1 : ((4 : ℂ) + (t1 : ℂ) * I).re = 4 := by simp
  have him1 : ((4 : ℂ) + (t1 : ℂ) * I).im = t1 := by simp
  have hw : ((4 : ℂ) + (t2 : ℂ) * I).re = 4 := by simp
  have hzre : ((σ : ℂ) + (t3 : ℂ) * I).re = σ := by simp
  have hzim : ((σ : ℂ) + (t3 : ℂ) * I).im = t3 := by simp
  rw [hre1] at hK
  rw [hK]
  have hE : Scales.kernelExponent 4 4 σ = Scales.xExponent / 2 + 4 - 1 + Scales.smoothingExponent * σ + Scales.yExponent * (4 - 1) := rfl
  rw [hE]
  have hrf : ‖rawFactor D u ((4 : ℂ) + (t1 : ℂ) * I) ((4 : ℂ) + (t2 : ℂ) * I)
      ((σ : ℂ) + (t3 : ℂ) * I)‖ ≤ Cf * frequencyNorm D.recipe u ^ ε :=
    hCf u _ _ _ hre1 hw (by rw [hzre]; exact hσ1)
  have hex := exp_norm_bound ((4 : ℂ) + (t1 : ℂ) * I) σ t3 ((Scales.tailShift + 3) ^ 2)
    (by rw [hre1]; nlinarith)
  rw [him1] at hex
  have hMb := hCM ((σ : ℂ) + (t3 : ℂ) * I) (by rw [hzre]; exact hσ1) (by rw [hzre]; exact hσ2)
  rw [hzim] at hMb
  have hWb := hCW ((4 : ℂ) + (t2 : ℂ) * I) (by rw [hw]) (by rw [hw])
  have hwim : ((4 : ℂ) + (t2 : ℂ) * I).im = t2 := by simp
  rw [hwim] at hWb
  have hMn : ‖D.M ((σ : ℂ) + (t3 : ℂ) * I)‖ ≤ |CM| * ((1 + |t3|) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have := mul_comm ‖D.M ((σ : ℂ) + (t3 : ℂ) * I)‖ ((1 + |t3|) ^ 4)
    linarith [le_abs_self CM]
  have hWn : ‖D.W1Hat ((4 : ℂ) + (t2 : ℂ) * I)‖ ≤ |CW| * ((1 + |t2|) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have := mul_comm ‖D.W1Hat ((4 : ℂ) + (t2 : ℂ) * I)‖ ((1 + |t2|) ^ 2)
    linarith [le_abs_self CW]
  have hpeet : 1 + |t1| ≤ (1 + |t1 + t3|) * (1 + |t3|) := by
    have h : |t1| ≤ |t1 + t3| + |t3| := by
      rcases abs_cases t1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rcases abs_cases (t1 + t3) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      rcases abs_cases t3 with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;> linarith
    nlinarith [abs_nonneg (t1 + t3), abs_nonneg t3, mul_nonneg (abs_nonneg (t1 + t3)) (abs_nonneg t3)]
  have hkey := key_ineq (1 + |t1|) (1 + |t2|) (1 + |t3|) (t1 + t3)
    (by linarith [abs_nonneg t1]) (by linarith [abs_nonneg t2]) (by linarith [abs_nonneg t3])
    hpeet
  have hwm : WeightConvolution.weightModulus D ((4 : ℂ) + (t1 : ℂ) * I) σ 4 (t3, t2) ≤
      (2 * Real.exp ((Scales.tailShift + 3) ^ 2) * |CM| * |CW|) *
        (((1 + |t1|) ^ 2)⁻¹ * (((1 + |t2|) ^ 2)⁻¹ * ((1 + |t3|) ^ 2)⁻¹)) := by
    unfold WeightConvolution.weightModulus
    dsimp only
    simp only [Complex.ofReal_ofNat]
    rw [norm_mul, norm_mul]
    calc _ ≤ (Real.exp ((Scales.tailShift + 3) ^ 2) * Real.exp (-(t1 + t3) ^ 2)) *
          (|CM| * ((1 + |t3|) ^ 4)⁻¹) * (|CW| * ((1 + |t2|) ^ 2)⁻¹) :=
          mul_le_mul (mul_le_mul hex hMn (norm_nonneg _) (by positivity)) hWn
            (norm_nonneg _) (by positivity)
      _ = (Real.exp ((Scales.tailShift + 3) ^ 2) * |CM| * |CW|) *
          (Real.exp (-(t1 + t3) ^ 2) * (((1 + |t3|) ^ 4)⁻¹ * ((1 + |t2|) ^ 2)⁻¹)) := by ring
      _ ≤ (Real.exp ((Scales.tailShift + 3) ^ 2) * |CM| * |CW|) *
          (2 * (((1 + |t1|) ^ 2)⁻¹ * (((1 + |t2|) ^ 2)⁻¹ * ((1 + |t3|) ^ 2)⁻¹))) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = _ := by ring
  calc _ ≤ Z ^ (Scales.xExponent / 2 + 4 - 1 + Scales.smoothingExponent * σ + Scales.yExponent * (4 - 1)) *
        frequencyNorm D.recipe u ^ (-σ) *
        ((2 * Real.exp ((Scales.tailShift + 3) ^ 2) * |CM| * |CW|) *
          (((1 + |t1|) ^ 2)⁻¹ * (((1 + |t2|) ^ 2)⁻¹ * ((1 + |t3|) ^ 2)⁻¹))) *
        (Cf * frequencyNorm D.recipe u ^ ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hwm (by positivity)) hrf (norm_nonneg _)
          (by positivity)
    _ = _ := by rw [Real.rpow_add hq0]; ring

theorem rawKernel_product_majorant (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Frequency D.recipe), u ≠ principalFrequency D.recipe →
      ∀ (Z : ℝ), 2 ≤ Z → ∀ (σ : ℝ), σ ∈ Icc (2 : ℝ) Scales.tailShift → ∀ ξ w z : ℂ,
        ξ.re = 4 → w.re = 4 → z.re = σ →
        ‖rawKernel D u ξ w z Z‖ ≤
          C * Z ^ (Scales.kernelExponent 4 4 σ) * frequencyNorm D.recipe u ^ (-σ + ε) *
            (((1 + |ξ.im|) ^ 2)⁻¹ * ((1 + |w.im|) ^ 2)⁻¹ * ((1 + |z.im|) ^ 2)⁻¹) := by
  obtain ⟨c, hc, h⟩ := rawKernel_bound_explicit D ε hε
  refine ⟨c + 1, by linarith, fun u _ Z hZ σ hσ ξ w z hξ hw hz => ?_⟩
  have hZ0 : 0 < Z := by linarith
  have hq0 := freq_pos D u
  obtain ⟨t1, rfl⟩ : ∃ t1 : ℝ, ξ = (4 : ℂ) + (t1 : ℂ) * I :=
    ⟨ξ.im, by apply Complex.ext <;> simp [hξ]⟩
  obtain ⟨t2, rfl⟩ : ∃ t2 : ℝ, w = (4 : ℂ) + (t2 : ℂ) * I :=
    ⟨w.im, by apply Complex.ext <;> simp [hw]⟩
  obtain ⟨t3, rfl⟩ : ∃ t3 : ℝ, z = (σ : ℂ) + (t3 : ℂ) * I :=
    ⟨z.im, by apply Complex.ext <;> simp [hz]⟩
  have him1 : ((4 : ℂ) + (t1 : ℂ) * I).im = t1 := by simp
  have him2 : ((4 : ℂ) + (t2 : ℂ) * I).im = t2 := by simp
  have him3 : ((σ : ℂ) + (t3 : ℂ) * I).im = t3 := by simp
  rw [him1, him2, him3]
  have h0 := h u Z hZ σ hσ (t1, t2, t3)
  refine h0.trans ?_
  have hg : 0 ≤ ((1 + |t1|) ^ 2)⁻¹ * ((1 + |t2|) ^ 2)⁻¹ * ((1 + |t3|) ^ 2)⁻¹ := by positivity
  have hP : 0 ≤ Z ^ (Scales.kernelExponent 4 4 σ) * frequencyNorm D.recipe u ^ (-σ + ε) := by positivity
  calc Z ^ (Scales.kernelExponent 4 4 σ) * frequencyNorm D.recipe u ^ (-σ + ε) *
        (c * (((1 + |t1|) ^ 2)⁻¹ * (((1 + |t2|) ^ 2)⁻¹ * ((1 + |t3|) ^ 2)⁻¹)))
      = (c * (Z ^ (Scales.kernelExponent 4 4 σ) * frequencyNorm D.recipe u ^ (-σ + ε))) *
        (((1 + |t1|) ^ 2)⁻¹ * ((1 + |t2|) ^ 2)⁻¹ * ((1 + |t3|) ^ 2)⁻¹) := by ring
    _ ≤ ((c + 1) * (Z ^ (Scales.kernelExponent 4 4 σ) * frequencyNorm D.recipe u ^ (-σ + ε))) *
        (((1 + |t1|) ^ 2)⁻¹ * ((1 + |t2|) ^ 2)⁻¹ * ((1 + |t3|) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hg
    _ = _ := by ring

theorem rawKernel_integrable_line (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 2 ≤ Z) (ξ w : ℂ) (hξ : ξ.re = 4) (hw : w.re = 4) (σ : ℝ)
    (hσ : σ ∈ Icc (2 : ℝ) Scales.tailShift) :
    Integrable (fun t : ℝ => rawKernel D u ξ w ((σ : ℂ) + (t : ℂ) * I) Z) := by
  obtain ⟨c, hc, h⟩ := rawKernel_bound_explicit D 1 one_pos
  have hZ0 : 0 < Z := by linarith
  have hσ1 : 2 ≤ σ := hσ.1
  obtain ⟨t1, rfl⟩ : ∃ t1 : ℝ, ξ = (4 : ℂ) + (t1 : ℂ) * I :=
    ⟨ξ.im, by apply Complex.ext <;> simp [hξ]⟩
  obtain ⟨t2, rfl⟩ : ∃ t2 : ℝ, w = (4 : ℂ) + (t2 : ℂ) * I :=
    ⟨w.im, by apply Complex.ext <;> simp [hw]⟩
  have hA := rawKernel_analytic_z D u hu Z hZ0 ((4 : ℂ) + (t1 : ℂ) * I)
    ((4 : ℂ) + (t2 : ℂ) * I) hξ hw
  have hcont : Continuous (fun t : ℝ =>
      rawKernel D u ((4 : ℂ) + (t1 : ℂ) * I) ((4 : ℂ) + (t2 : ℂ) * I)
        ((σ : ℂ) + (t : ℂ) * I) Z) :=
    hA.continuousOn.comp_continuous (by fun_prop) (fun t => by
      show 1 / 6 < ((σ : ℂ) + (t : ℂ) * I).re
      simp
      linarith)
  refine Integrable.mono'
    ((hI_inv_sq.const_mul (Z ^ (Scales.kernelExponent 4 4 σ) * frequencyNorm D.recipe u ^ (-σ + 1) *
      (c * (((1 + |t1|) ^ 2)⁻¹ * ((1 + |t2|) ^ 2)⁻¹))))) hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun t => ?_)
  have := h u Z hZ σ hσ (t1, t2, t)
  refine this.trans (le_of_eq ?_)
  simp only []
  ring

theorem rawKernel_horizontal_tendsto_zero (u : Frequency D.recipe)
    (hu : u ≠ principalFrequency D.recipe) (Z : ℝ) (hZ : 2 ≤ Z) (ξ w : ℂ) (hξ : ξ.re = 4)
    (hw : w.re = 4) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in (2 : ℝ)..Scales.tailShift,
        rawKernel D u ξ w ((x : ℂ) + ((ε * T : ℝ) : ℂ) * I) Z) atTop (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := rawKernel_bound_explicit D 1 one_pos
  have hZ0 : 0 < Z := by linarith
  have hq0 : 0 < frequencyNorm D.recipe u := freq_pos D u
  obtain ⟨t1, rfl⟩ : ∃ t1 : ℝ, ξ = (4 : ℂ) + (t1 : ℂ) * I :=
    ⟨ξ.im, by apply Complex.ext <;> simp [hξ]⟩
  obtain ⟨t2, rfl⟩ : ∃ t2 : ℝ, w = (4 : ℂ) + (t2 : ℂ) * I :=
    ⟨w.im, by apply Complex.ext <;> simp [hw]⟩
  have hcontf : ContinuousOn
      (fun x : ℝ => Z ^ (Scales.kernelExponent 4 4 x) * frequencyNorm D.recipe u ^ (-x + 1))
      (Icc (2 : ℝ) Scales.tailShift) := by
    apply Continuous.continuousOn
    apply Continuous.mul
    · exact Continuous.rpow continuous_const (by unfold Scales.kernelExponent; fun_prop)
        (fun _ => Or.inl hZ0.ne')
    · exact Continuous.rpow continuous_const (by fun_prop) (fun _ => Or.inl hq0.ne')
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontf
  set Kc : ℝ := Mx * (c * (((1 + |t1|) ^ 2)⁻¹ * ((1 + |t2|) ^ 2)⁻¹)) with hKc
  have h1 : Tendsto (fun T : ℝ => (1 + T) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have h2 := tendsto_inv_atTop_zero.comp h1
  have h3 : Tendsto (fun T : ℝ => Kc * ((1 + T) ^ 2)⁻¹ * |Scales.tailShift - 2|) atTop (𝓝 0) := by
    have := (h2.const_mul Kc).mul_const |Scales.tailShift - 2|
    simpa [Function.comp_def] using this
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have habs : |ε * T| = T := by
    rcases hε with rfl | rfl <;> simp [abs_of_nonneg hT]
  have hle : (2 : ℝ) ≤ Scales.tailShift := by norm_num [Scales.tailShift]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
  rw [Set.uIoc_of_le hle] at hx
  have hxI : x ∈ Icc (2 : ℝ) Scales.tailShift := ⟨hx.1.le, hx.2⟩
  have hb := h u Z hZ x hxI (t1, t2, ε * T)
  simp only [habs] at hb
  have hm := hMx x hxI
  rw [Real.norm_eq_abs] at hm
  have hm2 := le_abs_self (Z ^ (Scales.kernelExponent 4 4 x) * frequencyNorm D.recipe u ^ (-x + 1))
  refine hb.trans ?_
  have hG : 0 ≤ c * (((1 + |t1|) ^ 2)⁻¹ * (((1 + |t2|) ^ 2)⁻¹ * ((1 + T) ^ 2)⁻¹)) := by
    positivity
  calc Z ^ (Scales.kernelExponent 4 4 x) * frequencyNorm D.recipe u ^ (-x + 1) *
        (c * (((1 + |t1|) ^ 2)⁻¹ * (((1 + |t2|) ^ 2)⁻¹ * ((1 + T) ^ 2)⁻¹)))
      ≤ Mx * (c * (((1 + |t1|) ^ 2)⁻¹ * (((1 + |t2|) ^ 2)⁻¹ * ((1 + T) ^ 2)⁻¹))) :=
        mul_le_mul_of_nonneg_right (hm2.trans hm) hG
    _ = Kc * ((1 + T) ^ 2)⁻¹ := by rw [hKc]; ring

theorem Iz_shift_two_R (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 2 ≤ Z) (ξ w : ℂ) (hξ : ξ.re = 4) (hw : w.re = 4) :
    Iz D u ξ w 2 Z = Iz D u ξ w Scales.tailShift Z := by
  show comparisonVerticalIntegral 2 (fun z => rawKernel D u ξ w z Z) =
    comparisonVerticalIntegral Scales.tailShift (fun z => rawKernel D u ξ w z Z)
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hA := rawKernel_analytic_z D u hu Z hZ0 ξ w hξ hw
  have hR : (3 : ℝ) < Scales.tailShift := by norm_num [Scales.tailShift]
  have hcont : ContinuousAt (fun z : ℂ => rawKernel D u ξ w z Z) 3 :=
    (hA 3 (by simp only [Set.mem_setOf_eq]; norm_num)).continuousAt
  have hres : Tendsto (fun z : ℂ => (z - 3) * rawKernel D u ξ w z Z) (𝓝[≠] (3 : ℂ)) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ => (z - 3) * rawKernel D u ξ w z Z) (𝓝 (3 : ℂ))
        (𝓝 ((3 - 3) * rawKernel D u ξ w 3 Z)) :=
      ((continuous_id.sub continuous_const).continuousAt.mul hcont).tendsto
    simp only [sub_self, zero_mul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hf : DifferentiableOn ℂ (fun z : ℂ => rawKernel D u ξ w z Z)
      (comparisonClosedStrip 2 Scales.tailShift \ {(3 : ℂ)}) := by
    intro z hz
    have hz1 : z ∈ {z : ℂ | 1 / 6 < z.re} := by
      have h1 : (2 : ℝ) ≤ z.re := hz.1.1
      show 1 / 6 < z.re
      linarith
    exact ((hA z hz1).differentiableAt).differentiableWithinAt
  have hbot0 := rawKernel_horizontal_tendsto_zero D u hu Z hZ ξ w hξ hw (-1) (Or.inr rfl)
  have htop0 := rawKernel_horizontal_tendsto_zero D u hu Z hZ ξ w hξ hw 1 (Or.inl rfl)
  simp only [neg_one_mul] at hbot0
  simp only [one_mul] at htop0
  have key := DedekindZetaZeroFree.Quantitative.SimplePoleVerticalShift.verticalIntegral_sub_eq_residue
    (a := 2) (b := Scales.tailShift) (p := (3 : ℂ)) (f := fun z : ℂ => rawKernel D u ξ w z Z)
    (res := 0)
    (by norm_num) (by norm_num; exact hR) hf hres
    (rawKernel_integrable_line D u hu Z hZ ξ w hξ hw 2 ⟨le_rfl, by linarith⟩)
    (rawKernel_integrable_line D u hu Z hZ ξ w hξ hw Scales.tailShift ⟨by linarith, le_rfl⟩)
    hbot0 htop0
  linear_combination -key

private lemma cvi_congr {σ : ℝ} {f g : ℂ → ℂ}
    (h : ∀ t : ℝ, f ((σ : ℂ) + (t : ℂ) * Complex.I) = g ((σ : ℂ) + (t : ℂ) * Complex.I)) :
    comparisonVerticalIntegral σ f = comparisonVerticalIntegral σ g := by
  unfold comparisonVerticalIntegral
  simp only [h]

theorem initialRowIntegral_eq_triple_R (u : Frequency D.recipe)
    (hu : u ≠ principalFrequency D.recipe) (Z : ℝ) (hZ : 2 ≤ Z) :
    initialRowIntegral D u Z = triple D u 4 4 Scales.tailShift Z := by
  unfold initialRowIntegral triple
  refine cvi_congr (fun t => ?_)
  unfold Iwz
  refine cvi_congr (fun s => ?_)
  exact Iz_shift_two_R D u hu Z hZ _ _ (by simp) (by simp)

theorem triple_norm_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Frequency D.recipe), u ≠ principalFrequency D.recipe →
      ∀ (Z : ℝ), 2 ≤ Z →
      Integrable (fun t : ℝ × ℝ × ℝ =>
        rawKernel D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
          (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) Z) ∧
      ∫ t : ℝ × ℝ × ℝ, ‖rawKernel D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
          (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) Z‖ ≤
        C * Z ^ (Scales.kernelExponent 4 4 Scales.tailShift) * frequencyNorm D.recipe u ^ (-Scales.tailShift + ε) := by
  obtain ⟨c, hc, h⟩ := rawKernel_bound_explicit D ε hε
  obtain ⟨I0, hI0⟩ : ∃ I0 : ℝ, I0 = ∫ x : ℝ, ((1 + |x|) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hI0nn : 0 ≤ I0 := by
    rw [hI0]; exact integral_nonneg (fun x => by positivity)
  obtain ⟨Cm, hCm, -, H2, -⟩ := right_bounds D
  refine ⟨c * I0 ^ 3 + 1, by positivity, ?_⟩
  intro u hu Z hZ
  have hZ0 : 0 < Z := by linarith
  have hq0 : 0 < frequencyNorm D.recipe u := freq_pos D u
  have hRmem : Scales.tailShift ∈ Icc (2 : ℝ) Scales.tailShift := ⟨by norm_num [Scales.tailShift], le_rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : ℝ,
      B = Z ^ (Scales.kernelExponent 4 4 Scales.tailShift) * frequencyNorm D.recipe u ^ (-Scales.tailShift + ε) :=
    ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBd]; positivity
  have hgint : Integrable (fun t : ℝ × ℝ × ℝ => B * (c * (((1 + |t.1|) ^ 2)⁻¹ *
      (((1 + |t.2.1|) ^ 2)⁻¹ * ((1 + |t.2.2|) ^ 2)⁻¹)))) :=
    ((hI_inv_sq.mul_prod (hI_inv_sq.mul_prod hI_inv_sq)).const_mul c).const_mul B
  have hR6 : (1 / 6 : ℝ) < Scales.tailShift := by norm_num [Scales.tailShift]
  have hd : ∀ t : ℝ × ℝ × ℝ, DifferentiableAt ℂ
      (fun p : ℂ × ℂ × ℂ => rawKernel D u p.1 p.2.1 p.2.2 Z)
      (((4 : ℂ) + (t.1 : ℂ) * I, (4 : ℂ) + (t.2.1 : ℂ) * I,
        ((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) : ℂ × ℂ × ℂ) := by
    intro t
    have h1 : ((4 : ℂ) + (t.1 : ℂ) * I).re = 4 := by simp
    have h2 : ((4 : ℂ) + (t.2.1 : ℂ) * I).re = 4 := by simp
    have h3 : (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I).re = Scales.tailShift := by simp
    have hz : (1 / 6 : ℝ) < (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I).re := by
      rw [h3]; exact hR6
    exact RawKernelRegularity31.rawKernel_differentiableAt D u hu Z hZ0 _
      (mem_OmegaStar_line _ h1 h2 hz) hz (H2 u _ h1.ge).1
  have hmap : Continuous (fun t : ℝ × ℝ × ℝ =>
      (((4 : ℂ) + (t.1 : ℂ) * I, (4 : ℂ) + (t.2.1 : ℂ) * I,
        ((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) : ℂ × ℂ × ℂ)) := by fun_prop
  have hcont : Continuous (fun t : ℝ × ℝ × ℝ =>
      rawKernel D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
        (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) Z) := by
    refine continuous_iff_continuousAt.2 (fun t => ?_)
    exact ContinuousAt.comp
      (g := fun p : ℂ × ℂ × ℂ => rawKernel D u p.1 p.2.1 p.2.2 Z)
      (f := fun t : ℝ × ℝ × ℝ =>
        (((4 : ℂ) + (t.1 : ℂ) * I, (4 : ℂ) + (t.2.1 : ℂ) * I,
          ((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) : ℂ × ℂ × ℂ))
      (x := t) (hd t).continuousAt hmap.continuousAt
  have hbound : ∀ t : ℝ × ℝ × ℝ,
      ‖rawKernel D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
        (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) Z‖ ≤
      B * (c * (((1 + |t.1|) ^ 2)⁻¹ * (((1 + |t.2.1|) ^ 2)⁻¹ * ((1 + |t.2.2|) ^ 2)⁻¹))) := by
    intro t
    rw [hBd]
    exact h u Z hZ Scales.tailShift hRmem t
  have hKint : Integrable (fun t : ℝ × ℝ × ℝ =>
      rawKernel D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
        (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) Z) :=
    Integrable.mono' hgint hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  refine ⟨hKint, ?_⟩
  have e2 : ∫ y : ℝ × ℝ, ((1 + |y.1|) ^ 2)⁻¹ * ((1 + |y.2|) ^ 2)⁻¹ = I0 * I0 := by
    rw [hI0]
    exact integral_prod_mul (fun x : ℝ => ((1 + |x|) ^ 2)⁻¹) (fun x : ℝ => ((1 + |x|) ^ 2)⁻¹)
  have e3 : ∫ t : ℝ × ℝ × ℝ, ((1 + |t.1|) ^ 2)⁻¹ *
      (((1 + |t.2.1|) ^ 2)⁻¹ * ((1 + |t.2.2|) ^ 2)⁻¹) = I0 * (I0 * I0) := by
    have := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))
      (fun x : ℝ => ((1 + |x|) ^ 2)⁻¹)
      (fun y : ℝ × ℝ => ((1 + |y.1|) ^ 2)⁻¹ * ((1 + |y.2|) ^ 2)⁻¹)
    rw [e2, ← hI0] at this
    exact this
  calc ∫ t : ℝ × ℝ × ℝ, ‖rawKernel D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
          (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) Z‖
      ≤ ∫ t : ℝ × ℝ × ℝ, B * (c * (((1 + |t.1|) ^ 2)⁻¹ *
          (((1 + |t.2.1|) ^ 2)⁻¹ * ((1 + |t.2.2|) ^ 2)⁻¹))) :=
        integral_mono hKint.norm hgint hbound
    _ = B * (c * I0 ^ 3) := by
        rw [integral_const_mul, integral_const_mul, e3]; ring
    _ ≤ B * (c * I0 ^ 3 + 1) := mul_le_mul_of_nonneg_left (by linarith) hB0
    _ = _ := by rw [hBd]; ring

end

end DedekindZetaZeroFree.Quantitative.RawLargeZControls31

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.LowFrequencyBound
section






namespace DedekindZetaZeroFree.Quantitative.LowNormRowBound

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel DedekindZetaZeroFree.Quantitative.RowLowContour
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def lowNormRows : Set D.Row := dyadRows D 1 \ principalRows D

theorem lowNormRows_finite : (lowNormRows D).Finite :=
  (ActualRowCount.dyadRows_finite D 1).subset Set.diff_subset

theorem lowNorm_initial_eq (Z : ℝ) (hZ : 2 ≤ Z) :
    J D (lowNormRows D) 4 4 2 Z = JCont D (lowNormRows D) Scales.rightLine Scales.wLine Scales.zLine Z := by
  unfold J JCont
  refine finsum_mem_congr rfl ?_
  intro u hu
  have hne : u.u ≠ 1 := fun h => hu.2 h
  have h1 := FixedLowRowContour.fixedRow_initial_eq D u hne Z hZ
  rw [FixedLowRowContour.J_singleton] at h1
  exact h1

theorem lowNorm_row_bound_exists (u : D.Row) :
    ∃ Cu : ℝ, 0 < Cu ∧ (u ∈ lowNormRows D → ∀ Z : ℝ, 2 ≤ Z →
      ‖FixedLowRowContour.rowIntegral D (FixedLowRowContour.lowRowFactor D) u
          Scales.rightLine Scales.wLine Scales.zLine Z‖ ≤
        Cu * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine)) := by
  by_cases hu : u ∈ lowNormRows D
  · have hne : u.u ≠ 1 := fun h => hu.2 h
    obtain ⟨Cu, hC, h⟩ := FixedLowRowContour.fixedRow_low_bound D u hne
    exact ⟨Cu, hC, fun _ => h⟩
  · exact ⟨1, one_pos, fun h => absurd h hu⟩

theorem lowNorm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖J D (lowNormRows D) 4 4 2 Z‖ ≤ C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) := by
  choose c hc0 hc using lowNorm_row_bound_exists D
  have hfin := lowNormRows_finite D
  refine ⟨1 + ∑ u ∈ hfin.toFinset, c u, ?_, ?_⟩
  · have : 0 ≤ ∑ u ∈ hfin.toFinset, c u :=
      Finset.sum_nonneg (fun u _ => (hc0 u).le)
    linarith
  intro Z hZ
  have hZ0 : 0 < Z := by linarith
  have hZE : 0 ≤ Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) := Real.rpow_nonneg hZ0.le _
  rw [lowNorm_initial_eq D Z hZ]
  unfold JCont
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine le_trans (norm_sum_le _ _) ?_
  have hsum : ∑ u ∈ hfin.toFinset, c u * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) ≤
      (1 + ∑ u ∈ hfin.toFinset, c u) * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hZE
  refine le_trans (Finset.sum_le_sum (fun u hu => ?_)) hsum
  exact (hc u) ((hfin.mem_toFinset).mp hu) Z hZ

theorem lowNorm_rows_small_k0 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖J D (dyadRows D ((2 : ℝ) ^ (0 : ℕ)) \ principalRows D) 4 4 2 Z‖ ≤
        C * Z ^ (Scales.mainExponent - 471999 / 10000000 + ε) := by
  obtain ⟨C, hC, h⟩ := lowNorm_bound D
  refine ⟨C, hC, fun Z hZ => ?_⟩
  rw [pow_zero]
  refine (h Z hZ).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  have h1 := E_relative
  have hδ : Scales.contourOffset = 1 / 10000000 := rfl
  linarith

end

end DedekindZetaZeroFree.Quantitative.LowNormRowBound

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.SmallFrequencySum
section






namespace DedekindZetaZeroFree.Quantitative.RowsSmall

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

noncomputable def smallDyadSum (Z : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (⌊Real.logb 2 (Z ^ Scales.smallCutoffExponent)⌋₊ + 1),
    J D (dyadRows D ((2 : ℝ) ^ k) \ principalRows D) 4 4 2 Z

private lemma count_bound (ε : ℝ) (hε : 0 < ε) (Z : ℝ) (hZ : 2 ≤ Z) :
    ((⌊Real.logb 2 (Z ^ Scales.smallCutoffExponent)⌋₊ + 1 : ℕ) : ℝ) ≤
      (Scales.smallCutoffExponent / (Real.log 2 * (ε / 2)) + 1) * Z ^ (ε / 2) := by
  have hZ0 : (0:ℝ) < Z := by linarith
  have hZ1 : (1:ℝ) ≤ Z := by linarith
  have hs : (0:ℝ) < ε / 2 := by linarith
  have hκ : (0:ℝ) < Scales.smallCutoffExponent := by unfold Scales.smallCutoffExponent; norm_num
  have hl2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogZ : 0 ≤ Real.log Z := Real.log_nonneg hZ1
  have hpow : (0:ℝ) < Z ^ Scales.smallCutoffExponent := Real.rpow_pos_of_pos hZ0 _
  have hL0 : 0 ≤ Real.logb 2 (Z ^ Scales.smallCutoffExponent) := by
    apply Real.logb_nonneg (by norm_num)
    exact Real.one_le_rpow hZ1 (by unfold Scales.smallCutoffExponent; norm_num)
  have hfl : ((⌊Real.logb 2 (Z ^ Scales.smallCutoffExponent)⌋₊ : ℕ) : ℝ) ≤ Real.logb 2 (Z ^ Scales.smallCutoffExponent) :=
    Nat.floor_le hL0
  have hLeq : Real.logb 2 (Z ^ Scales.smallCutoffExponent) = Scales.smallCutoffExponent * Real.log Z / Real.log 2 := by
    unfold Real.logb
    rw [Real.log_rpow hZ0]
  have ht : Real.log Z ≤ Z ^ (ε / 2) / (ε / 2) := Real.log_le_rpow_div hZ0.le hs
  have ht' : Real.log Z * (ε / 2) ≤ Z ^ (ε / 2) := by
    rwa [le_div_iff₀ hs] at ht
  have hcoef : 0 ≤ Scales.smallCutoffExponent / (Real.log 2 * (ε / 2)) :=
    div_nonneg hκ.le (mul_nonneg hl2.le hs.le)
  have key : Scales.smallCutoffExponent * Real.log Z / Real.log 2
      = (Scales.smallCutoffExponent / (Real.log 2 * (ε / 2))) * (Real.log Z * (ε / 2)) := by
    have hl2' : Real.log 2 ≠ 0 := hl2.ne'
    have hε' : ε ≠ 0 := hε.ne'
    field_simp <;> ring
  have hLle : Real.logb 2 (Z ^ Scales.smallCutoffExponent)
      ≤ (Scales.smallCutoffExponent / (Real.log 2 * (ε / 2))) * Z ^ (ε / 2) := by
    rw [hLeq, key]
    exact mul_le_mul_of_nonneg_left ht' hcoef
  push_cast
  calc ((⌊Real.logb 2 (Z ^ Scales.smallCutoffExponent)⌋₊ : ℕ) : ℝ) + 1
      ≤ (Scales.smallCutoffExponent / (Real.log 2 * (ε / 2))) * Z ^ (ε / 2) + 1 * 1 := by
        have : (1:ℝ) ≤ Z ^ (ε / 2) := Real.one_le_rpow hZ1 hs.le
        linarith
    _ ≤ (Scales.smallCutoffExponent / (Real.log 2 * (ε / 2))) * Z ^ (ε / 2) + Z ^ (ε / 2) := by
        have : (1:ℝ) ≤ Z ^ (ε / 2) := Real.one_le_rpow hZ1 hs.le
        linarith
    _ = (Scales.smallCutoffExponent / (Real.log 2 * (ε / 2)) + 1) * Z ^ (ε / 2) := by ring

theorem rows_small (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖smallDyadSum D Z‖ ≤ C * Z ^ (Scales.mainExponent - 471999 / 10000000 + ε) := by
  obtain ⟨A0, hA0, hk0⟩ := LowNormRowBound.lowNorm_rows_small_k0 D (ε / 2) (by linarith)
  obtain ⟨Cc, hCc, hcount⟩ := ActualRowCount.dyadRows_count D
  obtain ⟨Cε, hCε, hJ⟩ := RowLowContour.JCont_bound D Cc 1 hCc (ε / 2) (by linarith)
  have hs : (0:ℝ) < ε / 2 := by linarith
  have hκ : (0:ℝ) < Scales.smallCutoffExponent := by unfold Scales.smallCutoffExponent; norm_num
  have hl2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hK : (0:ℝ) < Scales.smallCutoffExponent / (Real.log 2 * (ε / 2)) + 1 := by
    have := div_nonneg hκ.le (mul_nonneg hl2.le hs.le)
    linarith
  have hd : Scales.contourOffset = 1 / 10000000 := by unfold Scales.contourOffset; norm_num
  have hE := RowLowContour.E_relative
  refine ⟨(A0 + Cε) * (Scales.smallCutoffExponent / (Real.log 2 * (ε / 2)) + 1), mul_pos (by linarith) hK,
    ?_⟩
  intro Z hZ
  have hZ0 : (0:ℝ) < Z := by linarith
  have hZ1 : (1:ℝ) ≤ Z := by linarith
  have hpow : (0:ℝ) < Z ^ Scales.smallCutoffExponent := Real.rpow_pos_of_pos hZ0 _
  have hL0 : 0 ≤ Real.logb 2 (Z ^ Scales.smallCutoffExponent) := by
    apply Real.logb_nonneg (by norm_num)
    exact Real.one_le_rpow hZ1 (by unfold Scales.smallCutoffExponent; norm_num)
  have hfl : ((⌊Real.logb 2 (Z ^ Scales.smallCutoffExponent)⌋₊ : ℕ) : ℝ) ≤ Real.logb 2 (Z ^ Scales.smallCutoffExponent) :=
    Nat.floor_le hL0
  have hZθ : 0 ≤ Z ^ (Scales.mainExponent - 471999 / 10000000 + ε / 2) := Real.rpow_nonneg hZ0.le _
  have hB0 : 0 ≤ (A0 + Cε) * Z ^ (Scales.mainExponent - 471999 / 10000000 + ε / 2) :=
    mul_nonneg (by linarith) hZθ
  have hterm : ∀ k ∈ Finset.range (⌊Real.logb 2 (Z ^ Scales.smallCutoffExponent)⌋₊ + 1),
      ‖J D (dyadRows D ((2 : ℝ) ^ k) \ principalRows D) 4 4 2 Z‖
        ≤ (A0 + Cε) * Z ^ (Scales.mainExponent - 471999 / 10000000 + ε / 2) := by
    intro k hk
    have hkN : k ≤ ⌊Real.logb 2 (Z ^ Scales.smallCutoffExponent)⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have h0 := hk0 Z hZ
      nlinarith [mul_nonneg hCε.le hZθ]
    · have hU2 : (2:ℝ) ≤ (2:ℝ) ^ k := by
        calc (2:ℝ) = (2:ℝ) ^ 1 := by norm_num
          _ ≤ (2:ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have hUZ : (2:ℝ) ^ k ≤ Z ^ Scales.smallCutoffExponent := by
        have hk' : (k:ℝ) ≤ Real.logb 2 (Z ^ Scales.smallCutoffExponent) :=
          le_trans (Nat.cast_le.mpr hkN) hfl
        have h2 : (2:ℝ) ^ (k:ℝ) ≤ (2:ℝ) ^ (Real.logb 2 (Z ^ Scales.smallCutoffExponent)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hk'
        rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hpow] at h2
        exact h2
      have hUs : ((2:ℝ) ^ k) ^ (1 + 1 / 25 + ε / 2) ≤ (Z ^ Scales.smallCutoffExponent) ^ (1 + 1 / 25 + ε / 2) :=
        Real.rpow_le_rpow (by positivity) hUZ (by linarith)
      have hZs : (Z ^ Scales.smallCutoffExponent) ^ (1 + 1 / 25 + ε / 2)
          = Z ^ (Scales.smallCutoffExponent * (1 + 1 / 25 + ε / 2)) :=
        (Real.rpow_mul hZ0.le _ _).symm
      have hexp : Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine + Scales.smallCutoffExponent * (1 + 1 / 25 + ε / 2)
          ≤ Scales.mainExponent - 471999 / 10000000 + ε / 2 := by
        unfold Scales.smallCutoffExponent
        linarith
      have hCsub : (dyadRows D ((2 : ℝ) ^ k) \ principalRows D)
          ⊆ {u : D.Row | u.u ≠ (1 : ↥D.recipe.A.R)} ∩ dyadRows D ((2 : ℝ) ^ k) :=
        fun u hu => ⟨fun h1 => hu.2 h1, hu.1⟩
      obtain ⟨hfinU, hcardU⟩ := hcount ((2 : ℝ) ^ k) (by linarith)
      have hfin : (dyadRows D ((2 : ℝ) ^ k) \ principalRows D).Finite :=
        hfinU.subset (fun u hu => hu.1)
      have hcard : ((dyadRows D ((2 : ℝ) ^ k) \ principalRows D).ncard : ℝ)
          ≤ Cc * ((2 : ℝ) ^ k) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
        have h1 : (dyadRows D ((2 : ℝ) ^ k) \ principalRows D).ncard
            ≤ (dyadRows D ((2 : ℝ) ^ k)).ncard :=
          Set.ncard_le_ncard (fun u hu => hu.1) hfinU
        have h1' : ((dyadRows D ((2 : ℝ) ^ k) \ principalRows D).ncard : ℝ)
            ≤ ((dyadRows D ((2 : ℝ) ^ k)).ncard : ℝ) := by exact_mod_cast h1
        linarith
      have hb := hJ ((2 : ℝ) ^ k) Z hU2 hZ _ hCsub hfin hcard
      have hJe := RowLowContour.J_initial_eq D ((2 : ℝ) ^ k) Z hU2 hZ _ hCsub hfin
      rw [hJe]
      have hEnn : 0 ≤ Cε * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) :=
        mul_nonneg hCε.le (Real.rpow_nonneg hZ0.le _)
      calc ‖RowLowContour.JCont D _ Scales.rightLine Scales.wLine Scales.zLine Z‖
          ≤ Cε * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * ((2 : ℝ) ^ k) ^ (1 + 1 / 25 + ε / 2) := hb
        _ ≤ Cε * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * (Z ^ Scales.smallCutoffExponent) ^ (1 + 1 / 25 + ε / 2) :=
            mul_le_mul_of_nonneg_left hUs hEnn
        _ = Cε * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine + Scales.smallCutoffExponent * (1 + 1 / 25 + ε / 2)) := by
            rw [hZs, Real.rpow_add hZ0, mul_assoc]
        _ ≤ Cε * Z ^ (Scales.mainExponent - 471999 / 10000000 + ε / 2) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ1 hexp) hCε.le
        _ ≤ (A0 + Cε) * Z ^ (Scales.mainExponent - 471999 / 10000000 + ε / 2) :=
            mul_le_mul_of_nonneg_right (by linarith) hZθ
  unfold smallDyadSum
  calc ‖∑ k ∈ Finset.range (⌊Real.logb 2 (Z ^ Scales.smallCutoffExponent)⌋₊ + 1),
        J D (dyadRows D ((2 : ℝ) ^ k) \ principalRows D) 4 4 2 Z‖
      ≤ ∑ k ∈ Finset.range (⌊Real.logb 2 (Z ^ Scales.smallCutoffExponent)⌋₊ + 1),
          ‖J D (dyadRows D ((2 : ℝ) ^ k) \ principalRows D) 4 4 2 Z‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (⌊Real.logb 2 (Z ^ Scales.smallCutoffExponent)⌋₊ + 1),
          (A0 + Cε) * Z ^ (Scales.mainExponent - 471999 / 10000000 + ε / 2) :=
        Finset.sum_le_sum hterm
    _ = ((⌊Real.logb 2 (Z ^ Scales.smallCutoffExponent)⌋₊ + 1 : ℕ) : ℝ)
          * ((A0 + Cε) * Z ^ (Scales.mainExponent - 471999 / 10000000 + ε / 2)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((Scales.smallCutoffExponent / (Real.log 2 * (ε / 2)) + 1) * Z ^ (ε / 2))
          * ((A0 + Cε) * Z ^ (Scales.mainExponent - 471999 / 10000000 + ε / 2)) :=
        mul_le_mul_of_nonneg_right (count_bound ε hε Z hZ) hB0
    _ = ((A0 + Cε) * (Scales.smallCutoffExponent / (Real.log 2 * (ε / 2)) + 1))
          * Z ^ (Scales.mainExponent - 471999 / 10000000 + ε) := by
        have hsum : ε / 2 + (Scales.mainExponent - 471999 / 10000000 + ε / 2)
            = Scales.mainExponent - 471999 / 10000000 + ε := by ring
        rw [← hsum, Real.rpow_add hZ0 (ε / 2) (Scales.mainExponent - 471999 / 10000000 + ε / 2)]
        ring

end DedekindZetaZeroFree.Quantitative.RowsSmall

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.FrequencySupport
section






namespace DedekindZetaZeroFree.Quantitative.InitialFrequencySupport

noncomputable section

open DedekindZetaZeroFree NumberField
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem initial_all_frequency_partition (D : FixedData S η) (Z : ℝ) (hZ : 0 < Z) :
    D.Iscale Z = ∑' u : D.Row, PoissonFrequencyDecomposition.rowIntegral D u Z +
      PoissonFrequencyDecomposition.omittedSum D Z :=
  (PoissonFrequencyDecomposition.Iscale_eq_rows_add_omitted D Z hZ).2.2.2.2.2.2.2.2

end

end DedekindZetaZeroFree.Quantitative.InitialFrequencySupport

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.TripleMellinIdentity
section






namespace DedekindZetaZeroFree.Quantitative.PoissonIdentity

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory PoissonKernel
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def repRows : Set D.Row :=
  {u | ∃ h : u.toFrequency.u ≠ 0,
    (⟨u.toFrequency.u, h⟩ : ThetaReflectionData.Row D.recipe.A) ∈ D.recipe.probe.frequencies.reps}

def rowIntegral (u : D.Row) (Z : ℝ) : ℂ :=
  comparisonVerticalIntegral 4 (fun ξ => wzIntegral D u ξ 4 2 Z)

def rowIntegrand (u : D.Row) (Z : ℝ) (t : ℝ × ℝ × ℝ) : ℂ :=
  K D u ((4 : ℂ) + (t.1 : ℂ) * Complex.I) ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
    ((2 : ℂ) + (t.2.2 : ℂ) * Complex.I) Z

theorem principalRows_inter_repRows_finite : (principalRows D ∩ repRows D).Finite := by
  apply Set.Subsingleton.finite
  intro a ha b hb
  exact ActualRowCount.principal_row_unique D ha.1 hb.1

theorem dyadRows_inter_repRows_finite (U : ℝ) : (dyadRows D U ∩ repRows D).Finite :=
  (ActualRowCount.dyadRows_finite D U).subset Set.inter_subset_left

open PoissonInitialBridge

theorem repRows_eq_univ : repRows D = Set.univ :=
  Set.eq_univ_of_forall fun u => u.isRep

def repEquiv : repRows D ≃ D.Row where
  toFun u := u.val
  invFun u := ⟨u, u.isRep⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem countable_row : Countable D.Row := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  haveI : Countable D.recipe.A.R := by infer_instance
  exact (ActualRowCount.row_u_injective D).countable

def complementKernel (Z : ℝ) (t : ℝ × ℝ × ℝ) : ℂ :=
  ∑' i : ↥(PoissonFrequencyDecomposition.allowedIndices D)ᶜ,
    NormalizedProbe.initialTripleMellinSummand D.recipe.probe
      (Scales.xScale Z) (Scales.yScale Z) Z i.val t

theorem Iscale_eq_sum_rowIntegral (Z : ℝ) (hZ : 0 < Z) :
    (∀ u ∈ repRows D, Integrable (rowIntegrand D u Z)) ∧
    Summable (fun u : repRows D => ∫ t : ℝ × ℝ × ℝ, ‖rowIntegrand D u.val Z t‖) ∧
    (∀ u ∈ repRows D,
      rowIntegral D u Z = (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∫ t : ℝ × ℝ × ℝ, rowIntegrand D u Z t) ∧
    Summable (fun u : repRows D => rowIntegral D u.val Z) ∧
    Summable (fun i : ↥(PoissonFrequencyDecomposition.allowedIndices D)ᶜ => ∫ t : ℝ × ℝ × ℝ,
      ‖NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z i.val t‖) ∧
    Integrable (complementKernel D Z) ∧
    PoissonFrequencyDecomposition.omittedSum D Z =
      (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∫ t : ℝ × ℝ × ℝ, complementKernel D Z t ∧
    D.Iscale Z = (2 * (Real.pi : ℂ))⁻¹ ^ 3 *
      (∫ t : ℝ × ℝ × ℝ, ∑' u : repRows D, rowIntegrand D u.val Z t) +
      (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∫ t : ℝ × ℝ × ℝ, complementKernel D Z t ∧
    D.Iscale Z = ∑' u : repRows D, rowIntegral D u.val Z +
      PoissonFrequencyDecomposition.omittedSum D Z := by
  letI := countable_row D
  obtain ⟨hint0, hnorm0, h30, hsumrow0, hcn, _, hci, homit, hsplit0⟩ :=
    PoissonFrequencyDecomposition.Iscale_eq_rows_add_omitted D Z hZ
  have hint : ∀ u : D.Row, Integrable (rowIntegrand D u Z) := fun u => hint0 u
  have hnorm : Summable (fun u : D.Row => ∫ t : ℝ × ℝ × ℝ, ‖rowIntegrand D u Z t‖) := hnorm0
  have h3 : ∀ u : D.Row, rowIntegral D u Z =
      (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∫ t : ℝ × ℝ × ℝ, rowIntegrand D u Z t := fun u => h30 u
  have hsumrow : Summable (fun u : D.Row => rowIntegral D u Z) := hsumrow0
  have hsplit : D.Iscale Z = ∑' u : D.Row, rowIntegral D u Z +
      PoissonFrequencyDecomposition.omittedSum D Z := hsplit0
  have hci' : Integrable (complementKernel D Z) := hci
  have homit' : PoissonFrequencyDecomposition.omittedSum D Z =
      (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∫ t : ℝ × ℝ × ℝ, complementKernel D Z t := homit
  have hI := integral_tsum_of_summable_integral_norm
    (F := fun (u : D.Row) (t : ℝ × ℝ × ℝ) => rowIntegrand D u Z t) hint hnorm
  have hsumInt : ∑' u : D.Row, rowIntegral D u Z =
      (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∫ t : ℝ × ℝ × ℝ, ∑' u : D.Row, rowIntegrand D u Z t := by
    calc ∑' u : D.Row, rowIntegral D u Z
        = ∑' u : D.Row, (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∫ t : ℝ × ℝ × ℝ, rowIntegrand D u Z t :=
          tsum_congr h3
      _ = (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∑' u : D.Row, ∫ t : ℝ × ℝ × ℝ, rowIntegrand D u Z t :=
          tsum_mul_left
      _ = (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∫ t : ℝ × ℝ × ℝ, ∑' u : D.Row, rowIntegrand D u Z t :=
          congrArg (fun x => (2 * (Real.pi : ℂ))⁻¹ ^ 3 * x) hI
  have hrepI : ∀ t : ℝ × ℝ × ℝ, ∑' u : repRows D, rowIntegrand D u.val Z t =
      ∑' u : D.Row, rowIntegrand D u Z t :=
    fun t => (repEquiv D).tsum_eq (fun u => rowIntegrand D u Z t)
  have hrepR : ∑' u : repRows D, rowIntegral D u.val Z = ∑' u : D.Row, rowIntegral D u Z :=
    (repEquiv D).tsum_eq (fun u => rowIntegral D u Z)
  refine ⟨fun u _ => hint u, (Equiv.summable_iff (repEquiv D)).mpr hnorm,
    fun u _ => h3 u, (Equiv.summable_iff (repEquiv D)).mpr hsumrow, hcn, hci', homit', ?_, ?_⟩
  · calc D.Iscale Z = ∑' u : D.Row, rowIntegral D u Z +
          PoissonFrequencyDecomposition.omittedSum D Z := hsplit
      _ = (2 * (Real.pi : ℂ))⁻¹ ^ 3 * (∫ t : ℝ × ℝ × ℝ, ∑' u : D.Row, rowIntegrand D u Z t) +
          (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∫ t : ℝ × ℝ × ℝ, complementKernel D Z t := by
          exact congrArg₂ (· + ·) hsumInt homit'
      _ = (2 * (Real.pi : ℂ))⁻¹ ^ 3 *
          (∫ t : ℝ × ℝ × ℝ, ∑' u : repRows D, rowIntegrand D u.val Z t) +
          (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∫ t : ℝ × ℝ × ℝ, complementKernel D Z t := by
          simp only [hrepI]
  · rw [hrepR]
    exact hsplit

theorem Iscale_eq_principal_add_nonprincipal (Z : ℝ) (hZ : 0 < Z) :
    D.Iscale Z = J D (principalRows D ∩ repRows D) 4 4 2 Z +
      ∑' u : (repRows D \ principalRows D : Set D.Row), rowIntegral D u.val Z +
      PoissonFrequencyDecomposition.omittedSum D Z := by
  obtain ⟨_, _, _, hsumrow, _, _, _, _, h7⟩ := Iscale_eq_sum_rowIntegral D Z hZ
  have hsum : Summable (fun u : D.Row => rowIntegral D u Z) :=
    (Equiv.summable_iff (repEquiv D)).mp hsumrow
  have hpr : principalRows D = {ActualRowCount.principalRow D} := by
    ext r
    exact ActualRowCount.u_eq_one_iff D
  have hJ : J D (principalRows D ∩ repRows D) 4 4 2 Z =
      rowIntegral D (ActualRowCount.principalRow D) Z := by
    rw [repRows_eq_univ, Set.inter_univ, hpr]
    unfold J
    rw [finsum_mem_singleton]
    rfl
  have hset : (repRows D \ principalRows D : Set D.Row) =
      ({ActualRowCount.principalRow D} : Set D.Row)ᶜ := by
    rw [repRows_eq_univ, hpr, Set.compl_eq_univ_diff]
  have hnp : ∑' u : (repRows D \ principalRows D : Set D.Row), rowIntegral D u.val Z =
      ∑' u : D.Row, if u = ActualRowCount.principalRow D then 0 else rowIntegral D u Z := by
    rw [hset]
    refine (tsum_subtype (({ActualRowCount.principalRow D} : Set D.Row)ᶜ)
      (fun u => rowIntegral D u Z)).trans (tsum_congr fun u => ?_)
    by_cases h : u = ActualRowCount.principalRow D
    · simp [Set.indicator_apply, h]
    · simp [Set.indicator_apply, h]
  have hrep : ∑' u : repRows D, rowIntegral D u.val Z = ∑' u : D.Row, rowIntegral D u Z :=
    (repEquiv D).tsum_eq (fun u => rowIntegral D u Z)
  rw [h7, hrep, hJ, hnp]
  exact congrArg (fun x => x + PoissonFrequencyDecomposition.omittedSum D Z)
    (hsum.tsum_eq_add_tsum_ite (ActualRowCount.principalRow D))

private def Tset (k : ℕ) : Set D.Row :=
  (dyadRows D ((2 : ℝ) ^ k) ∩ repRows D) \ principalRows D

private theorem dyad_unique {q : ℝ} {j k : ℕ} (hj1 : (2 : ℝ) ^ j ≤ q) (hj2 : q < 2 * 2 ^ j)
    (hk1 : (2 : ℝ) ^ k ≤ q) (hk2 : q < 2 * 2 ^ k) : j = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : (2 : ℝ) ^ (j + 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h
    rw [pow_succ] at h'
    linarith
  · have h' : (2 : ℝ) ^ (k + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) h
    rw [pow_succ] at h'
    linarith

theorem nonprincipal_eq_sum_dyads (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun k : ℕ =>
      J D ((dyadRows D ((2 : ℝ) ^ k) ∩ repRows D) \ principalRows D) 4 4 2 Z) ∧
    ∑' u : (repRows D \ principalRows D : Set D.Row), rowIntegral D u.val Z =
      ∑' k : ℕ, J D ((dyadRows D ((2 : ℝ) ^ k) ∩ repRows D) \ principalRows D) 4 4 2 Z := by
  obtain ⟨_, _, _, hsumrow, _, _, _, _, _⟩ := Iscale_eq_sum_rowIntegral D Z hZ
  have hsum : Summable (fun u : D.Row => rowIntegral D u Z) :=
    (Equiv.summable_iff (repEquiv D)).mp hsumrow
  have hTfin : ∀ k, (Tset D k).Finite := fun k =>
    ((ActualRowCount.dyadRows_finite D ((2 : ℝ) ^ k)).subset
      (fun x hx => hx.1.1))
  let φ : (Σ k : ℕ, ↥(Tset D k)) → D.Row := fun p => p.2.val
  have hφinj : Function.Injective φ := by
    rintro ⟨k, x, hx⟩ ⟨k', x', hx'⟩ h
    have h' : x = x' := h
    subst h'
    have hk : k = k' := dyad_unique hx.1.1.1 hx.1.1.2 hx'.1.1.1 hx'.1.1.2
    subst hk
    rfl
  have hrange : Set.range φ = (repRows D \ principalRows D : Set D.Row) := by
    ext r
    constructor
    · rintro ⟨⟨k, x, hx⟩, rfl⟩
      exact ⟨hx.1.2, hx.2⟩
    · rintro ⟨hr1, hr2⟩
      obtain ⟨k, hk⟩ := ActualRowCount.exists_dyad D r
      exact ⟨⟨k, r, ⟨⟨hk, hr1⟩, hr2⟩⟩, rfl⟩
  have hg : Summable (fun p : (Σ k : ℕ, ↥(Tset D k)) => rowIntegral D (φ p) Z) :=
    hsum.comp_injective hφinj
  have hfib : ∀ k, ∑' c : ↥(Tset D k), rowIntegral D c.val Z =
      J D ((dyadRows D ((2 : ℝ) ^ k) ∩ repRows D) \ principalRows D) 4 4 2 Z := by
    intro k
    have hf := hTfin k
    have hJdef : J D (Tset D k) 4 4 2 Z = ∑ᶠ u ∈ Tset D k, rowIntegral D u Z := rfl
    show _ = J D (Tset D k) 4 4 2 Z
    rw [hJdef, finsum_mem_def]
    refine (tsum_subtype (Tset D k) (fun u => rowIntegral D u Z)).trans ?_
    exact tsum_eq_finsum (hf.subset (Set.support_indicator_subset))
  have hfun : (fun k : ℕ => ∑' c : ↥(Tset D k), rowIntegral D c.val Z) =
      fun k : ℕ => J D ((dyadRows D ((2 : ℝ) ^ k) ∩ repRows D) \ principalRows D) 4 4 2 Z :=
    funext hfib
  refine ⟨?_, ?_⟩
  · rw [← hfun]
    exact hg.sigma
  · rw [← hrange, tsum_range (fun u => rowIntegral D u Z) hφinj, hg.tsum_sigma, ← hfun]

end

end DedekindZetaZeroFree.Quantitative.PoissonIdentity

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.HorizontalAndTailBounds
section






namespace DedekindZetaZeroFree.Quantitative.RowsHeightErrors

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel DedekindZetaZeroFree.Quantitative.DetectorDef
  DedekindZetaZeroFree.Quantitative.DetectorHeight DedekindZetaZeroFree.Quantitative.RowsExceptional DedekindZetaZeroFree.Quantitative.RowGoodDeform
  DedekindZetaZeroFree.Quantitative.RowsGoodCentral

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

section helpers

open MeasureTheory

lemma Jhoriz_norm_le (G : Set D.Row) (hG : G.Finite) (sgn x₀ x₁ y v T Z K : ℝ)
    (hK : ∀ u ∈ G, ∀ σ ∈ Set.uIcc x₀ x₁,
      ‖wzIntegral D u ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) y v Z‖ ≤ K) :
    ‖Jhoriz D G sgn x₀ x₁ y v T Z‖ ≤ (G.ncard : ℝ) * ((2 * Real.pi)⁻¹ * (K * |x₁ - x₀|)) := by
  unfold Jhoriz
  rw [finsum_mem_eq_finite_toFinset_sum _ hG]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ u ∈ hG.toFinset, ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ σ in x₀..x₁, wzIntegral D u ((σ : ℂ) + (sgn * T : ℝ) * Complex.I) y v Z‖ ≤
      (2 * Real.pi)⁻¹ * (K * |x₁ - x₀|) := by
    intro u hu
    have hu' : u ∈ G := hG.mem_toFinset.1 hu
    rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real]
    simp only [Complex.norm_ofNat, mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun σ hσ => ?_)
    exact hK u hu' σ (Set.uIoc_subset_uIcc hσ)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card G hG]

lemma Jtail_norm_le (G : Set D.Row) (hG : G.Finite) (x y v T Z K B : ℝ) (hB : 2 ≤ B)
    (hT : 0 ≤ T) (hK0 : 0 ≤ K)
    (hK : ∀ u ∈ G, ∀ t : ℝ, T < |t| →
      ‖wzIntegral D u ((x : ℂ) + (t : ℂ) * Complex.I) y v Z‖ ≤ K * (1 + |t|) ^ (-B)) :
    ‖Jtail D G x y v T Z‖ ≤ (G.ncard : ℝ) *
      ((2 * Real.pi)⁻¹ * (K * (1 + T) ^ (-(B - 2)) * ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ)))) := by
  unfold Jtail
  rw [finsum_mem_eq_finite_toFinset_sum _ hG]
  refine (norm_sum_le _ _).trans ?_
  have hint : Integrable (fun t : ℝ => (1 + |t|) ^ (-(2 : ℝ))) := by
    have := integrable_one_add_norm (μ := volume) (E := ℝ) (r := (2 : ℝ)) (by norm_num)
    simpa [Real.norm_eq_abs] using this
  have hmeas : MeasurableSet {t : ℝ | T < |t|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hterm : ∀ u ∈ hG.toFinset, ‖(2 * (Real.pi : ℂ))⁻¹ *
      ∫ t in {t : ℝ | T < |t|}, wzIntegral D u ((x : ℂ) + (t : ℂ) * Complex.I) y v Z‖ ≤
      (2 * Real.pi)⁻¹ * (K * (1 + T) ^ (-(B - 2)) * ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ))) := by
    intro u hu
    have hu' : u ∈ G := hG.mem_toFinset.1 hu
    rw [norm_mul, norm_inv, norm_mul]
    simp only [Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hT1 : 0 ≤ (1 + T) ^ (-(B - 2)) := Real.rpow_nonneg (by linarith) _
    have hg : Integrable (fun t : ℝ => K * (1 + T) ^ (-(B - 2)) * (1 + |t|) ^ (-(2 : ℝ))) :=
      hint.const_mul _
    calc ‖∫ t in {t : ℝ | T < |t|}, wzIntegral D u ((x : ℂ) + (t : ℂ) * Complex.I) y v Z‖
        ≤ ∫ t in {t : ℝ | T < |t|}, K * (1 + T) ^ (-(B - 2)) * (1 + |t|) ^ (-(2 : ℝ)) := by
          refine norm_integral_le_of_norm_le hg.restrict ?_
          refine (ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall fun t ht => ?_)
          have ht' : T < |t| := ht
          refine (hK u hu' t ht').trans ?_
          have h1 : (1 + |t|) ^ (-B) = (1 + |t|) ^ (-(B - 2)) * (1 + |t|) ^ (-(2 : ℝ)) := by
            rw [← Real.rpow_add (by positivity)]; congr 1; ring
          have h2 : (1 + |t|) ^ (-(B - 2)) ≤ (1 + T) ^ (-(B - 2)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
          rw [h1, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK0) (by positivity)
      _ ≤ ∫ t : ℝ, K * (1 + T) ^ (-(B - 2)) * (1 + |t|) ^ (-(2 : ℝ)) :=
          setIntegral_le_integral hg (Filter.Eventually.of_forall fun t => by
            have : 0 ≤ (1 + |t|) ^ (-(2 : ℝ)) := Real.rpow_nonneg (by positivity) _
            exact mul_nonneg (mul_nonneg hK0 hT1) this)
      _ = K * (1 + T) ^ (-(B - 2)) * ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ)) := by
          rw [integral_const_mul]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card G hG]

theorem dyad_row_count :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      (dyadRows D U).Finite ∧ ((dyadRows D U).ncard : ℝ) ≤ C * U :=
  DedekindZetaZeroFree.Quantitative.ActualRowCount.dyadRows_count D

lemma entireNumerator (u : D.Row) (hu : u.u ≠ 1) : RowKernelGrowth.EntireNumerator D u := by
  obtain ⟨hp, -⟩ := RowNonprincipal.inducers_nonprincipal D u hu
  obtain ⟨g, hg, hgeq⟩ := RowHeckeBridge.hecke_exists_entire D.recipe.A (D.inducers u).plus hp
  refine ⟨fun s => DedekindZetaZeroFree.Detector.finiteEulerDeletionMask F (RowHeckeBridge.deletionSet D u)
      (fun v => (D.inducers u).plus.character v.asIdeal) s * g s,
    (RowHeckeBridge.mask_differentiable D.recipe.A (D.inducers u).plus hp _
      (RowHeckeBridge.deletionSet_finite D u)).mul hg, fun s hs => ?_⟩
  have hs0 : 0 < s.re := by linarith
  simp only
  rw [RowHeckeBridge.Lpsi_eq_mask_mul D u hp s hs, hgeq s hs0]

theorem wz_height_bound (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ Z : ℝ, 1 ≤ Z → ∀ U : ℝ, U₀ ≤ U →
      ∀ u ∈ goodRows D ρ U, ∀ ξ : ℂ, Scales.goodLine ≤ ξ.re → ξ.re ≤ Scales.rightLine →
        (|ξ.im| = U ^ ρ ∨ (ξ.re = Scales.rightLine ∧ U ^ ρ ≤ |ξ.im|)) →
        ‖wzIntegral D u ξ Scales.wLine Scales.zLine Z‖ ≤
          C * Z ^ Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine * U ^ (1 / 25 + ε) *
            (1 + |ξ.im|) ^ (-B) := by
  obtain ⟨C₁, hC₁, U₁, hU₁, h₁⟩ :=
    RowKernelGrowth.wzIntegral_decay_rect D A_F ρ hA hconv hρ ε hε B hB
  obtain ⟨C₂, hC₂, h₂⟩ := RowKernelGrowth.wzIntegral_decay_right D A_F hconv ε hε B hB
  have hρpos : 0 < ρ := hρ.1
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, max U₁ 2, le_max_right _ _,
    fun Z hZ U hU u hu ξ hξ1 hξ2 hξ => ?_⟩
  have hU1 : U₁ ≤ U := le_trans (le_max_left _ _) hU
  have hU2 : 2 ≤ U := le_trans (le_max_right _ _) hU
  have hZpos : 0 < Z := by linarith
  have hUpos : 0 < U := by linarith
  obtain ⟨⟨hq1, hq2⟩, hnp, hexc⟩ := hu
  have hu1 : u.u ≠ 1 := hnp
  have hent : RowKernelGrowth.EntireNumerator D u := entireNumerator D u hu1
  have hUe : U ^ ((11 / 25 : ℝ) + ε - Scales.zLine) = U ^ (1 / 25 + ε) := by
    congr 1; unfold Scales.zLine; ring
  have hT : 0 ≤ U ^ ρ := Real.rpow_nonneg hUpos.le _
  have hT1 : 1 ≤ U ^ ρ := Real.one_le_rpow (by linarith) hρpos.le
  rcases hξ with him | ⟨hre, him⟩
  · have hle : |ξ.im| ≤ 2 * U ^ ρ := by rw [him]; linarith
    have h := h₁ U hU1 u hu1 hent hq1 hq2 hexc ξ Z hZpos hξ1 hξ2 hle
    have hZe : Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1))
        ≤ Z ^ Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine := by
      refine Real.rpow_le_rpow_of_exponent_le hZ ?_
      unfold Scales.kernelExponent; linarith
    rw [hUe] at h
    refine h.trans ?_
    gcongr
    exact le_max_left _ _
  · have hξeq : ξ = (Scales.rightLine : ℂ) + (ξ.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    have h := h₂ U hU2 u hu1 hent hq1 hq2 ξ.im Z hZpos
    rw [← hξeq, hUe] at h
    have hZe : Z ^ (Scales.xExponent / 2 + Scales.rightLine - 1 + Scales.smoothingExponent * Scales.zLine +
        Scales.yExponent * (Scales.wLine - 1)) ≤ Z ^ Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine := by
      refine Real.rpow_le_rpow_of_exponent_le hZ ?_
      unfold Scales.kernelExponent; linarith
    refine h.trans ?_
    gcongr
    exact le_max_right _ _

end helpers

def heightErrors (ρ U Z : ℝ) : ℂ :=
  Jhoriz D (goodRows D ρ U) 1 Scales.goodLine Scales.rightLine Scales.wLine Scales.zLine (U ^ ρ) Z +
  Jhoriz D (goodRows D ρ U) (-1) Scales.rightLine Scales.goodLine Scales.wLine Scales.zLine (U ^ ρ) Z +
  Jtail D (goodRows D ρ U) Scales.rightLine Scales.wLine Scales.zLine (U ^ ρ) Z

theorem rows_height_errors_dyad (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) (A₁ : ℝ) (hA₁ : 0 < A₁) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ Z : ℝ, 2 ≤ Z → ∀ U : ℝ, U₀ ≤ U →
      Z ^ Scales.smallCutoffExponent < U → U ≤ Z ^ Scales.largeCutoffExponent →
        ‖heightErrors D ρ U Z‖ ≤
          C * Z ^ Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine * U ^ (26 / 25 + ε - ρ * A₁) := by
  have hρpos : 0 < ρ := hρ.1
  obtain ⟨Cw, hCw, U₁, hU₁, hw⟩ :=
    wz_height_bound D A_F ρ hA hconv hρ (A₁ + 2) ε (by linarith) hε
  obtain ⟨Cr, hCr, hrow⟩ := dyad_row_count D
  obtain ⟨I2, hI2⟩ : ∃ I2 : ℝ, I2 = ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ)) := ⟨_, rfl⟩
  have hI2nn : 0 ≤ I2 := by
    rw [hI2]; exact MeasureTheory.integral_nonneg (fun t => Real.rpow_nonneg (by positivity) _)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ,
      c₀ = (2 * Real.pi)⁻¹ * (2 * |Scales.rightLine - Scales.goodLine| + I2) := ⟨_, rfl⟩
  have hc₀nn : 0 ≤ c₀ := by rw [hc₀]; positivity
  refine ⟨Cr * Cw * (c₀ + 1), mul_pos (mul_pos hCr hCw) (by linarith), U₁, hU₁,
    fun Z hZ U hU _ _ => ?_⟩
  have hU2 : 2 ≤ U := le_trans hU₁ hU
  have hUU : U₁ ≤ U := hU
  have hxle : Scales.goodLine ≤ Scales.rightLine := by
    unfold Scales.goodLine Scales.rightLine Scales.contourOffset; norm_num
  have hGsub : goodRows D ρ U ⊆ dyadRows D U := fun u hu => hu.1
  obtain ⟨hfinD, hcard⟩ := hrow U (by linarith)
  have hGfin : (goodRows D ρ U).Finite := hfinD.subset hGsub
  have hGcard : ((goodRows D ρ U).ncard : ℝ) ≤ Cr * U :=
    (Nat.cast_le.2 (Set.ncard_le_ncard hGsub hfinD)).trans hcard
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = Cw * Z ^ Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine *
      U ^ (1 / 25 + ε) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKd]; positivity
  have hT1 : 1 ≤ U ^ ρ := Real.one_le_rpow (by linarith) hρpos.le
  have hside : ∀ s : ℝ, |s| = 1 → ∀ u ∈ goodRows D ρ U, ∀ σ ∈ Set.uIcc Scales.goodLine Scales.rightLine,
      ‖wzIntegral D u ((σ : ℂ) + ((s * U ^ ρ : ℝ) : ℂ) * Complex.I) Scales.wLine Scales.zLine Z‖ ≤
        K * (1 + U ^ ρ) ^ (-(A₁ + 2)) := by
    intro s hs u hu σ hσ
    rw [Set.uIcc_of_le hxle] at hσ
    have hre : ((σ : ℂ) + ((s * U ^ ρ : ℝ) : ℂ) * Complex.I).re = σ := by simp
    have him : ((σ : ℂ) + ((s * U ^ ρ : ℝ) : ℂ) * Complex.I).im = s * U ^ ρ := by simp
    have habs : |s * U ^ ρ| = U ^ ρ := by
      rw [abs_mul, hs, one_mul, abs_of_nonneg (by linarith)]
    have := hw Z (by linarith) U hUU u hu ((σ : ℂ) + ((s * U ^ ρ : ℝ) : ℂ) * Complex.I)
      (by rw [hre]; exact hσ.1) (by rw [hre]; exact hσ.2)
      (Or.inl (by rw [him, habs]))
    rw [him, habs] at this
    rw [hKd]; exact this
  have htail : ∀ u ∈ goodRows D ρ U, ∀ t : ℝ, U ^ ρ < |t| →
      ‖wzIntegral D u ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z‖ ≤
        K * (1 + |t|) ^ (-(A₁ + 2)) := by
    intro u hu t ht
    have hre : ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I).re = Scales.rightLine := by simp
    have him : ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    have := hw Z (by linarith) U hUU u hu ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I)
      (by rw [hre]; exact hxle) (by rw [hre])
      (Or.inr ⟨hre, by rw [him]; exact ht.le⟩)
    rw [him] at this
    rw [hKd]; exact this
  have hh1 := Jhoriz_norm_le D (goodRows D ρ U) hGfin 1 Scales.goodLine Scales.rightLine Scales.wLine
    Scales.zLine (U ^ ρ) Z _ (hside 1 (by simp))
  have hh2 := Jhoriz_norm_le D (goodRows D ρ U) hGfin (-1) Scales.rightLine Scales.goodLine Scales.wLine
    Scales.zLine (U ^ ρ) Z _
    (fun u hu σ hσ => hside (-1) (by simp) u hu σ (by rwa [Set.uIcc_comm] at hσ))
  have ht := Jtail_norm_le D (goodRows D ρ U) hGfin Scales.rightLine Scales.wLine Scales.zLine (U ^ ρ) Z K
    (A₁ + 2) (by linarith) (by linarith) hK0 htail
  rw [abs_sub_comm] at hh2
  rw [← hI2] at ht
  have hν : (1 + U ^ ρ) ^ (-(A₁ + 2 - 2)) ≤ U ^ (-(ρ * A₁)) := by
    have e1 : -(A₁ + 2 - 2) = -A₁ := by ring
    rw [e1]
    calc (1 + U ^ ρ) ^ (-A₁) ≤ (U ^ ρ) ^ (-A₁) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      _ = U ^ (-(ρ * A₁)) := by
          rw [← Real.rpow_mul (by linarith)]; congr 1; ring
  have hν' : (1 + U ^ ρ) ^ (-(A₁ + 2)) ≤ U ^ (-(ρ * A₁)) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hν
  have hν0 : 0 ≤ U ^ (-(ρ * A₁)) := Real.rpow_nonneg (by linarith) _
  have hQ : (0 : ℝ) ≤ Cr * U := by positivity
  have hh1' : ‖Jhoriz D (goodRows D ρ U) 1 Scales.goodLine Scales.rightLine Scales.wLine Scales.zLine (U ^ ρ) Z‖ ≤
      Cr * U * ((2 * Real.pi)⁻¹ * (K * U ^ (-(ρ * A₁)) * |Scales.rightLine - Scales.goodLine|)) := by
    refine hh1.trans ?_
    gcongr
  have hh2' : ‖Jhoriz D (goodRows D ρ U) (-1) Scales.rightLine Scales.goodLine Scales.wLine Scales.zLine (U ^ ρ) Z‖ ≤
      Cr * U * ((2 * Real.pi)⁻¹ * (K * U ^ (-(ρ * A₁)) * |Scales.rightLine - Scales.goodLine|)) := by
    refine hh2.trans ?_
    gcongr
  have ht' : ‖Jtail D (goodRows D ρ U) Scales.rightLine Scales.wLine Scales.zLine (U ^ ρ) Z‖ ≤
      Cr * U * ((2 * Real.pi)⁻¹ * (K * U ^ (-(ρ * A₁)) * I2)) := by
    refine ht.trans ?_
    gcongr
  have hX : U * U ^ (1 / 25 + ε) * U ^ (-(ρ * A₁)) = U ^ (26 / 25 + ε - ρ * A₁) := by
    rw [show 26 / 25 + ε - ρ * A₁ = 1 + (1 / 25 + ε) + (-(ρ * A₁)) by ring,
      Real.rpow_add (by linarith : (0 : ℝ) < U) (1 + (1 / 25 + ε)) (-(ρ * A₁)),
      Real.rpow_add (by linarith : (0 : ℝ) < U) 1 (1 / 25 + ε), Real.rpow_one]
  have hM : 0 ≤ Cr * Cw * Z ^ Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine * U ^ (26 / 25 + ε - ρ * A₁) := by
    positivity
  unfold heightErrors
  calc ‖Jhoriz D (goodRows D ρ U) 1 Scales.goodLine Scales.rightLine Scales.wLine Scales.zLine (U ^ ρ) Z +
        Jhoriz D (goodRows D ρ U) (-1) Scales.rightLine Scales.goodLine Scales.wLine Scales.zLine (U ^ ρ) Z +
        Jtail D (goodRows D ρ U) Scales.rightLine Scales.wLine Scales.zLine (U ^ ρ) Z‖
      ≤ ‖Jhoriz D (goodRows D ρ U) 1 Scales.goodLine Scales.rightLine Scales.wLine Scales.zLine (U ^ ρ) Z‖ +
        ‖Jhoriz D (goodRows D ρ U) (-1) Scales.rightLine Scales.goodLine Scales.wLine Scales.zLine (U ^ ρ) Z‖ +
        ‖Jtail D (goodRows D ρ U) Scales.rightLine Scales.wLine Scales.zLine (U ^ ρ) Z‖ := norm_add₃_le
    _ ≤ Cr * U * ((2 * Real.pi)⁻¹ * (K * U ^ (-(ρ * A₁)) * |Scales.rightLine - Scales.goodLine|)) +
        Cr * U * ((2 * Real.pi)⁻¹ * (K * U ^ (-(ρ * A₁)) * |Scales.rightLine - Scales.goodLine|)) +
        Cr * U * ((2 * Real.pi)⁻¹ * (K * U ^ (-(ρ * A₁)) * I2)) := by linarith
    _ = c₀ * (Cr * Cw * Z ^ Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine *
          (U * U ^ (1 / 25 + ε) * U ^ (-(ρ * A₁)))) := by
        rw [hc₀, hKd]; ring
    _ = c₀ * (Cr * Cw * Z ^ Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine *
          U ^ (26 / 25 + ε - ρ * A₁)) := by rw [hX]
    _ ≤ (c₀ + 1) * (Cr * Cw * Z ^ Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine *
          U ^ (26 / 25 + ε - ρ * A₁)) :=
        mul_le_mul_of_nonneg_right (by linarith) hM
    _ = Cr * Cw * (c₀ + 1) * Z ^ Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine *
          U ^ (26 / 25 + ε - ρ * A₁) := by ring

theorem rows_height_errors (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) (A₁ : ℝ) (hA₁ : 10 / ρ < A₁) :
    ∃ C : ℝ, 0 < C ∧ ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ Z : ℝ, Z₀ ≤ Z →
      ‖∑ k ∈ intermediateDyads Z, heightErrors D ρ ((2 : ℝ) ^ k) Z‖ ≤
        C * Z ^ (Scales.mainExponent - 1) := by
  have hρpos : 0 < ρ := hρ.1
  have hρlt : ρ < 1 / 10000 := hρ.2.1
  have hρA : 10 < ρ * A₁ := by
    rwa [div_lt_iff₀ hρpos, mul_comm] at hA₁
  have hA₁pos : 0 < A₁ := lt_trans (by positivity) hA₁
  obtain ⟨Cd, hCd, U₀, hU₀, hd⟩ :=
    rows_height_errors_dyad D A_F ρ hA hconv hρ A₁ hA₁pos (1 / 100) (by norm_num)
  refine ⟨3 * Cd, by positivity, max 2 (U₀ ^ (5 : ℝ)), le_max_left _ _, fun Z hZ => ?_⟩
  have hZ2 : 2 ≤ Z := le_trans (le_max_left _ _) hZ
  have hZ1 : 1 ≤ Z := by linarith
  have hZpos : 0 < Z := by linarith
  have hZU : U₀ ≤ Z ^ Scales.smallCutoffExponent := by
    have h5 : U₀ ^ (5 : ℝ) ≤ Z := le_trans (le_max_right _ _) hZ
    have : (U₀ ^ (5 : ℝ)) ^ Scales.smallCutoffExponent ≤ Z ^ Scales.smallCutoffExponent :=
      Real.rpow_le_rpow (by positivity) h5 (by unfold Scales.smallCutoffExponent; norm_num)
    rwa [← Real.rpow_mul (by linarith), show (5 : ℝ) * Scales.smallCutoffExponent = 1 by
      unfold Scales.smallCutoffExponent; norm_num, Real.rpow_one] at this

  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 26 / 25 + 1 / 100 - ρ * A₁ := ⟨_, rfl⟩
  have he0 : e < 0 := by rw [he]; linarith
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ, B₁ = Cd * Z ^ Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine *
      Z ^ (Scales.smallCutoffExponent * e) := ⟨_, rfl⟩
  have hB₁0 : 0 ≤ B₁ := by rw [hB₁]; positivity
  have hterm : ∀ k ∈ intermediateDyads Z, ‖heightErrors D ρ ((2 : ℝ) ^ k) Z‖ ≤ B₁ := by
    intro k hk
    unfold intermediateDyads at hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hk1, hk2⟩ := hk
    have hκpos : 0 < Z ^ Scales.smallCutoffExponent := Real.rpow_pos_of_pos hZpos _
    have hkU : Z ^ Scales.smallCutoffExponent < (2 : ℝ) ^ k := hk2
    have hkU₀ : U₀ ≤ (2 : ℝ) ^ k := le_trans hZU hkU.le
    have hkl : (2 : ℝ) ^ k ≤ Z ^ Scales.largeCutoffExponent := by
      have hy1 : 1 ≤ Z ^ Scales.largeCutoffExponent := Real.one_le_rpow hZ1 (by unfold Scales.largeCutoffExponent; norm_num)
      have hk3 : (k : ℝ) ≤ Real.logb 2 (Z ^ Scales.largeCutoffExponent) :=
        (Nat.cast_le.2 (Nat.lt_succ_iff.1 hk1)).trans
          (Nat.floor_le (Real.logb_nonneg (by norm_num) hy1))
      calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (2 : ℝ) ^ Real.logb 2 (Z ^ Scales.largeCutoffExponent) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hk3
        _ = Z ^ Scales.largeCutoffExponent := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
    have h1 := hd Z hZ2 ((2 : ℝ) ^ k) hkU₀ hkU hkl
    rw [← he] at h1
    refine h1.trans ?_
    rw [hB₁]
    have : ((2 : ℝ) ^ k) ^ e ≤ (Z ^ Scales.smallCutoffExponent) ^ e :=
      Real.rpow_le_rpow_of_nonpos hκpos hkU.le he0.le
    rw [← Real.rpow_mul hZpos.le] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hcard : ((intermediateDyads Z).card : ℝ) ≤ 3 * Z := by
    unfold intermediateDyads
    refine le_trans (Nat.cast_le.2 (Finset.card_filter_le _ _)) ?_
    rw [Finset.card_range]
    have hy1 : 1 ≤ Z ^ Scales.largeCutoffExponent := Real.one_le_rpow hZ1 (by unfold Scales.largeCutoffExponent; norm_num)
    have hyZ : Z ^ Scales.largeCutoffExponent ≤ Z := by
      calc Z ^ Scales.largeCutoffExponent ≤ Z ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hZ1 (by unfold Scales.largeCutoffExponent; norm_num)
        _ = Z := Real.rpow_one Z
    have hlog : Real.logb 2 (Z ^ Scales.largeCutoffExponent) ≤ 2 * Z := by
      unfold Real.logb
      have hl2 : 1 / 2 < Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      rw [div_le_iff₀ (by linarith)]
      have h1 : Real.log (Z ^ Scales.largeCutoffExponent) ≤ Real.log Z :=
        Real.log_le_log (by linarith) hyZ
      have h2 : Real.log Z ≤ Z - 1 := Real.log_le_sub_one_of_pos hZpos
      nlinarith
    have hfl : (⌊Real.logb 2 (Z ^ Scales.largeCutoffExponent)⌋₊ : ℝ) ≤ 2 * Z :=
      (Nat.floor_le (Real.logb_nonneg (by norm_num) hy1)).trans hlog
    push_cast
    linarith
  calc ‖∑ k ∈ intermediateDyads Z, heightErrors D ρ ((2 : ℝ) ^ k) Z‖
      ≤ ∑ k ∈ intermediateDyads Z, ‖heightErrors D ρ ((2 : ℝ) ^ k) Z‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ intermediateDyads Z, B₁ := Finset.sum_le_sum hterm
    _ = ((intermediateDyads Z).card : ℝ) * B₁ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * Z * B₁ := mul_le_mul_of_nonneg_right hcard hB₁0
    _ = 3 * Cd * Z ^ (1 + Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine + Scales.smallCutoffExponent * e) := by
        rw [Real.rpow_add hZpos, Real.rpow_add hZpos, Real.rpow_one, hB₁]; ring
    _ ≤ 3 * Cd * Z ^ (Scales.mainExponent - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Real.rpow_le_rpow_of_exponent_le hZ1 ?_
        rw [he]
        unfold Scales.kernelExponent Scales.xExponent Scales.smoothingExponent Scales.yExponent Scales.rightLine Scales.contourOffset Scales.wLine Scales.zLine
          Scales.smallCutoffExponent Scales.mainExponent
        linarith

end

end DedekindZetaZeroFree.Quantitative.RowsHeightErrors

end
