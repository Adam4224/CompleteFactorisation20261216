-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0678
public import DZ436.P0670
public import DZ436.P0434

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.InitialIntegralIdentity
section






namespace DedekindZetaZeroFree.Quantitative.PoissonInitialBridge

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory PoissonKernel
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem X_eq (Z : ℝ) : Scales.xScale Z = Z ^ (67 / 100 : ℝ) := by
  unfold Scales.xScale Scales.xExponent; norm_num

theorem Y_eq (Z : ℝ) : Scales.yScale Z = Z ^ (151 / 400 : ℝ) := by
  unfold Scales.yScale Scales.yExponent; norm_num

def initialRowIntegrand (u : D.Row) (Z : ℝ) (t : ℝ × ℝ × ℝ) : ℂ :=
  K D u ((4 : ℂ) + (t.1 : ℂ) * Complex.I) ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
    ((2 : ℂ) + (t.2.2 : ℂ) * Complex.I) Z

theorem row_mem_reps (u : D.Row) :
    ∃ h : u.toFrequency.u ≠ 0,
      (⟨u.toFrequency.u, h⟩ : ThetaReflectionData.Row D.recipe.A) ∈ D.recipe.probe.frequencies.reps :=
  FixedData.Row.u_mem_reps u

def toProbeFrequency (u : D.Row) : PrincipalMellinComparison.Frequency D.recipe :=
  ⟨⟨u.toFrequency.u, (FixedData.Row.u_mem_reps u).choose⟩,
    (FixedData.Row.u_mem_reps u).choose_spec⟩

theorem toProbeFrequency_injective : Function.Injective (toProbeFrequency D) := by
  intro u v h
  apply FixedData.Row.u_unique
  have h2 := congrArg
    (fun f : PrincipalMellinComparison.Frequency D.recipe => (f.val.val : D.recipe.A.R)) h
  exact h2

theorem repRows_eq_univ :
    {u : D.Row | ∃ h : u.toFrequency.u ≠ 0,
      (⟨u.toFrequency.u, h⟩ : ThetaReflectionData.Row D.recipe.A) ∈
        D.recipe.probe.frequencies.reps} = Set.univ :=
  Set.eq_univ_of_forall fun u => FixedData.Row.u_mem_reps u

theorem q_eq_frequencyNorm (u : D.Row) :
    D.q u = PrincipalMellinComparison.frequencyNorm D.recipe (toProbeFrequency D u) := rfl

theorem principalRows_subsingleton : (principalRows D).Subsingleton := by
  intro u hu v hv
  have hu' : u.toFrequency.u = 1 := hu
  have hv' : v.toFrequency.u = 1 := hv
  exact FixedData.Row.u_unique (hu'.trans hv'.symm)

theorem initial_majorant (Z : ℝ) (hZ : 0 < Z) :
    Integrable (NormalizedProbe.initialAbsoluteMellinMajorant D.recipe.probe
      (Scales.xScale Z) (Scales.yScale Z) Z) ∧
    (∀ i : NormalizedProbe.MellinSeriesIndex D.recipe.probe,
      Integrable (NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z i)) ∧
    Summable (fun i : NormalizedProbe.MellinSeriesIndex D.recipe.probe =>
      ∫ t : ℝ × ℝ × ℝ, ‖NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z i t‖) :=
  NormalizedProbe.tripleMellin_integrable_majorant D.recipe.probe _ _ _
    (Scales.xScale_pos Z hZ) (Scales.yScale_pos Z hZ) hZ

theorem tripleMellinWeight_eq (Z : ℝ) (hZ : 0 < Z) (ξ w z : ℂ) :
    NormalizedProbe.tripleMellinWeight D.recipe.probe (Scales.xScale Z) (Scales.yScale Z) Z ξ w z =
      (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z +
        (Scales.yExponent : ℂ) * (w - 1)) *
        Complex.exp ((ξ + z - 1) ^ 2) * D.M z * D.W1Hat w := by
  have hZc : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  have key : ∀ s : ℂ, (Z : ℂ) ^ s = comparisonRealPower Z s := by
    intro s
    unfold comparisonRealPower
    rw [Complex.cpow_def_of_ne_zero hZc, Complex.ofReal_log hZ.le]
    congr 1
    ring
  have hX : comparisonRealPower (Scales.xScale Z) (1 / 2 - z) =
      (Z : ℂ) ^ ((Scales.xExponent : ℂ) * (1 / 2 - z)) := by
    rw [key]
    unfold comparisonRealPower Scales.xScale
    rw [Real.log_rpow hZ]
    congr 1
    push_cast
    ring
  have hY : comparisonRealPower (Scales.yScale Z) (w - 1) =
      (Z : ℂ) ^ ((Scales.yExponent : ℂ) * (w - 1)) := by
    rw [key]
    unfold comparisonRealPower Scales.yScale
    rw [Real.log_rpow hZ]
    congr 1
    push_cast
    ring
  have hZ1 : comparisonRealPower Z (ξ + z - 1) = (Z : ℂ) ^ (ξ + z - 1) := (key _).symm
  have hh : (Scales.smoothingExponent : ℂ) = 1 - (Scales.xExponent : ℂ) := by
    unfold Scales.smoothingExponent Scales.xExponent
    push_cast
    ring
  have hexp : ((Scales.xExponent / 2 : ℝ) : ℂ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z +
      (Scales.yExponent : ℂ) * (w - 1) =
      (Scales.xExponent : ℂ) * (1 / 2 - z) + (ξ + z - 1) + (Scales.yExponent : ℂ) * (w - 1) := by
    rw [hh]
    push_cast
    ring
  unfold NormalizedProbe.tripleMellinWeight
  rw [hX, hY, hZ1, hexp, Complex.cpow_add _ _ hZc, Complex.cpow_add _ _ hZc]
  rfl

theorem q_pos (u : D.Row) : 0 < D.q u := by
  letI := D.recipe.probe.coefficients.finiteResidue u.toFrequency.u (FixedData.Row.u_ne_zero u)
  unfold FixedData.q
  exact_mod_cast (show 0 < FiniteTransform.exteriorNorm D.recipe.A.R.toSubring u.toFrequency.u from by
    simp only [FiniteTransform.exteriorNorm, Nat.card_eq_fintype_card]
    exact Fintype.card_pos)

theorem cpow_eq_comparisonRealPower {q : ℝ} (hq : 0 < q) (s : ℂ) :
    (q : ℂ) ^ s = comparisonRealPower q s := by
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold comparisonRealPower
  rw [Complex.cpow_def_of_ne_zero hqc, Complex.ofReal_log hq.le]
  congr 1
  ring

def strictRegion : Set (ℂ × ℂ × ℂ) := {p | 4 < p.1.re ∧ 4 < p.2.1.re ∧ 2 < p.2.2.re}

def closedRegion : Set (ℂ × ℂ × ℂ) := {p | 4 ≤ p.1.re ∧ 4 ≤ p.2.1.re ∧ 2 ≤ p.2.2.re}

theorem strictRegion_subset : strictRegion ⊆ closedRegion :=
  fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

theorem closedRegion_subset_closure : closedRegion ⊆ closure strictRegion := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := hp
  have hcont : Continuous (fun ε : ℝ => ((p.1 + (ε : ℂ), p.2.1 + (ε : ℂ), p.2.2 + (ε : ℂ)) :
      ℂ × ℂ × ℂ)) := by fun_prop
  have ht : Filter.Tendsto (fun ε : ℝ => ((p.1 + (ε : ℂ), p.2.1 + (ε : ℂ), p.2.2 + (ε : ℂ)) :
      ℂ × ℂ × ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds p) := by
    have h0 := hcont.tendsto 0
    have e : ((p.1 + ((0 : ℝ) : ℂ), p.2.1 + ((0 : ℝ) : ℂ), p.2.2 + ((0 : ℝ) : ℂ)) :
      ℂ × ℂ × ℂ) = p := by simp
    rw [e] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  refine Filter.eventually_of_mem (self_mem_nhdsWithin) (fun ε hε => ?_)
  have hε' : 0 < ε := hε
  simp only [strictRegion, Set.mem_setOf_eq, Complex.add_re, Complex.ofReal_re]
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem crp_aux (q : ℝ) (z : ℂ) (s : ℂ) :
    s = comparisonRealPower q z * (comparisonRealPower q (-z) * s) := by
  rw [← mul_assoc]
  have : comparisonRealPower q z * comparisonRealPower q (-z) = 1 := by
    unfold comparisonRealPower
    rw [← Complex.exp_add, ← add_mul, add_neg_cancel, zero_mul, Complex.exp_zero]
  rw [this, one_mul]

private theorem majorant_antitone' (i : NormalizedProbe.MellinSeriesIndex D.recipe.probe)
    {a b c a' b' c' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    NormalizedProbe.separatedSeriesMajorant D.recipe.probe i a' b' c' ≤
      NormalizedProbe.separatedSeriesMajorant D.recipe.probe i a b c := by
  have hn : ∀ I : D.recipe.A.Exterior, 1 ≤ D.recipe.A.exteriorNorm I := by
    intro I
    have hpos := D.recipe.A.exteriorNorm_pos I
    change 0 < (Ideal.absNorm I.val : ℝ) at hpos
    change (1 : ℝ) ≤ (Ideal.absNorm I.val : ℝ)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
      (show Ideal.absNorm I.val ≠ 0 by exact_mod_cast ne_of_gt hpos))
  letI := D.recipe.probe.coefficients.finiteResidue i.1.val.val i.1.val.property
  have hu : (1 : ℝ) ≤ (FiniteTransform.exteriorNorm D.recipe.A.R.toSubring i.1.val.val : ℝ) := by
    simp only [FiniteTransform.exteriorNorm, Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty
      (FiniteTransform.Residue D.recipe.A.R.toSubring i.1.val.val))
  unfold NormalizedProbe.separatedSeriesMajorant
  apply mul_le_mul
  · apply mul_le_mul
    · apply mul_le_mul
      · apply mul_le_mul
        · exact Real.rpow_le_rpow_of_exponent_le (hn _) (by linarith)
        · exact Real.rpow_le_rpow_of_exponent_le (hn _) (by linarith)
        · exact Real.rpow_nonneg (D.recipe.A.exteriorNorm_pos _).le _
        · exact Real.rpow_nonneg (D.recipe.A.exteriorNorm_pos _).le _
      · exact Real.rpow_le_rpow_of_exponent_le (hn _) (by linarith)
      · exact Real.rpow_nonneg (D.recipe.A.exteriorNorm_pos _).le _
      · exact mul_nonneg (Real.rpow_nonneg (D.recipe.A.exteriorNorm_pos _).le _)
          (Real.rpow_nonneg (D.recipe.A.exteriorNorm_pos _).le _)
    · exact Real.rpow_le_rpow_of_exponent_le (hn _) (by linarith)
    · exact Real.rpow_nonneg (D.recipe.A.exteriorNorm_pos _).le _
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (D.recipe.A.exteriorNorm_pos _).le _)
        (Real.rpow_nonneg (D.recipe.A.exteriorNorm_pos _).le _))
        (Real.rpow_nonneg (D.recipe.A.exteriorNorm_pos _).le _)
  · exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (D.recipe.A.exteriorNorm_pos _).le _)
      (Real.rpow_nonneg (D.recipe.A.exteriorNorm_pos _).le _))
      (Real.rpow_nonneg (D.recipe.A.exteriorNorm_pos _).le _))
      (Real.rpow_nonneg (D.recipe.A.exteriorNorm_pos _).le _)

theorem rawRowFactor_continuousOn (u : D.Row) :
    ContinuousOn (fun p : ℂ × ℂ × ℂ => rawRowFactor D u p.1 p.2.1 p.2.2) closedRegion := by
  have hinj : Function.Injective (fun a : ExteriorSquarefreeIdeal D.recipe.A.cS ×
      D.recipe.A.Exterior × D.recipe.A.Exterior × D.recipe.A.Exterior =>
      ((toProbeFrequency D u, a) : NormalizedProbe.MellinSeriesIndex D.recipe.probe)) :=
    fun a b h => (Prod.mk.inj h).2
  have hsum : Summable (fun a : ExteriorSquarefreeIdeal D.recipe.A.cS ×
      D.recipe.A.Exterior × D.recipe.A.Exterior × D.recipe.A.Exterior =>
      NormalizedProbe.separatedSeriesMajorant D.recipe.probe (toProbeFrequency D u, a) 4 4 2) :=
    (NormalizedProbe.separatedSeriesMajorant_summable D.recipe.probe 4 4 2 (by norm_num)
      (by norm_num) (by norm_num)).comp_injective hinj
  have hG : ContinuousOn (fun p : ℂ × ℂ × ℂ => ∑' a : ExteriorSquarefreeIdeal D.recipe.A.cS ×
      D.recipe.A.Exterior × D.recipe.A.Exterior × D.recipe.A.Exterior,
      NormalizedProbe.weightedSeparatedSummand D.recipe.probe (toProbeFrequency D u, a)
        p.1 p.2.1 p.2.2) closedRegion := by
    refine continuousOn_tsum (fun a => ?_) hsum (fun a p hp => ?_)
    · exact (NormalizedProbe.weightedSeparatedSummand_continuous D.recipe.probe
        (toProbeFrequency D u, a)).continuousOn
    · refine (NormalizedProbe.weightedSeparatedSummand_norm_le D.recipe.probe
        (toProbeFrequency D u, a) p.1 p.2.1 p.2.2).trans ?_
      exact majorant_antitone' D (toProbeFrequency D u, a) hp.1 hp.2.1 hp.2.2
  have hraw : (fun p : ℂ × ℂ × ℂ => rawRowFactor D u p.1 p.2.1 p.2.2) = fun p =>
      comparisonRealPower (FiniteTransform.exteriorNorm D.recipe.A.R.toSubring
        u.toFrequency.u : ℝ) p.2.2 * ∑' a : ExteriorSquarefreeIdeal D.recipe.A.cS ×
        D.recipe.A.Exterior × D.recipe.A.Exterior × D.recipe.A.Exterior,
      NormalizedProbe.weightedSeparatedSummand D.recipe.probe (toProbeFrequency D u, a)
        p.1 p.2.1 p.2.2 := by
    funext p
    rw [← tsum_mul_left]
    unfold rawRowFactor comparisonEulerPoissonSeries
    refine tsum_congr (fun a => ?_)
    show _ = comparisonRealPower (FiniteTransform.exteriorNorm D.recipe.A.R.toSubring
        u.toFrequency.u : ℝ) p.2.2 *
      NormalizedProbe.weightedSeparatedSummand D.recipe.probe (toProbeFrequency D u, a)
        p.1 p.2.1 p.2.2
    unfold NormalizedProbe.weightedSeparatedSummand
    exact crp_aux _ _ _
  rw [hraw]
  have hc : Continuous (fun p : ℂ × ℂ × ℂ => comparisonRealPower
      (FiniteTransform.exteriorNorm D.recipe.A.R.toSubring u.toFrequency.u : ℝ) p.2.2) := by
    unfold comparisonRealPower
    fun_prop
  exact hc.continuousOn.mul hG

theorem rowFactor_continuousOn (u : D.Row) :
    ContinuousOn (fun p : ℂ × ℂ × ℂ => rowFactor D u p.1 p.2.1 p.2.2) closedRegion := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := hp
  apply ContinuousAt.continuousWithinAt
  unfold rowFactor
  have hne1 : ∀ s : ℂ, 4 ≤ s.re → s ≠ 1 := by
    intro s hs h
    rw [h] at hs
    simp at hs
  have hz6 : (6 * p.2.2).re = 6 * p.2.2.re := by simp
  have hZ : ContinuousAt (fun p : ℂ × ℂ × ℂ => D.zetaSCont (6 * p.2.2)) p := by
    have hg : ContinuousAt D.zetaSCont (6 * p.2.2) :=
      (RightHeckeBounds.zetaSCont_analyticOnNhd D (6 * p.2.2)
        ⟨by simp only [Set.mem_setOf_eq]; rw [hz6]; linarith,
         hne1 _ (by rw [hz6]; linarith)⟩).continuousAt
    have hf : ContinuousAt (fun p : ℂ × ℂ × ℂ => 6 * p.2.2) p := by fun_prop
    exact ContinuousAt.comp (g := D.zetaSCont) (f := fun p : ℂ × ℂ × ℂ => 6 * p.2.2) hg hf
  have hP : ContinuousAt (fun p : ℂ × ℂ × ℂ => D.Lpsi u p.2.1) p := by
    have hg : ContinuousAt (D.Lpsi u) p.2.1 :=
      (D.Lpsi_analyticOnNhd u p.2.1
        ⟨by simp only [Set.mem_setOf_eq]; linarith, hne1 _ h2⟩).continuousAt
    have hf : ContinuousAt (fun p : ℂ × ℂ × ℂ => p.2.1) p := by fun_prop
    exact ContinuousAt.comp (g := D.Lpsi u) (f := fun p : ℂ × ℂ × ℂ => p.2.1) hg hf
  have hL : ContinuousAt (fun p : ℂ × ℂ × ℂ => D.Llam u p.1) p := by
    have hg : ContinuousAt (D.Llam u) p.1 :=
      (D.Llam_analyticOnNhd u p.1
        ⟨by simp only [Set.mem_setOf_eq]; linarith, hne1 _ h1⟩).continuousAt
    have hf : ContinuousAt (fun p : ℂ × ℂ × ℂ => p.1) p := by fun_prop
    exact ContinuousAt.comp (g := D.Llam u) (f := fun p : ℂ × ℂ × ℂ => p.1) hg hf
  have hLne : D.Llam u p.1 ≠ 0 := RightHeckeBounds.Llam_ne_zero_of_one_lt D u p.1 (by linarith)
  have hH : ContinuousAt (fun p : ℂ × ℂ × ℂ => EulerDomain.Hu D u p.1 p.2.1 p.2.2) p := by
    have hmem : p ∈ EulerDomain.OmegaStar := by
      simp only [EulerDomain.OmegaStar, Set.mem_setOf_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    exact (EulerContinuation.Hu_differentiableOn D u).continuousOn.continuousAt
      (EulerDomain.OmegaStar_isOpen.mem_nhds hmem)
  exact ((hZ.mul hP).div hL hLne).mul hH

theorem rowFactor_eq_raw_initial (u : D.Row) (ξ w z : ℂ) (hξ : 4 ≤ ξ.re) (hw : 4 ≤ w.re)
    (hz : 2 ≤ z.re) : rowFactor D u ξ w z = rawRowFactor D u ξ w z := by
  have hEq : Set.EqOn (fun p : ℂ × ℂ × ℂ => rowFactor D u p.1 p.2.1 p.2.2)
      (fun p : ℂ × ℂ × ℂ => rawRowFactor D u p.1 p.2.1 p.2.2) strictRegion :=
    fun p hp => rowFactor_eq_raw D u p.1 p.2.1 p.2.2 hp.1 hp.2.1 hp.2.2
  have h := Set.EqOn.of_subset_closure hEq (rowFactor_continuousOn D u)
    (rawRowFactor_continuousOn D u) strictRegion_subset closedRegion_subset_closure
  have hmem : ((ξ, w, z) : ℂ × ℂ × ℂ) ∈ closedRegion := ⟨hξ, hw, hz⟩
  have h2 := h hmem
  simp only at h2
  exact h2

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

private theorem aIndex_countable' :
    Countable (ExteriorSquarefreeIdeal D.recipe.A.cS × D.recipe.A.Exterior ×
      D.recipe.A.Exterior × D.recipe.A.Exterior) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI := exterior_countable' D
  letI : Countable (ExteriorSquarefreeIdeal D.recipe.A.cS) := by
    change Countable {I : D.recipe.A.Exterior // Squarefree I.val}
    infer_instance
  infer_instance

theorem K_eq_tsum_aux (u : D.Row) (Z : ℝ) (hZ : 0 < Z) (ξ w z : ℂ)
    (hξ : (4 : ℝ) ≤ ξ.re) (hw : (4 : ℝ) ≤ w.re) (hz : (2 : ℝ) ≤ z.re) :
    K D u ξ w z Z = ∑' a : ExteriorSquarefreeIdeal D.recipe.A.cS × D.recipe.A.Exterior ×
        D.recipe.A.Exterior × D.recipe.A.Exterior,
      NormalizedProbe.tripleMellinWeight D.recipe.probe (Scales.xScale Z) (Scales.yScale Z) Z ξ w z *
        NormalizedProbe.weightedSeparatedSummand D.recipe.probe (toProbeFrequency D u, a) ξ w z := by
  have hc : comparisonRealPower (FiniteTransform.exteriorNorm D.recipe.A.R.toSubring
      u.toFrequency.u : ℝ) (-z) = (D.q u : ℂ) ^ (-z) := by
    rw [cpow_eq_comparisonRealPower (q_pos D u)] <;> rfl
  have hfreq : (toProbeFrequency D u).val.val = u.toFrequency.u := rfl
  simp only [PoissonKernel.K, PoissonKernel.kernelWith]
  rw [rowFactor_eq_raw_initial D u ξ w z hξ hw hz]
  simp only [PoissonKernel.rawRowFactor, DedekindZetaZeroFree.comparisonEulerPoissonSeries,
    NormalizedProbe.weightedSeparatedSummand, tsum_mul_left, hfreq, FixedData.Row.u]
  rw [hc, tripleMellinWeight_eq D Z hZ ξ w z]
  ring

theorem rowIntegrand_eq_tsum (u : D.Row) (Z : ℝ) (hZ : 0 < Z) (t : ℝ × ℝ × ℝ) :
    initialRowIntegrand D u Z t =
      ∑' a, NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z (toProbeFrequency D u, a) t := by
  have h1 : (NormalizedProbe.initialMellinPoint t).1.re = 4 := by
    simp [NormalizedProbe.initialMellinPoint]
  have h2 : (NormalizedProbe.initialMellinPoint t).2.1.re = 4 := by
    simp [NormalizedProbe.initialMellinPoint]
  have h3 : (NormalizedProbe.initialMellinPoint t).2.2.re = 2 := by
    simp [NormalizedProbe.initialMellinPoint]
  show K D u (NormalizedProbe.initialMellinPoint t).1 (NormalizedProbe.initialMellinPoint t).2.1
    (NormalizedProbe.initialMellinPoint t).2.2 Z = _
  exact K_eq_tsum_aux D u Z hZ _ _ _ h1.ge h2.ge h3.ge

theorem rowIntegrand_integrable (u : D.Row) (Z : ℝ) (hZ : 0 < Z) :
    Integrable (initialRowIntegrand D u Z) := by
  obtain ⟨hmaj, hint, hsum⟩ := initial_majorant D Z hZ
  letI := aIndex_countable' D
  have heq : initialRowIntegrand D u Z = fun t => ∑' a,
      NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z (toProbeFrequency D u, a) t :=
    funext fun t => rowIntegrand_eq_tsum D u Z hZ t
  rw [heq]
  refine hmaj.mono' (AEStronglyMeasurable.tsum (fun a => (hint (toProbeFrequency D u, a)).1)) ?_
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
  have hinj : Function.Injective (fun a : ExteriorSquarefreeIdeal D.recipe.A.cS ×
      D.recipe.A.Exterior × D.recipe.A.Exterior × D.recipe.A.Exterior =>
      ((toProbeFrequency D u, a) : NormalizedProbe.MellinSeriesIndex D.recipe.probe)) :=
    fun a b h => (Prod.mk.inj h).2
  calc ‖∑' a, NormalizedProbe.initialTripleMellinSummand D.recipe.probe
          (Scales.xScale Z) (Scales.yScale Z) Z (toProbeFrequency D u, a) t‖
      ≤ ∑' a, ‖NormalizedProbe.initialTripleMellinSummand D.recipe.probe
          (Scales.xScale Z) (Scales.yScale Z) Z (toProbeFrequency D u, a) t‖ :=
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

theorem integrable_tsum_norm_bound {ι α : Type*} [Countable ι] [MeasurableSpace α]
    {μ : Measure α} (F : ι → α → ℂ) (hint : ∀ i, Integrable (F i) μ)
    (hsum : Summable fun i => ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a => ∑' i, F i a) μ ∧
      ∫ a, ‖∑' i, F i a‖ ∂μ ≤ ∑' i, ∫ a, ‖F i a‖ ∂μ := by
  have hl : ∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ ≤ ∑' i, ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := by
    calc ∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ :=
          lintegral_mono fun a => enorm_tsum_le_tsum_enorm
      _ = ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ :=
          lintegral_tsum (fun i => (hint i).aestronglyMeasurable.enorm)
      _ = _ := by
          congr 1
          ext i
          exact (ofReal_integral_norm_eq_lintegral_enorm (hint i)).symm
  have hfin : ∑' i, ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) =
      ENNReal.ofReal (∑' i, ∫ a, ‖F i a‖ ∂μ) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun a => norm_nonneg _) hsum).symm
  have hm : AEStronglyMeasurable (fun a => ∑' i, F i a) μ :=
    AEStronglyMeasurable.tsum (fun i => (hint i).1)
  have hlt : ∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ < ⊤ :=
    lt_of_le_of_lt hl (by rw [hfin]; exact ENNReal.ofReal_lt_top)
  refine ⟨⟨hm, hlt⟩, ?_⟩
  rw [integral_norm_eq_lintegral_enorm hm]
  have h0 : (0 : ℝ) ≤ ∑' i, ∫ a, ‖F i a‖ ∂μ :=
    tsum_nonneg fun i => integral_nonneg fun a => norm_nonneg _
  calc (∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ).toReal
      ≤ (ENNReal.ofReal (∑' i, ∫ a, ‖F i a‖ ∂μ)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hl.trans_eq hfin)
    _ = _ := ENNReal.toReal_ofReal h0

theorem rowIntegrand_norm_summable (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun u : D.Row => ∫ t : ℝ × ℝ × ℝ, ‖initialRowIntegrand D u Z t‖) := by
  obtain ⟨hmaj, hint, hsum⟩ := initial_majorant D Z hZ
  letI := aIndex_countable' D
  have hfib : ∀ u : D.Row, ∫ t : ℝ × ℝ × ℝ, ‖initialRowIntegrand D u Z t‖ ≤
      ∑' a, ∫ t : ℝ × ℝ × ℝ, ‖NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z (toProbeFrequency D u, a) t‖ := by
    intro u
    simp_rw [rowIntegrand_eq_tsum D u Z hZ]
    exact (integrable_tsum_norm_bound
      (fun a => NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z (toProbeFrequency D u, a))
      (fun a => hint _) (hsum.prod_factor _)).2
  have hs := hsum.prod
  have hs2 := hs.comp_injective (toProbeFrequency_injective D)
  exact Summable.of_nonneg_of_le (fun u => integral_nonneg fun t => norm_nonneg _) hfib hs2

end

end DedekindZetaZeroFree.Quantitative.PoissonInitialBridge

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.WControls
section










namespace DedekindZetaZeroFree.Quantitative.LowRowWControls

noncomputable section

open DedekindZetaZeroFree DedekindZetaZeroFree.Quantitative.LowRowKernelDefinitions Set Filter Complex
open scoped Classical Topology
open MeasureTheory

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

private theorem comb_aux {X1 X2 E M W ζ L Li H bX bE bζ bH bM bWL : ℝ}
    (hX1 : X1 ≤ bX) (hE : E ≤ bE) (hζ : ζ ≤ bζ) (hH : H ≤ bH) (hM : M ≤ bM)
    (hWL : W * L ≤ bWL)
    (X1_0 : 0 ≤ X1) (X2_0 : 0 ≤ X2) (E_0 : 0 ≤ E) (ζ0 : 0 ≤ ζ) (M0 : 0 ≤ M)
    (Li0 : 0 ≤ Li) (H0 : 0 ≤ H) (W0 : 0 ≤ W) (L0 : 0 ≤ L)
    (bX0 : 0 ≤ bX) (bE0 : 0 ≤ bE) (bζ0 : 0 ≤ bζ) (bH0 : 0 ≤ bH) (bM0 : 0 ≤ bM)
    (bWL0 : 0 ≤ bWL) :
    X1 * X2 * (E * M * W) * (ζ * L * Li * H) ≤ (bX * X2 * bE * bζ * Li * bH) * bM * bWL := by
  have h1 : X1 * X2 * E * ζ * Li * H ≤ bX * X2 * bE * bζ * Li * bH :=
    mul_le_mul
      (mul_le_mul
        (mul_le_mul (mul_le_mul (mul_le_mul hX1 le_rfl X2_0 bX0) hE E_0
          (mul_nonneg bX0 X2_0)) hζ ζ0 (mul_nonneg (mul_nonneg bX0 X2_0) bE0))
        le_rfl Li0 (mul_nonneg (mul_nonneg (mul_nonneg bX0 X2_0) bE0) bζ0))
      hH H0 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg bX0 X2_0) bE0) bζ0) Li0)
  have hb1 : 0 ≤ bX * X2 * bE * bζ * Li * bH :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg bX0 X2_0) bE0) bζ0) Li0) bH0
  have heq : X1 * X2 * (E * M * W) * (ζ * L * Li * H) =
      (X1 * X2 * E * ζ * Li * H) * M * (W * L) := by ring
  rw [heq]
  exact mul_le_mul (mul_le_mul h1 hM M0 hb1) hWL (mul_nonneg W0 L0) (mul_nonneg hb1 bM0)

theorem WL_bound (u : D.Row) (hu : u.u ≠ 1) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y t : ℝ, Scales.wLine - EulerDomain.pad / 2 ≤ y →
      y ≤ 4 + EulerDomain.pad / 2 →
      ‖D.W1Hat ((y : ℂ) + (t : ℂ) * I)‖ * ‖D.Lpsi u ((y : ℂ) + (t : ℂ) * I)‖ ≤
        C * (1 + |t|) ^ (-B) := by
  obtain ⟨A, CL, hA, hCL, hL⟩ := FixedRowStripBound.Lpsi_strip_bound D u hu
  set k : ℕ := ⌈A + B⌉₊ with hk
  obtain ⟨CW, hW⟩ := D.W1Hat_vertical_decay (Scales.wLine - EulerDomain.pad / 2)
    (4 + EulerDomain.pad / 2) (by unfold EulerDomain.pad Scales.wLine; norm_num) k
  refine ⟨CL * 2 ^ A * |CW|, by positivity, fun y t h1 h2 => ?_⟩
  have hw1 : Scales.wLine - EulerDomain.pad / 2 ≤ ((y : ℂ) + (t : ℂ) * I).re := by simpa using h1
  have hw2 : ((y : ℂ) + (t : ℂ) * I).re ≤ 4 + EulerDomain.pad / 2 := by simpa using h2
  have hL' := hL _ hw1 hw2
  have hW' := hW _ hw1 hw2
  have him : ((y : ℂ) + (t : ℂ) * I).im = t := by simp
  rw [him] at hL' hW'
  have hpos : (0 : ℝ) < 1 + |t| := by positivity
  have h2t : (2 + |t|) ^ A ≤ 2 ^ A * (1 + |t|) ^ A := by
    rw [← Real.mul_rpow (by norm_num) hpos.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) hA
  have hkA : A + B ≤ k := Nat.le_ceil _
  have hexp : (1 + |t|) ^ (A - k) ≤ (1 + |t|) ^ (-B) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]); linarith
  have hsplit : (1 + |t|) ^ A * ((1 + |t|) ^ (-(k : ℝ))) = (1 + |t|) ^ (A - k) := by
    rw [← Real.rpow_add hpos]; ring_nf
  have hkk : ((1 + |t|) ^ k : ℝ) = (1 + |t|) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
  have ha0 : 0 ≤ ‖D.W1Hat ((y : ℂ) + (t : ℂ) * I)‖ := norm_nonneg _
  have ha : ‖D.W1Hat ((y : ℂ) + (t : ℂ) * I)‖ ≤ |CW| * (1 + |t|) ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg hpos.le, ← hkk, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos k)]
    nlinarith [le_abs_self CW]
  have hLn : ‖D.Lpsi u ((y : ℂ) + (t : ℂ) * I)‖ ≤ CL * (2 ^ A * (1 + |t|) ^ A) :=
    hL'.trans (mul_le_mul_of_nonneg_left h2t hCL.le)
  have hp1 : 0 ≤ (1 + |t|) ^ A := Real.rpow_nonneg hpos.le _
  calc ‖D.W1Hat ((y : ℂ) + (t : ℂ) * I)‖ * ‖D.Lpsi u ((y : ℂ) + (t : ℂ) * I)‖
      ≤ (|CW| * (1 + |t|) ^ (-(k : ℝ))) * (CL * (2 ^ A * (1 + |t|) ^ A)) :=
        mul_le_mul ha hLn (norm_nonneg _) (by positivity)
    _ = (CL * 2 ^ A * |CW|) * ((1 + |t|) ^ A * (1 + |t|) ^ (-(k : ℝ))) := by ring
    _ = (CL * 2 ^ A * |CW|) * (1 + |t|) ^ (A - k) := by rw [hsplit]
    _ ≤ (CL * 2 ^ A * |CW|) * (1 + |t|) ^ (-B) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

theorem K_bound (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) (ξ : ℂ) (hξ : ξ.re = 4)
    (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y s t : ℝ, Scales.wLine - EulerDomain.pad / 2 ≤ y →
      y ≤ 4 + EulerDomain.pad / 2 →
      ‖PoissonKernel.K D u ξ ((y : ℂ) + (t : ℂ) * I) ((Scales.zLine : ℂ) + (s : ℂ) * I) Z‖ ≤
        C * (1 + |s|) ^ (-(2 : ℝ)) * (1 + |t|) ^ (-B) := by
  have hq : 0 < D.q u := PoissonInitialBridge.q_pos D u
  have hp : (0 : ℝ) < EulerDomain.pad := by unfold EulerDomain.pad; norm_num
  obtain ⟨CWL, hCWL0, hWL⟩ := WL_bound D u hu B
  obtain ⟨C1, hC1, hz⟩ := RowKernelGrowth.zetaSCont_line_bound D
  obtain ⟨CH, hCH, hHu⟩ := EulerSubpower.Hu_subpower_paddedBoxes D 1 one_pos
  obtain ⟨CM, hCM⟩ := D.M_vertical_decay Scales.zLine Scales.zLine
    (by unfold Scales.zLine; norm_num) le_rfl 2
  have hcont : Continuous (fun y : ℝ =>
      Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (y - 1))) :=
    continuous_const.rpow (by fun_prop) (fun _ => Or.inl hZ.ne')
  obtain ⟨CZ, hCZ⟩ := (isCompact_Icc (a := Scales.wLine - EulerDomain.pad / 2)
    (b := 4 + EulerDomain.pad / 2)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨(|CZ| * D.q u ^ (-Scales.zLine) * Real.exp ((4 + Scales.zLine - 1) ^ 2) * C1 *
    ‖(D.Llam u ξ)⁻¹‖ * (CH * D.q u ^ (1 : ℝ))) * |CM| * CWL, by positivity, ?_⟩
  intro y s t h1y h2y
  have hwre : (((y : ℂ) + (t : ℂ) * I)).re = y := by simp
  have hzre : (((Scales.zLine : ℂ) + (s : ℂ) * I)).re = Scales.zLine := by simp
  have e : ‖PoissonKernel.K D u ξ ((y : ℂ) + (t : ℂ) * I) ((Scales.zLine : ℂ) + (s : ℂ) * I) Z‖ =
      Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (y - 1)) *
        D.q u ^ (-Scales.zLine) *
        ‖Complex.exp ((ξ + ((Scales.zLine : ℂ) + (s : ℂ) * I) - 1) ^ 2) *
          D.M ((Scales.zLine : ℂ) + (s : ℂ) * I) * D.W1Hat ((y : ℂ) + (t : ℂ) * I)‖ *
        ‖PoissonKernel.rowFactor D u ξ ((y : ℂ) + (t : ℂ) * I)
          ((Scales.zLine : ℂ) + (s : ℂ) * I)‖ :=
    RowKernelGrowth.K_norm_eq D u hq ξ Scales.zLine y (s, t) Z hZ
  have eR : ‖PoissonKernel.rowFactor D u ξ ((y : ℂ) + (t : ℂ) * I)
          ((Scales.zLine : ℂ) + (s : ℂ) * I)‖ =
      ‖D.zetaSCont (6 * ((Scales.zLine : ℂ) + (s : ℂ) * I))‖ *
        ‖D.Lpsi u ((y : ℂ) + (t : ℂ) * I)‖ * ‖(D.Llam u ξ)⁻¹‖ *
        ‖EulerDomain.Hu D u ξ ((y : ℂ) + (t : ℂ) * I) ((Scales.zLine : ℂ) + (s : ℂ) * I)‖ := by
    unfold PoissonKernel.rowFactor
    simp only [div_eq_mul_inv, norm_mul]
  rw [e, eR, norm_mul, norm_mul]

  have hZb : Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (y - 1)) ≤ |CZ| := by
    have := hCZ y ⟨h1y, h2y⟩
    simp only [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_abs_self _))
  have hEb : ‖Complex.exp ((ξ + ((Scales.zLine : ℂ) + (s : ℂ) * I) - 1) ^ 2)‖ ≤
      Real.exp ((4 + Scales.zLine - 1) ^ 2) := by
    rw [Complex.norm_exp]
    have hre : ((ξ + ((Scales.zLine : ℂ) + (s : ℂ) * I) - 1) ^ 2).re =
        (ξ.re + Scales.zLine - 1) ^ 2 - (ξ.im + s) ^ 2 := by
      simp [pow_two] <;> ring
    rw [hre, hξ]
    apply Real.exp_le_exp.mpr
    linarith [sq_nonneg (ξ.im + s)]
  have hpos : (0 : ℝ) < 1 + |s| := by positivity
  have hMb : ‖D.M ((Scales.zLine : ℂ) + (s : ℂ) * I)‖ ≤ |CM| * (1 + |s|) ^ (-(2 : ℝ)) := by
    have h := hCM ((Scales.zLine : ℂ) + (s : ℂ) * I) (by rw [hzre]) (by rw [hzre])
    have him : (((Scales.zLine : ℂ) + (s : ℂ) * I)).im = s := by simp
    rw [him] at h
    have h' : (1 + |s|) ^ 2 * ‖D.M ((Scales.zLine : ℂ) + (s : ℂ) * I)‖ ≤ |CM| :=
      h.trans (le_abs_self _)
    rw [Real.rpow_neg hpos.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 2),
      mul_comm]
    exact h'
  have hmem : ((ξ, ((y : ℂ) + (t : ℂ) * I), ((Scales.zLine : ℂ) + (s : ℂ) * I)) :
      EulerDomain.Coordinates) ∈ EulerDomain.paddedBoxes := by
    have h1 : Scales.goodLine - EulerDomain.pad ≤ ξ.re := by
      rw [hξ]; unfold Scales.goodLine; linarith
    have h2 : (3 / 25 : ℝ) - EulerDomain.pad ≤ ((y : ℂ) + (t : ℂ) * I).re := by
      rw [hwre]; unfold Scales.wLine at h1y; linarith
    have h3 : (2 / 5 : ℝ) - EulerDomain.pad ≤ ((Scales.zLine : ℂ) + (s : ℂ) * I).re := by
      rw [hzre]; unfold Scales.zLine; linarith
    exact Or.inl (Or.inl ⟨h1, h2, h3⟩)
  have hHb : ‖EulerDomain.Hu D u ξ ((y : ℂ) + (t : ℂ) * I) ((Scales.zLine : ℂ) + (s : ℂ) * I)‖ ≤
      CH * D.q u ^ (1 : ℝ) := (hHu u _ hmem).2
  have hzb : ‖D.zetaSCont (6 * ((Scales.zLine : ℂ) + (s : ℂ) * I))‖ ≤ C1 :=
    hz _ hzre
  have hWL' := hWL y t h1y h2y
  have hq1 : 0 ≤ D.q u ^ (-Scales.zLine) := Real.rpow_nonneg hq.le _
  have hfin := comb_aux hZb hEb hzb hHb hMb hWL'
    (Real.rpow_nonneg hZ.le _) hq1 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg ((D.Llam u ξ)⁻¹)) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (abs_nonneg _) (Real.exp_pos _).le hC1.le
    (mul_nonneg hCH.le (Real.rpow_nonneg hq.le _))
    (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hpos.le _))
    (mul_nonneg hCWL0 (Real.rpow_nonneg (by positivity) _))
  calc _ ≤ _ := hfin
    _ = _ := by ring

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

theorem K_diffAt (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) (ξ : ℂ) (hξ : ξ.re = 4)
    (w z : ℂ) (hw : Scales.wLine - EulerDomain.pad / 2 ≤ w.re) (hz : z.re = Scales.zLine) :
    DifferentiableAt ℂ (fun w' : ℂ => PoissonKernel.K D u ξ w' z Z) w ∧
      DifferentiableAt ℂ (fun z' : ℂ => PoissonKernel.K D u ξ w z' Z) z := by
  have hq : 0 < D.q u := PoissonInitialBridge.q_pos D u
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hqc : (D.q u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hw' : (1 / 10 : ℝ) ≤ w.re := by
    unfold Scales.wLine EulerDomain.pad at hw; linarith
  have hz' : z.re = 2 / 5 := by unfold Scales.zLine at hz; exact hz
  have hmem : ((ξ, w, z) : EulerDomain.Coordinates) ∈ EulerDomain.OmegaStar := by
    show 0 < ξ.re ∧ 0 < w.re ∧ 0 < z.re ∧ 1 < 6 * z.re + w.re ∧ 1 < ξ.re + 6 * z.re ∧
      1 < ξ.re + w.re ∧ 2 < ξ.re + w.re + 6 * z.re ∧ 5 < 6 * ξ.re + 6 * z.re ∧ 1 / 2 < ξ.re ∧
      2 < 3 * ξ.re ∧ 5 / 2 < 3 * ξ.re + w.re
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hz6 : 6 * z ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [Complex.mul_re] at this
    linarith
  have hLlam : D.Llam u ξ ≠ 0 :=
    RightHeckeBounds.Llam_ne_zero_of_one_lt D u ξ (by rw [hξ]; norm_num)
  have hRF := RowAnalyticContinuation.rowFactor_differentiableAt D u hu ξ w z hmem hz6 hLlam
  have hRFw : DifferentiableAt ℂ (fun w' : ℂ => PoissonKernel.rowFactor D u ξ w' z) w := by
    have h2 : DifferentiableAt ℂ (fun w' : ℂ => ((ξ, w', z) : ℂ × ℂ × ℂ)) w :=
      (differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _))
    have h3 : DifferentiableAt ℂ ((fun p : ℂ × ℂ × ℂ => PoissonKernel.rowFactor D u p.1 p.2.1 p.2.2) ∘
        (fun w' : ℂ => ((ξ, w', z) : ℂ × ℂ × ℂ))) w := DifferentiableAt.comp w hRF h2
    exact h3
  have hRFz : DifferentiableAt ℂ (fun z' : ℂ => PoissonKernel.rowFactor D u ξ w z') z := by
    have h2 : DifferentiableAt ℂ (fun z' : ℂ => ((ξ, w, z') : ℂ × ℂ × ℂ)) z :=
      (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id)
    have h3 : DifferentiableAt ℂ ((fun p : ℂ × ℂ × ℂ => PoissonKernel.rowFactor D u p.1 p.2.1 p.2.2) ∘
        (fun z' : ℂ => ((ξ, w, z') : ℂ × ℂ × ℂ))) z := DifferentiableAt.comp z hRF h2
    exact h3
  have hW : Differentiable ℂ D.W1Hat := RowAnalyticContinuation.W1Hat_differentiable D
  have hMopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hM : DifferentiableAt ℂ D.M z :=
    D.M_differentiableOn.differentiableAt (hMopen.mem_nhds (by show 0 < z.re; linarith))
  constructor
  · have hpow : DifferentiableAt ℂ (fun w' : ℂ => (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 +
        (Scales.smoothingExponent : ℂ) * z + (Scales.yExponent : ℂ) * (w' - 1))) w :=
      DifferentiableAt.const_cpow (by fun_prop) (Or.inl hZc)
    unfold PoissonKernel.K PoissonKernel.kernelWith
    exact ((((hpow.mul (differentiableAt_const _)).mul (differentiableAt_const _)).mul
      (hW w)).mul (differentiableAt_const _)).mul hRFw
  · have hpow : DifferentiableAt ℂ (fun z' : ℂ => (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 +
        (Scales.smoothingExponent : ℂ) * z' + (Scales.yExponent : ℂ) * (w - 1))) z :=
      DifferentiableAt.const_cpow (by fun_prop) (Or.inl hZc)
    have hexp : DifferentiableAt ℂ (fun z' : ℂ => Complex.exp ((ξ + z' - 1) ^ 2)) z :=
      DifferentiableAt.cexp (by fun_prop)
    have hqp : DifferentiableAt ℂ (fun z' : ℂ => (D.q u : ℂ) ^ (-z')) z :=
      DifferentiableAt.const_cpow (by fun_prop) (Or.inl hqc)
    unfold PoissonKernel.K PoissonKernel.kernelWith
    exact ((((hpow.mul hexp).mul hM).mul (differentiableAt_const _)).mul hqp).mul hRFz

theorem Iz_w_holo (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) (ξ : ℂ) (hξ : ξ.re = 4) :
    DifferentiableOn ℂ (fun w => Iz D u ξ w Scales.zLine Z)
      (comparisonClosedStrip Scales.wLine 4) := by
  have hp : (0 : ℝ) < EulerDomain.pad := by unfold EulerDomain.pad; norm_num
  set lo : ℝ := Scales.wLine - EulerDomain.pad / 2 with hlo
  set hi : ℝ := 4 + EulerDomain.pad / 2 with hhi
  set U : Set ℂ := {w : ℂ | lo < w.re} ∩ {w : ℂ | w.re < hi} with hUdef
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hwU : ∀ w ∈ U, lo < w.re ∧ w.re < hi := fun w hw => hw
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℝ → ℂ, ∀ w s, G w s = (2 * (Real.pi : ℂ))⁻¹ *
      PoissonKernel.K D u ξ w ((Scales.zLine : ℂ) + (s : ℂ) * I) Z := ⟨_, fun _ _ => rfl⟩
  have hcont : ∀ w ∈ U, Continuous (G w) := by
    intro w hw
    have hfun : G w = fun s : ℝ => (2 * (Real.pi : ℂ))⁻¹ *
        PoissonKernel.K D u ξ w ((Scales.zLine : ℂ) + (s : ℂ) * I) Z := funext (hG w)
    rw [hfun]
    refine continuous_const.mul ?_
    refine continuous_iff_continuousAt.mpr (fun s => ?_)
    have hd := (K_diffAt D u hu Z hZ ξ hξ w ((Scales.zLine : ℂ) + (s : ℂ) * I)
      (hwU w hw).1.le (by simp)).2
    have hc : ContinuousAt (fun s : ℝ => ((Scales.zLine : ℂ) + (s : ℂ) * I)) s :=
      Continuous.continuousAt (by fun_prop)
    exact ContinuousAt.comp (g := fun z : ℂ => PoissonKernel.K D u ξ w z Z)
      (f := fun s : ℝ => ((Scales.zLine : ℂ) + (s : ℂ) * I)) hd.continuousAt hc
  have hmeas : ∀ w ∈ U, AEStronglyMeasurable (G w) volume :=
    fun w hw => (hcont w hw).aestronglyMeasurable
  have hdiff : ∀ s : ℝ, DifferentiableOn ℂ (fun w => G w s) U := by
    intro s w hw
    have hfun : (fun w => G w s) = fun w : ℂ => (2 * (Real.pi : ℂ))⁻¹ *
        PoissonKernel.K D u ξ w ((Scales.zLine : ℂ) + (s : ℂ) * I) Z := funext fun w => hG w s
    rw [hfun]
    exact (((K_diffAt D u hu Z hZ ξ hξ w ((Scales.zLine : ℂ) + (s : ℂ) * I)
      (hwU w hw).1.le (by simp)).1).const_mul _).differentiableWithinAt
  obtain ⟨C, hC0, hCb⟩ := K_bound D u hu Z hZ ξ hξ 0
  have hdom : ∀ w0 ∈ U, ∃ r > (0 : ℝ), Metric.ball w0 r ⊆ U ∧
      ∃ g : ℝ → ℝ, Integrable g volume ∧ ∀ w ∈ Metric.ball w0 r, ∀ s, ‖G w s‖ ≤ g s := by
    intro w0 hw0
    obtain ⟨h1, h2⟩ := hwU w0 hw0
    obtain ⟨r, hr, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ w0.re - lo ∧ r ≤ hi - w0.re :=
      ⟨min (w0.re - lo) (hi - w0.re), lt_min (by linarith) (by linarith), min_le_left _ _,
        min_le_right _ _⟩
    have hball : ∀ w ∈ Metric.ball w0 r, lo < w.re ∧ w.re < hi := by
      intro w hw
      have hd : |w.re - w0.re| < r := by
        have := Complex.abs_re_le_norm (w - w0)
        rw [Complex.sub_re] at this
        exact this.trans_lt (by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hw)
      have := abs_lt.mp hd
      constructor <;> linarith [this.1, this.2]
    refine ⟨r, hr, fun w hw => hball w hw, fun s => ‖(2 * (Real.pi : ℂ))⁻¹‖ * C *
      (1 + |s|) ^ (-(2 : ℝ)), ?_, ?_⟩
    · exact (KernelWeightIntegration.one_add_abs_rpow_integrable 2 (by norm_num)).const_mul _
    · intro w hw s
      obtain ⟨hw1, hw2⟩ := hball w hw
      have h := hCb w.re s w.im hw1.le hw2.le
      rw [Complex.re_add_im] at h
      simp only [neg_zero, Real.rpow_zero, mul_one] at h
      rw [hG, norm_mul]
      calc ‖(2 * (Real.pi : ℂ))⁻¹‖ *
            ‖PoissonKernel.K D u ξ w ((Scales.zLine : ℂ) + (s : ℂ) * I) Z‖
          ≤ ‖(2 * (Real.pi : ℂ))⁻¹‖ * (C * (1 + |s|) ^ (-(2 : ℝ))) :=
            mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ = ‖(2 * (Real.pi : ℂ))⁻¹‖ * C * (1 + |s|) ^ (-(2 : ℝ)) := by ring
  have key := HolomorphicDominatedIntegral.differentiableOn_integral_of_locally_dominated
    (μ := volume) hU hmeas hdiff hdom
  have hEq : (fun w => Iz D u ξ w Scales.zLine Z) = fun w => ∫ s : ℝ, G w s := by
    funext w
    have : Iz D u ξ w Scales.zLine Z = (2 * (Real.pi : ℂ))⁻¹ *
        ∫ s : ℝ, PoissonKernel.K D u ξ w ((Scales.zLine : ℂ) + (s : ℂ) * I) Z := rfl
    rw [this]
    simp only [hG]
    rw [integral_const_mul]
  rw [hEq]
  refine key.mono ?_
  intro w hw
  obtain ⟨hw1, hw2⟩ := hw
  show lo < w.re ∧ w.re < hi
  constructor
  · rw [hlo]; linarith
  · rw [hhi]; linarith

theorem Iz_w_decay (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) (ξ : ℂ) (hξ : ξ.re = 4) :
    DecayOn (fun w => Iz D u ξ w Scales.zLine Z) Scales.wLine 4 := by
  intro B hB
  have hp : (0 : ℝ) < EulerDomain.pad := by unfold EulerDomain.pad; norm_num
  obtain ⟨C, hC0, hCb⟩ := K_bound D u hu Z hZ ξ hξ B
  refine ⟨‖(2 * (Real.pi : ℂ))⁻¹‖ * (C * ∫ s : ℝ, (1 + |s|) ^ (-(2 : ℝ))), 0, ?_⟩
  intro x hx y _
  obtain ⟨hx1, hx2⟩ := hx
  have hx1' : Scales.wLine - EulerDomain.pad / 2 ≤ x := by linarith
  have hx2' : x ≤ 4 + EulerDomain.pad / 2 := by linarith
  have hint : Integrable (fun s : ℝ => C * (1 + |s|) ^ (-(2 : ℝ)) * (1 + |y|) ^ (-B)) volume :=
    ((KernelWeightIntegration.one_add_abs_rpow_integrable 2 (by norm_num)).const_mul C).mul_const _
  have hI : Iz D u ξ ((x : ℂ) + (y : ℂ) * I) Scales.zLine Z = (2 * (Real.pi : ℂ))⁻¹ *
        ∫ s : ℝ, PoissonKernel.K D u ξ ((x : ℂ) + (y : ℂ) * I)
          ((Scales.zLine : ℂ) + (s : ℂ) * I) Z := rfl
  have hle : ‖∫ s : ℝ, PoissonKernel.K D u ξ ((x : ℂ) + (y : ℂ) * I)
          ((Scales.zLine : ℂ) + (s : ℂ) * I) Z‖ ≤
      ∫ s : ℝ, C * (1 + |s|) ^ (-(2 : ℝ)) * (1 + |y|) ^ (-B) :=
    norm_integral_le_of_norm_le hint
      (Filter.Eventually.of_forall fun s => hCb x s y hx1' hx2')
  rw [integral_mul_const, integral_const_mul] at hle
  show ‖Iz D u ξ ((x : ℂ) + (y : ℂ) * I) Scales.zLine Z‖ ≤ _
  rw [hI, norm_mul]
  calc ‖(2 * (Real.pi : ℂ))⁻¹‖ * ‖∫ s : ℝ, PoissonKernel.K D u ξ ((x : ℂ) + (y : ℂ) * I)
          ((Scales.zLine : ℂ) + (s : ℂ) * I) Z‖
      ≤ ‖(2 * (Real.pi : ℂ))⁻¹‖ * ((C * ∫ s : ℝ, (1 + |s|) ^ (-(2 : ℝ))) * (1 + |y|) ^ (-B)) :=
        mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = ‖(2 * (Real.pi : ℂ))⁻¹‖ * (C * ∫ s : ℝ, (1 + |s|) ^ (-(2 : ℝ))) * (1 + |y|) ^ (-B) := by
        ring

theorem Iwz_shift (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) (ξ : ℂ) (hξ : ξ.re = 4) :
    Iwz D u ξ 4 Scales.zLine Z = Iwz D u ξ Scales.wLine Scales.zLine Z := by
  unfold Iwz
  exact verticalIntegral_eq_of_decayOn (by norm_num [Scales.wLine])
    (Iz_w_holo D u hu Z hZ ξ hξ) (Iz_w_decay D u hu Z hZ ξ hξ)

end

end DedekindZetaZeroFree.Quantitative.LowRowWControls

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.XiControls
section










namespace DedekindZetaZeroFree.Quantitative.LowRowXiControls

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

private theorem z₀_pos' : 0 < Scales.zLine := by unfold Scales.zLine; norm_num

private theorem xg_pad_lt_x1 : Scales.goodLine - EulerDomain.pad < Scales.rightLine := by
  rw [Scales.rightLine_eq]; unfold Scales.goodLine EulerDomain.pad; norm_num

private theorem Llam_ne_of_x1 (u : D.Row) (ξ : ℂ) (h : Scales.rightLine ≤ ξ.re) : D.Llam u ξ ≠ 0 :=
  RightHeckeBounds.Llam_ne_zero_of_one_lt D u ξ (by
    have : (1 : ℝ) < Scales.rightLine := by rw [Scales.rightLine_eq]; norm_num
    linarith)

private theorem K_strip_bound (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) :
    ∃ Cc k : ℝ, 0 ≤ Cc ∧ 0 ≤ k ∧ ∀ ξ : ℂ, 1 + 1 / 20000000 ≤ ξ.re → ξ.re ≤ 5 →
      ∀ p : ℝ × ℝ,
      ‖PoissonKernel.K D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
        ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
      Cc * WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
        (2 + |p.1| + |p.2| + |ξ.im|) ^ k := by
  have hq0 : 0 < D.q u := PoissonInitialBridge.q_pos D u
  have hpad0 : EulerDomain.pad = 1 / 1000000 := rfl
  have hy0 : Scales.wLine = 3 / 25 := rfl
  obtain ⟨A, C2, hA, hC2, h2⟩ := FixedRowStripBound.Lpsi_strip_bound D u hu
  obtain ⟨C1, hC1, h1⟩ := RowKernelGrowth.zetaSCont_line_bound D
  obtain ⟨C3, hC3, h3⟩ := RowKernelGrowth.Hu_box_bound D 1 one_pos
  have hσ : (1 : ℝ) < 1 + 1 / 20000000 := by norm_num
  obtain ⟨C4, hC4, h4⟩ := RightHeckeBounds.Llam_inv_norm_le_right D (1 + 1 / 20000000) hσ
  set R : ℝ := C1 * C2 * C4 * (C3 * D.q u ^ (1 : ℝ)) with hR
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  set M : ℝ := |Scales.xExponent / 2| + 5 + |Scales.smoothingExponent * Scales.zLine| + |Scales.yExponent * (Scales.wLine - 1)| + 1
    with hM
  set Zm : ℝ := Real.exp (|Real.log Z| * M) with hZm
  set Cc : ℝ := Zm * D.q u ^ (-Scales.zLine) * R with hCc
  have hCc0 : 0 ≤ Cc := mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hq0.le _)) hR0
  refine ⟨Cc, max A 0, hCc0, le_max_right _ _, ?_⟩
  intro ξ hx1' hx4 p
  rw [RowKernelGrowth.K_norm_eq D u hq0 ξ Scales.zLine Scales.wLine p Z hZ]
  set w : ℂ := (Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I with hw
  set z : ℂ := (Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I with hz
  have hwre : w.re = Scales.wLine := by simp [hw]
  have hzre : z.re = Scales.zLine := by simp [hz]
  have hwim : w.im = p.2 := by simp [hw]
  have hnw : 0 ≤ WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p := norm_nonneg _
  have hrow : ‖PoissonKernel.rowFactor D u ξ w z‖ ≤ R * (2 + |p.2|) ^ A := by
    have e : ‖PoissonKernel.rowFactor D u ξ w z‖ =
        ‖D.zetaSCont (6 * z)‖ * ‖D.Lpsi u w‖ * ‖(D.Llam u ξ)⁻¹‖ * ‖EulerDomain.Hu D u ξ w z‖ := by
      unfold PoissonKernel.rowFactor
      simp only [div_eq_mul_inv, norm_mul]
    have a1 := h1 z hzre
    have a2 := h2 w (by rw [hwre, hy0, hpad0]; norm_num) (by rw [hwre, hy0, hpad0]; norm_num)
    rw [hwim] at a2
    have a3 := h3 u ξ w z (by
      unfold Scales.goodLine; linarith) hwre.ge hzre.ge
    have a4 := h4 u ξ hx1'
    rw [Real.rpow_one] at a3
    rw [e]
    have hp : 0 ≤ (2 + |p.2|) ^ A := by positivity
    calc _ ≤ C1 * (C2 * (2 + |p.2|) ^ A) * C4 * (C3 * D.q u) := by
          gcongr
      _ = _ := by rw [hR, Real.rpow_one]; ring
  have hZe : Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1))
      ≤ Zm := by
    rw [Real.rpow_def_of_pos hZ, hZm]
    apply Real.exp_le_exp.mpr
    have habs := le_abs_self (Real.log Z)
    have hnn := abs_nonneg (Real.log Z)
    have b1 := le_abs_self (Scales.xExponent / 2)
    have b2 := neg_abs_le (Scales.xExponent / 2)
    have b3 := le_abs_self (Scales.smoothingExponent * Scales.zLine)
    have b4 := neg_abs_le (Scales.smoothingExponent * Scales.zLine)
    have b5 := le_abs_self (Scales.yExponent * (Scales.wLine - 1))
    have b6 := neg_abs_le (Scales.yExponent * (Scales.wLine - 1))
    have hx0 : 0 ≤ ξ.re := by linarith
    have hxm : -1 ≤ ξ.re - 1 := by linarith
    have hE : |Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1)| ≤ M := by
      rw [abs_le]; constructor <;> (rw [hM]; linarith)
    calc Real.log Z * _ ≤ |Real.log Z * (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine +
            Scales.yExponent * (Scales.wLine - 1))| := le_abs_self _
      _ = |Real.log Z| * |_| := abs_mul _ _
      _ ≤ |Real.log Z| * M := mul_le_mul_of_nonneg_left hE hnn
  have hqz : 0 ≤ D.q u ^ (-Scales.zLine) := by positivity
  have hpow1 : (2 + |p.2|) ^ A ≤ (2 + |p.1| + |p.2| + |ξ.im|) ^ (max A 0) := by
    calc (2 + |p.2|) ^ A ≤ (2 + |p.2|) ^ (max A 0) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p.2]) (le_max_left _ _)
      _ ≤ _ := Real.rpow_le_rpow (by linarith [abs_nonneg p.2]) (by
            linarith [abs_nonneg p.1, abs_nonneg ξ.im]) (le_max_right _ _)
  have hpos : 0 ≤ (2 + |p.2|) ^ A := by positivity
  calc _ ≤ Zm * D.q u ^ (-Scales.zLine) *
        WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p * (R * (2 + |p.2|) ^ A) := by
        gcongr
    _ ≤ Zm * D.q u ^ (-Scales.zLine) *
        WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
          (R * (2 + |p.1| + |p.2| + |ξ.im|) ^ (max A 0)) := by
        gcongr
    _ = _ := by rw [hCc]; ring

private def stripV : Set ℂ := {ξ : ℂ | 1 + 1 / 20000000 < ξ.re ∧ ξ.re < 5}

private theorem mem_stripV {ξ : ℂ} : ξ ∈ stripV ↔ 1 + 1 / 20000000 < ξ.re ∧ ξ.re < 5 := Iff.rfl

private theorem stripV_open : IsOpen stripV := by
  unfold stripV
  exact IsOpen.and (isOpen_lt continuous_const Complex.continuous_re)
    (isOpen_lt Complex.continuous_re continuous_const)

private theorem stripV_ne (u : D.Row) (ξ : ℂ) (hξ : ξ ∈ stripV) : D.Llam u ξ ≠ 0 := by
  have := (mem_stripV.1 hξ).1
  exact RightHeckeBounds.Llam_ne_zero_of_one_lt D u ξ (by linarith)

private theorem stripV_g (ξ : ℂ) (hξ : ξ ∈ stripV) : Scales.goodLine - EulerDomain.pad ≤ ξ.re := by
  have := (mem_stripV.1 hξ).1
  unfold Scales.goodLine EulerDomain.pad; linarith

private theorem K_strip_diff (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) :
    ∀ ξ ∈ stripV, ∀ s t : ℝ, DifferentiableAt ℂ
      (fun x : ℂ => PoissonKernel.K D u x ((Scales.wLine : ℂ) + (s : ℂ) * Complex.I)
        ((Scales.zLine : ℂ) + (t : ℂ) * Complex.I) Z) ξ := by
  have hq0 : 0 < D.q u := PoissonInitialBridge.q_pos D u
  intro ξ hξ s t
  have hw : ((Scales.wLine : ℂ) + (s : ℂ) * Complex.I).re = Scales.wLine := by simp
  have hz : ((Scales.zLine : ℂ) + (t : ℂ) * Complex.I).re = Scales.zLine := by simp
  refine RowAnalyticContinuation.K_differentiableAt_xi D u hu hq0 Z hZ ξ _ _
    (RowAnalyticContinuation.mem_OmegaStar_of_re ξ _ _ (stripV_g ξ hξ) hw hz) ?_
    (stripV_ne D u ξ hξ)
  intro h
  have := congrArg Complex.re h
  have h6 : (6 * ((Scales.zLine : ℂ) + (t : ℂ) * Complex.I)).re = 6 * Scales.zLine := by simp
  rw [h6] at this
  unfold Scales.zLine at this
  norm_num at this

private theorem K_strip_cont (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) :
    ∀ ξ ∈ stripV, Continuous (fun p : ℝ × ℝ => PoissonKernel.K D u ξ
      ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I) ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z) :=
  by
  intro ξ hξ
  have h := RowAnalyticContinuation.K_continuous_heights D u hu
    (PoissonInitialBridge.q_pos D u) Z hZ ξ (stripV_g ξ hξ) (stripV_ne D u ξ hξ)
  have h2 := h.comp (continuous_swap (X := ℝ) (Y := ℝ))
  exact h2

private theorem K_strip_maj (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) :
    ∀ ξ₀ ∈ stripV, ∃ r : ℝ, 0 < r ∧ Metric.ball ξ₀ r ⊆ stripV ∧ ∃ C k : ℝ,
      0 ≤ C ∧ 0 ≤ k ∧ ∀ ξ ∈ Metric.ball ξ₀ r, ∀ p : ℝ × ℝ,
        ‖PoissonKernel.K D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
            ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
          C * WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
            (2 + |p.1| + |p.2| + |ξ.im|) ^ k := by
  obtain ⟨Cc, k, hCc, hk, hbd⟩ := K_strip_bound D u hu Z hZ
  intro ξ₀ hξ₀
  have hξ₀' := mem_stripV.1 hξ₀
  have hr : 0 < min (ξ₀.re - (1 + 1 / 20000000)) (5 - ξ₀.re) :=
    lt_min (by linarith [hξ₀'.1]) (by linarith [hξ₀'.2])
  have hball : Metric.ball ξ₀ (min (ξ₀.re - (1 + 1 / 20000000)) (5 - ξ₀.re)) ⊆ stripV := by
    intro ξ hξ
    have hd : dist ξ ξ₀ < min (ξ₀.re - (1 + 1 / 20000000)) (5 - ξ₀.re) := hξ
    have hre : |ξ.re - ξ₀.re| ≤ dist ξ ξ₀ := by
      rw [dist_eq_norm]
      have := Complex.abs_re_le_norm (ξ - ξ₀)
      rwa [Complex.sub_re] at this
    have h1 := (abs_le.1 hre)
    have h2 := min_le_left (ξ₀.re - (1 + 1 / 20000000)) (5 - ξ₀.re)
    have h3 := min_le_right (ξ₀.re - (1 + 1 / 20000000)) (5 - ξ₀.re)
    exact mem_stripV.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  refine ⟨min (ξ₀.re - (1 + 1 / 20000000)) (5 - ξ₀.re), hr, hball, Cc, k, hCc, hk,
    fun ξ hξ p => ?_⟩
  have := mem_stripV.1 (hball hξ)
  exact hbd ξ this.1.le this.2.le p

private theorem Iwz_xi_holo_gen (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) :
    DifferentiableOn ℂ (fun ξ => Iwz D u ξ Scales.wLine Scales.zLine Z)
      (comparisonClosedStrip Scales.rightLine 4) := by
  have hI : DifferentiableOn ℂ (fun ξ => comparisonVerticalIntegral Scales.wLine (fun w =>
      comparisonVerticalIntegral Scales.zLine (fun z => PoissonKernel.K D u ξ w z Z))) stripV :=
    RowKernelHolomorphy.differentiableOn_nested_integral D stripV stripV_open
      (fun ξ w z => PoissonKernel.K D u ξ w z Z) Scales.wLine Scales.zLine z₀_pos'
      (K_strip_diff D u hu Z hZ) (K_strip_cont D u hu Z hZ) (K_strip_maj D u hu Z hZ)
  have hsub : comparisonClosedStrip Scales.rightLine 4 ⊆ stripV := by
    intro ξ hξ
    have h1 : Scales.rightLine ≤ ξ.re := hξ.1
    have h2 : ξ.re ≤ 4 := hξ.2
    rw [Scales.rightLine_eq] at h1
    exact mem_stripV.2 ⟨by linarith, by linarith⟩
  exact hI.mono hsub

theorem Iwz_xi_holo_small (u : D.Row) (hu : u.u ≠ 1) (hq : D.q u < 2) (Z : ℝ) (hZ : 0 < Z) :
    DifferentiableOn ℂ (fun ξ => Iwz D u ξ Scales.wLine Scales.zLine Z)
      (comparisonClosedStrip Scales.rightLine 4) := Iwz_xi_holo_gen D u hu Z hZ

private theorem Iwz_xi_decay_gen (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) :
    DecayOn (fun ξ => Iwz D u ξ Scales.wLine Scales.zLine Z) Scales.rightLine 4 := by
  have hq0 : 0 < D.q u := PoissonInitialBridge.q_pos D u
  have hpad0 : EulerDomain.pad = 1 / 1000000 := rfl
  have hy0 : Scales.wLine = 3 / 25 := rfl
  obtain ⟨A, C2, hA, hC2, h2⟩ := FixedRowStripBound.Lpsi_strip_bound D u hu
  intro B hB
  obtain ⟨C1, hC1, h1⟩ := RowKernelGrowth.zetaSCont_line_bound D
  obtain ⟨C3, hC3, h3⟩ := RowKernelGrowth.Hu_box_bound D 1 one_pos
  have hx1 : (1 : ℝ) < Scales.rightLine := by rw [Scales.rightLine_eq]; norm_num
  obtain ⟨C4, hC4, h4⟩ := RightHeckeBounds.Llam_inv_norm_le_right D Scales.rightLine hx1
  obtain ⟨Cw, hCw0, hCw⟩ := KernelWeightIntegration.nested_integral_bound D Scales.zLine Scales.zLine
    Scales.wLine Scales.wLine Scales.rightLine 4 z₀_pos' le_rfl le_rfl
    (by rw [Scales.rightLine_eq]; norm_num) B (max A 0) hB (le_max_right _ _)
  set R : ℝ := C1 * C2 * C4 * (C3 * D.q u ^ (1 : ℝ)) with hR
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  set M : ℝ := |Scales.xExponent / 2| + 4 + |Scales.smoothingExponent * Scales.zLine| + |Scales.yExponent * (Scales.wLine - 1)| + 1
    with hM
  set Zm : ℝ := Real.exp (|Real.log Z| * M) with hZm
  set Cc : ℝ := Zm * D.q u ^ (-Scales.zLine) * R with hCc
  have hCc0 : 0 ≤ Cc := mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hq0.le _)) hR0
  refine ⟨((2 * Real.pi)⁻¹) ^ 2 * (Cc * Cw), 0, ?_⟩
  intro x hx y _
  set ξ : ℂ := (x : ℂ) + (y : ℂ) * Complex.I with hξ
  have hre : ξ.re = x := by simp [hξ]
  have him : ξ.im = y := by simp [hξ]
  have hx1' : Scales.rightLine ≤ ξ.re := by rw [hre]; exact hx.1
  have hx4 : ξ.re ≤ 4 := by rw [hre]; exact hx.2
  have hne := Llam_ne_of_x1 D u ξ hx1'
  have hcont := RowAnalyticContinuation.K_continuous_heights D u hu hq0 Z hZ ξ
    (by have := xg_pad_lt_x1; linarith) hne
  have hcont' := hcont.comp (continuous_swap (X := ℝ) (Y := ℝ))
  have hbd : ∀ p : ℝ × ℝ,
      ‖PoissonKernel.K D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
        ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
      Cc * WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
        (2 + |p.1| + |p.2| + |ξ.im|) ^ (max A 0) := by
    intro p
    rw [RowKernelGrowth.K_norm_eq D u hq0 ξ Scales.zLine Scales.wLine p Z hZ]
    set w : ℂ := (Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I with hw
    set z : ℂ := (Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I with hz
    have hwre : w.re = Scales.wLine := by simp [hw]
    have hzre : z.re = Scales.zLine := by simp [hz]
    have hwim : w.im = p.2 := by simp [hw]
    have hnw : 0 ≤ WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p := norm_nonneg _

    have hrow : ‖PoissonKernel.rowFactor D u ξ w z‖ ≤ R * (2 + |p.2|) ^ A := by
      have e : ‖PoissonKernel.rowFactor D u ξ w z‖ =
          ‖D.zetaSCont (6 * z)‖ * ‖D.Lpsi u w‖ * ‖(D.Llam u ξ)⁻¹‖ * ‖EulerDomain.Hu D u ξ w z‖ := by
        unfold PoissonKernel.rowFactor
        simp only [div_eq_mul_inv, norm_mul]
      have a1 := h1 z hzre
      have a2 := h2 w (by rw [hwre, hy0, hpad0]; norm_num) (by rw [hwre, hy0, hpad0]; norm_num)
      rw [hwim] at a2
      have a3 := h3 u ξ w z (by
        unfold Scales.goodLine; have := hx1'; rw [Scales.rightLine_eq] at this; linarith)
        hwre.ge hzre.ge
      have a4 := h4 u ξ hx1'
      rw [Real.rpow_one] at a3
      rw [e]
      have hp : 0 ≤ (2 + |p.2|) ^ A := by positivity
      calc _ ≤ C1 * (C2 * (2 + |p.2|) ^ A) * C4 * (C3 * D.q u) := by
            gcongr
        _ = _ := by rw [hR, Real.rpow_one]; ring
    have hZe : Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1))
        ≤ Zm := by
      rw [Real.rpow_def_of_pos hZ, hZm]
      apply Real.exp_le_exp.mpr
      have habs := le_abs_self (Real.log Z)
      have hnn := abs_nonneg (Real.log Z)
      have b1 := le_abs_self (Scales.xExponent / 2)
      have b2 := neg_abs_le (Scales.xExponent / 2)
      have b3 := le_abs_self (Scales.smoothingExponent * Scales.zLine)
      have b4 := neg_abs_le (Scales.smoothingExponent * Scales.zLine)
      have b5 := le_abs_self (Scales.yExponent * (Scales.wLine - 1))
      have b6 := neg_abs_le (Scales.yExponent * (Scales.wLine - 1))
      have hx0 : 0 ≤ ξ.re := by
        have := hx1'; rw [Scales.rightLine_eq] at this; linarith
      have hxm : -1 ≤ ξ.re - 1 := by linarith
      have hE : |Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1)| ≤ M := by
        rw [abs_le]; constructor <;> (rw [hM]; linarith)
      calc Real.log Z * _ ≤ |Real.log Z * (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine +
              Scales.yExponent * (Scales.wLine - 1))| := le_abs_self _
        _ = |Real.log Z| * |_| := abs_mul _ _
        _ ≤ |Real.log Z| * M := mul_le_mul_of_nonneg_left hE hnn
    have hqz : 0 ≤ D.q u ^ (-Scales.zLine) := by positivity
    have hpow1 : (2 + |p.2|) ^ A ≤ (2 + |p.1| + |p.2| + |ξ.im|) ^ (max A 0) := by
      calc (2 + |p.2|) ^ A ≤ (2 + |p.2|) ^ (max A 0) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p.2]) (le_max_left _ _)
        _ ≤ _ := Real.rpow_le_rpow (by linarith [abs_nonneg p.2]) (by
              linarith [abs_nonneg p.1, abs_nonneg ξ.im]) (le_max_right _ _)
    have hpos : 0 ≤ (2 + |p.2|) ^ A := by positivity
    calc _ ≤ Zm * D.q u ^ (-Scales.zLine) *
          WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p * (R * (2 + |p.2|) ^ A) := by
          gcongr
      _ ≤ Zm * D.q u ^ (-Scales.zLine) *
          WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
            (R * (2 + |p.1| + |p.2| + |ξ.im|) ^ (max A 0)) := by
          gcongr
      _ = _ := by rw [hCc]; ring
  have hle := (hCw ξ hx1' hx4 Scales.zLine Scales.wLine le_rfl le_rfl le_rfl le_rfl Cc hCc0
    (fun w z => PoissonKernel.K D u ξ w z Z) hcont'.aestronglyMeasurable hbd).2.2.2
  have hI : Iwz D u ξ Scales.wLine Scales.zLine Z =
      comparisonVerticalIntegral Scales.wLine (fun w =>
        comparisonVerticalIntegral Scales.zLine (fun z => PoissonKernel.K D u ξ w z Z)) := rfl
  show ‖Iwz D u ξ Scales.wLine Scales.zLine Z‖ ≤ _
  rw [hI]
  rw [him] at hle
  calc _ ≤ _ := hle
    _ = _ := by ring

theorem Iwz_xi_decay_small (u : D.Row) (hu : u.u ≠ 1) (hq : D.q u < 2) (Z : ℝ) (hZ : 0 < Z) :
    DecayOn (fun ξ => Iwz D u ξ Scales.wLine Scales.zLine Z) Scales.rightLine 4 :=
  Iwz_xi_decay_gen D u hu Z hZ

theorem Iwz_xi_holo (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) :
    DifferentiableOn ℂ (fun ξ => Iwz D u ξ Scales.wLine Scales.zLine Z)
      (comparisonClosedStrip Scales.rightLine 4) :=
  Iwz_xi_holo_gen D u hu Z hZ

theorem Iwz_xi_decay (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) :
    DecayOn (fun ξ => Iwz D u ξ Scales.wLine Scales.zLine Z) Scales.rightLine 4 :=
  Iwz_xi_decay_gen D u hu Z hZ

theorem triple_xi_shift (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) :
    triple D u 4 Scales.wLine Scales.zLine Z = triple D u Scales.rightLine Scales.wLine Scales.zLine Z := by
  unfold triple
  exact verticalIntegral_eq_of_decayOn (by norm_num [Scales.rightLine, Scales.contourOffset])
    (Iwz_xi_holo D u hu Z hZ) (Iwz_xi_decay D u hu Z hZ)

end

end DedekindZetaZeroFree.Quantitative.LowRowXiControls

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.LowContourShifts
section








namespace DedekindZetaZeroFree.Quantitative.LowRowContourShifts

noncomputable section

open DedekindZetaZeroFree DedekindZetaZeroFree.Quantitative.LowRowKernelDefinitions

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem Iwz_z_shift (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) (ξ : ℂ) (hξ : ξ.re = 4) :
    Iwz D u ξ 4 2 Z = Iwz D u ξ 4 Scales.zLine Z := by
  unfold Iwz comparisonVerticalIntegral
  congr 2
  funext t
  exact LowRowZControls.Iz_shift D u hu Z hZ ξ _ hξ (by simp)

theorem Iwz_zw_shift (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) (ξ : ℂ) (hξ : ξ.re = 4) :
    Iwz D u ξ 4 2 Z = Iwz D u ξ Scales.wLine Scales.zLine Z :=
  (Iwz_z_shift D u hu Z hZ ξ hξ).trans (LowRowWControls.Iwz_shift D u hu Z hZ ξ hξ)

theorem triple_shift (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) :
    triple D u 4 4 2 Z = triple D u Scales.rightLine Scales.wLine Scales.zLine Z := by
  have h1 : triple D u 4 4 2 Z = triple D u 4 Scales.wLine Scales.zLine Z := by
    unfold triple comparisonVerticalIntegral
    congr 2
    funext t
    exact Iwz_zw_shift D u hu Z hZ _ (by simp)
  exact h1.trans (LowRowXiControls.triple_xi_shift D u hu Z hZ)

theorem triple_shift_K (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 0 < Z) :
    comparisonVerticalIntegral 4 (fun ξ => comparisonVerticalIntegral 4
        (fun w => comparisonVerticalIntegral 2 (fun z => PoissonKernel.K D u ξ w z Z))) =
      comparisonVerticalIntegral Scales.rightLine (fun ξ => comparisonVerticalIntegral Scales.wLine
        (fun w => comparisonVerticalIntegral Scales.zLine (fun z => PoissonKernel.K D u ξ w z Z))) :=
  triple_shift D u hu Z hZ

end

end DedekindZetaZeroFree.Quantitative.LowRowContourShifts

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.LowContourRow
section






namespace DedekindZetaZeroFree.Quantitative.RowLowContourRow

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def rowTriple (Fu : D.Row → ℂ → ℂ → ℂ → ℂ) (u : D.Row) (x y v Z : ℝ) : ℂ :=
  comparisonVerticalIntegral x (fun ξ =>
    comparisonVerticalIntegral y (fun w =>
      comparisonVerticalIntegral v (fun z => kernelWith D Fu u ξ w z Z)))

theorem row_initial_eq (u : D.Row) (hu : u.u ≠ 1) (U Z : ℝ) (hU : 2 ≤ U) (hZ : 2 ≤ Z)
    (hq : U ≤ D.q u ∧ D.q u < 2 * U) :
    rowTriple D (rowFactor D) u 4 4 2 Z =
      rowTriple D (fun u ξ w z =>
        D.zetaSCont (6 * z) * D.Lpsi u w * EulerDomain.Hu D u ξ w z / D.Llam u ξ) u
        Scales.rightLine Scales.wLine Scales.zLine Z := by
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hf : (fun (u : D.Row) (ξ w z : ℂ) =>
      D.zetaSCont (6 * z) * D.Lpsi u w * EulerDomain.Hu D u ξ w z / D.Llam u ξ) =
      PoissonKernel.rowFactor D := by
    funext u ξ w z
    unfold PoissonKernel.rowFactor
    ring
  rw [hf]
  unfold rowTriple
  exact LowRowContourShifts.triple_shift_K D u hu Z hZ0

theorem row_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : D.Row), u.u ≠ 1 → ∀ (U Z : ℝ), 2 ≤ U → 2 ≤ Z →
      U ≤ D.q u → D.q u < 2 * U →
      ‖rowTriple D (fun u ξ w z =>
        D.zetaSCont (6 * z) * D.Lpsi u w * EulerDomain.Hu D u ξ w z / D.Llam u ξ) u
        Scales.rightLine Scales.wLine Scales.zLine Z‖ ≤
        C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (1 / 25 + ε) := by
  obtain ⟨A_F, ρ, hA, hconv, -⟩ := DetectorHeight.detector_height_exists D
  obtain ⟨C, hC, hdec⟩ := RowKernelGrowth.wzIntegral_decay_right D A_F hconv ε hε 2 two_pos
  have hI : MeasureTheory.Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(2:ℝ))) :=
    integrable_one_add_norm (μ := MeasureTheory.volume) (by norm_num)
  have hI0 : 0 ≤ ∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ)) :=
    MeasureTheory.integral_nonneg (fun t => by positivity)
  refine ⟨(2 * Real.pi)⁻¹ * (∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ))) * C + 1, ?_, ?_⟩
  · have : 0 ≤ (2 * Real.pi)⁻¹ * (∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ))) * C := by
      apply mul_nonneg (mul_nonneg (by positivity) hI0) hC.le
    linarith
  · intro u hu U Z hU hZ hUq hUq2
    have hZ0 : (0 : ℝ) < Z := by linarith
    have hf : (fun (u : D.Row) (ξ w z : ℂ) =>
        D.zetaSCont (6 * z) * D.Lpsi u w * EulerDomain.Hu D u ξ w z / D.Llam u ξ) =
        PoissonKernel.rowFactor D := by
      funext u ξ w z
      unfold PoissonKernel.rowFactor
      ring
    rw [hf]
    have hent : RowKernelGrowth.EntireNumerator D u :=
      RowAnalyticContinuation.exists_entire_numerator D u hu
    have hdec' := hdec U hU u hu hent hUq hUq2
    have hE : (Scales.xExponent / 2 + Scales.rightLine - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1))
        = Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine := rfl
    have hUe : (11 / 25 : ℝ) + ε - Scales.zLine = 1 / 25 + ε := by unfold Scales.zLine; ring
    have key : ∀ t : ℝ, ‖PoissonKernel.wzIntegral D u ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I)
        Scales.wLine Scales.zLine Z‖ ≤
        (C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (1 / 25 + ε)) *
          (1 + ‖t‖) ^ (-(2:ℝ)) := by
      intro t
      have h := hdec' t Z hZ0
      rw [hE, hUe] at h
      rw [Real.norm_eq_abs]
      calc _ ≤ _ := h
        _ = _ := by ring
    have hJ := MeasureTheory.norm_integral_le_of_norm_le
      (hI.const_mul (C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (1 / 25 + ε)))
      (Filter.Eventually.of_forall key)
    rw [MeasureTheory.integral_const_mul] at hJ
    have hc : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
      simp [norm_inv, norm_mul, Real.pi_pos.le]
    have hP : 0 ≤ Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (1 / 25 + ε) := by
      positivity
    show ‖DedekindZetaZeroFree.comparisonVerticalIntegral Scales.rightLine (fun ξ =>
      PoissonKernel.wzIntegral D u ξ Scales.wLine Scales.zLine Z)‖ ≤ _
    unfold DedekindZetaZeroFree.comparisonVerticalIntegral
    rw [norm_mul, hc]
    have hJ' : ‖∫ t : ℝ, PoissonKernel.wzIntegral D u ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I)
        Scales.wLine Scales.zLine Z‖ ≤
        C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (1 / 25 + ε) *
          (∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ))) := hJ
    have h2 : (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, PoissonKernel.wzIntegral D u
        ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z‖ ≤
        (2 * Real.pi)⁻¹ * (C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (1 / 25 + ε) *
          (∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ)))) :=
      mul_le_mul_of_nonneg_left hJ' (by positivity)
    have hfin : (2 * Real.pi)⁻¹ * (C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) *
        U ^ (1 / 25 + ε) * (∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ)))) =
        ((2 * Real.pi)⁻¹ * (∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ))) * C) *
          (Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (1 / 25 + ε)) := by ring
    have hlast : ((2 * Real.pi)⁻¹ * (∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ))) * C) *
          (Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (1 / 25 + ε)) ≤
        ((2 * Real.pi)⁻¹ * (∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ))) * C + 1) *
          (Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (1 / 25 + ε)) := by
      apply mul_le_mul_of_nonneg_right (by linarith) hP
    exact le_trans h2 (le_trans (le_of_eq hfin) (le_trans hlast (le_of_eq (by ring))))

end

end DedekindZetaZeroFree.Quantitative.RowLowContourRow

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.LowContourBound
section






namespace DedekindZetaZeroFree.Quantitative.RowLowContour

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def rowCont (u : D.Row) (ξ w z : ℂ) : ℂ :=
  D.zetaSCont (6 * z) * D.Lpsi u w * EulerDomain.Hu D u ξ w z / D.Llam u ξ

def JCont (C : Set D.Row) (x y v Z : ℝ) : ℂ :=
  ∑ᶠ u ∈ C, comparisonVerticalIntegral x (fun ξ =>
    comparisonVerticalIntegral y (fun w =>
      comparisonVerticalIntegral v (fun z => kernelWith D (rowCont D) u ξ w z Z)))

theorem E_relative :
    Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine - Scales.mainExponent = -2552 / 10000 + Scales.contourOffset := by
  unfold Scales.kernelExponent Scales.rightLine Scales.contourOffset Scales.xExponent Scales.smoothingExponent Scales.yExponent Scales.mainExponent Scales.wLine Scales.zLine
  norm_num

theorem J_initial_eq (U Z : ℝ) (hU : 2 ≤ U) (hZ : 2 ≤ Z) (C : Set D.Row)
    (hC : C ⊆ {u : D.Row | u.u ≠ 1} ∩ dyadRows D U) (hfin : C.Finite) :
    J D C 4 4 2 Z = JCont D C Scales.rightLine Scales.wLine Scales.zLine Z := by
  unfold J JCont
  refine finsum_mem_congr rfl ?_
  intro u hu
  exact DedekindZetaZeroFree.Quantitative.RowLowContourRow.row_initial_eq D u (hC hu).1 U Z hU hZ (hC hu).2

theorem JCont_bound (Ccount β : ℝ) (hCcount : 0 < Ccount) (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 < Cε ∧ ∀ (U Z : ℝ), 2 ≤ U → 2 ≤ Z → ∀ C : Set D.Row,
      C ⊆ {u : D.Row | u.u ≠ 1} ∩ dyadRows D U → C.Finite →
      (C.ncard : ℝ) ≤ Ccount * U ^ β →
        ‖JCont D C Scales.rightLine Scales.wLine Scales.zLine Z‖ ≤
          Cε * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (β + 1 / 25 + ε) := by
  obtain ⟨C₀, hC₀, h⟩ := DedekindZetaZeroFree.Quantitative.RowLowContourRow.row_bound D ε hε
  refine ⟨Ccount * C₀, mul_pos hCcount hC₀, ?_⟩
  intro U Z hU hZ C hC hfin hcard
  have hU0 : 0 < U := by linarith
  have hZ0 : 0 < Z := by linarith
  have hB0 : 0 ≤ C₀ * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (1 / 25 + ε) := by
    positivity
  unfold JCont
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _
    (C₀ * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (1 / 25 + ε)) ?_) ?_
  · intro u hu
    have hu' : u ∈ C := hfin.mem_toFinset.mp hu
    obtain ⟨h1, h2⟩ : U ≤ D.q u ∧ D.q u < 2 * U := (hC hu').2
    exact h u (hC hu').1 U Z hU hZ h1 h2
  · rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card C hfin]
    calc (C.ncard : ℝ) * (C₀ * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (1 / 25 + ε))
        ≤ (Ccount * U ^ β) *
          (C₀ * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (1 / 25 + ε)) :=
          mul_le_mul_of_nonneg_right hcard hB0
      _ = Ccount * C₀ * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) *
          U ^ (β + 1 / 25 + ε) := by
          have e : U ^ (β + 1 / 25 + ε) = U ^ β * U ^ (1 / 25 + ε) := by
            rw [← Real.rpow_add hU0]; congr 1; ring
          rw [e]; ring

end

end DedekindZetaZeroFree.Quantitative.RowLowContour

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.ExceptionalSum
section






namespace DedekindZetaZeroFree.Quantitative.RowsExceptional

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel DedekindZetaZeroFree.Quantitative.DetectorDef
  DedekindZetaZeroFree.Quantitative.DetectorHeight

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def intermediateDyads (Z : ℝ) : Finset ℕ :=
  (Finset.range (⌊Real.logb 2 (Z ^ Scales.largeCutoffExponent)⌋₊ + 1)).filter
    (fun k => Z ^ Scales.smallCutoffExponent < (2 : ℝ) ^ k)

def exceptionalDyadSum (ρ Z : ℝ) : ℂ :=
  ∑ k ∈ intermediateDyads Z, J D (exceptionalSet D ρ ((2 : ℝ) ^ k)) 4 4 2 Z

theorem exceptionalSet_sub (ρ U : ℝ) :
    exceptionalSet D ρ U ⊆ {u : D.Row | u.u ≠ 1} ∩ dyadRows D U := by
  intro u hu
  exact ⟨hu.1, hu.2.1, hu.2.2.1⟩

theorem exceptional_row_contour (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) (U Z : ℝ) (hU : 2 ≤ U) (hZ : 2 ≤ Z) :
    (exceptionalSet D ρ U).Finite ∧
      J D (exceptionalSet D ρ U) 4 4 2 Z =
        RowLowContour.JCont D (exceptionalSet D ρ U) Scales.rightLine Scales.wLine Scales.zLine Z := by
  have hfin : (exceptionalSet D ρ U).Finite :=
    (ActualRowCount.dyadRows_finite D U).subset ((exceptionalSet_sub D ρ U).trans Set.inter_subset_right)
  exact ⟨hfin, RowLowContour.J_initial_eq D U Z hU hZ _ (exceptionalSet_sub D ρ U) hfin⟩

private lemma card_intermediateDyads_le (δ : ℝ) (hδ : 0 < δ) (Z : ℝ) (hZ : 2 ≤ Z) :
    ((intermediateDyads Z).card : ℝ) ≤ (1 / (δ * Real.log 2) + 1) * Z ^ δ := by
  have hZ0 : 0 < Z := by linarith
  have hκ : (0 : ℝ) ≤ Scales.largeCutoffExponent := by unfold Scales.largeCutoffExponent; norm_num
  have hκ1 : Scales.largeCutoffExponent ≤ 1 := by unfold Scales.largeCutoffExponent; norm_num
  have hZκ : (1 : ℝ) ≤ Z ^ Scales.largeCutoffExponent := Real.one_le_rpow (by linarith) hκ
  set L : ℝ := Real.logb 2 (Z ^ Scales.largeCutoffExponent) with hL
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) hZκ
  have hsub : intermediateDyads Z ⊆ Finset.range (⌊L⌋₊ + 1) := Finset.filter_subset _ _
  have hcard : ((intermediateDyads Z).card : ℝ) ≤ (⌊L⌋₊ + 1 : ℝ) := by
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hfl : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hL0
  have hlogL : L ≤ Real.log Z / Real.log 2 := by
    rw [hL, Real.logb, Real.log_rpow hZ0]
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    have : 0 ≤ Real.log Z := Real.log_nonneg (by linarith)
    nlinarith
  have hlogZ : Real.log Z ≤ Z ^ δ / δ := Real.log_le_rpow_div hZ0.le hδ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (1 : ℝ) ≤ Z ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have hfinal : (⌊L⌋₊ + 1 : ℝ) ≤ (1 / (δ * Real.log 2) + 1) * Z ^ δ := by
    have e1 : Real.log Z / Real.log 2 ≤ Z ^ δ / (δ * Real.log 2) := by
      rw [div_le_div_iff₀ hl2 (by positivity)]
      have := hlogZ
      rw [le_div_iff₀ hδ] at this
      nlinarith
    have e2 : Z ^ δ / (δ * Real.log 2) = (1 / (δ * Real.log 2)) * Z ^ δ := by ring
    have hpos : 0 ≤ 1 / (δ * Real.log 2) := by positivity
    nlinarith
  linarith

theorem rows_exceptional (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ Z : ℝ, Z₀ ≤ Z →
      ‖exceptionalDyadSum D ρ Z‖ ≤ C * Z ^ (Scales.mainExponent - 2617 / 80000 + ε) := by
  obtain ⟨Cc, hCc, U₀, hU₀, hcard⟩ := Detect.exceptionalSet_card D A_F ρ hA hconv hρ
  have hε4 : (0 : ℝ) < ε / 4 := by linarith
  have hJb := RowLowContour.JCont_bound D Cc (317 / 500) hCc (ε / 4) hε4
  obtain ⟨Cj, hCj, hJ⟩ := hJb
  have hδ : (0 : ℝ) < ε / 4 := by linarith
  have hE : Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine + Scales.largeCutoffExponent * (337 / 500) =
      Scales.mainExponent - 2617 / 80000 := by
    unfold Scales.kernelExponent Scales.rightLine Scales.contourOffset Scales.xExponent Scales.smoothingExponent Scales.yExponent Scales.mainExponent Scales.wLine
      Scales.zLine Scales.largeCutoffExponent
    norm_num
  set T : ℝ := Scales.mainExponent - 2617 / 80000 + ε / 4 with hT
  have hκs : Scales.smallCutoffExponent = 1 / 5 := by unfold Scales.smallCutoffExponent; norm_num
  have hκ1 : Scales.largeCutoffExponent ≤ 1 := by unfold Scales.largeCutoffExponent; norm_num
  have hκ0 : (0 : ℝ) ≤ Scales.largeCutoffExponent := by unfold Scales.largeCutoffExponent; norm_num
  refine ⟨(1 / (ε / 4 * Real.log 2) + 1) * Cj, by positivity, max 2 (U₀ ^ (5 : ℝ)),
    le_max_left _ _, ?_⟩
  intro Z hZ
  have hZ2 : 2 ≤ Z := le_trans (le_max_left _ _) hZ
  have hZpos : 0 < Z := by linarith
  have h5 : U₀ ^ (5 : ℝ) ≤ Z := le_trans (le_max_right _ _) hZ
  have hZκs : U₀ ≤ Z ^ Scales.smallCutoffExponent := by
    rw [hκs]
    calc U₀ = (U₀ ^ (5 : ℝ)) ^ (1 / 5 : ℝ) := by
          rw [← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ Z ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) h5 (by norm_num)
  have hterm : ∀ k ∈ intermediateDyads Z,
      ‖J D (exceptionalSet D ρ ((2 : ℝ) ^ k)) 4 4 2 Z‖ ≤ Cj * Z ^ T := by
    intro k hk
    unfold intermediateDyads at hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkL, hkZ⟩ := hk
    have hUU₀ : U₀ ≤ (2 : ℝ) ^ k := le_of_lt (lt_of_le_of_lt hZκs hkZ)
    have hU2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := le_trans hU₀ hUU₀
    have hUle : (2 : ℝ) ^ k ≤ Z ^ Scales.largeCutoffExponent := by
      have hk' : k ≤ ⌊Real.logb 2 (Z ^ Scales.largeCutoffExponent)⌋₊ := Nat.lt_succ_iff.mp hkL
      have hL0 : 0 ≤ Real.logb 2 (Z ^ Scales.largeCutoffExponent) :=
        Real.logb_nonneg (by norm_num) (Real.one_le_rpow (by linarith) hκ0)
      have hkR : (k : ℝ) ≤ Real.logb 2 (Z ^ Scales.largeCutoffExponent) :=
        le_trans (by exact_mod_cast hk') (Nat.floor_le hL0)
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hkR
      rw [Real.rpow_logb (by norm_num) (by norm_num) (Real.rpow_pos_of_pos hZpos _),
        Real.rpow_natCast] at this
      exact this
    obtain ⟨hfin, _⟩ := hcard _ hUU₀
    have hsub := exceptionalSet_sub D ρ ((2 : ℝ) ^ k)
    have hcardb : ((exceptionalSet D ρ ((2 : ℝ) ^ k)).ncard : ℝ) ≤ Cc * ((2 : ℝ) ^ k) ^ (317 / 500 : ℝ) :=
      (hcard _ hUU₀).2
    have hJc := hJ ((2 : ℝ) ^ k) Z hU2 hZ2 (exceptionalSet D ρ ((2 : ℝ) ^ k)) hsub hfin hcardb
    rw [(exceptional_row_contour D A_F ρ hA hconv hρ ((2 : ℝ) ^ k) Z hU2 hZ2).2]
    have hp : (0 : ℝ) ≤ 317 / 500 + 1 / 25 + ε / 4 := by linarith
    have hUp : ((2 : ℝ) ^ k) ^ (317 / 500 + 1 / 25 + ε / 4) ≤
        Z ^ (Scales.largeCutoffExponent * (317 / 500 + 1 / 25 + ε / 4)) := by
      calc ((2 : ℝ) ^ k) ^ (317 / 500 + 1 / 25 + ε / 4) ≤ (Z ^ Scales.largeCutoffExponent) ^ (317 / 500 + 1 / 25 + ε / 4) :=
            Real.rpow_le_rpow (by linarith) hUle hp
        _ = Z ^ (Scales.largeCutoffExponent * (317 / 500 + 1 / 25 + ε / 4)) := by
            rw [← Real.rpow_mul hZpos.le]
    have hexp : Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine + Scales.largeCutoffExponent * (317 / 500 + 1 / 25 + ε / 4)
        ≤ T := by
      have e : Scales.largeCutoffExponent * (317 / 500 + 1 / 25 + ε / 4) =
          Scales.largeCutoffExponent * (337 / 500) + Scales.largeCutoffExponent * (ε / 4) := by ring
      have h2 : Scales.largeCutoffExponent * (ε / 4) ≤ ε / 4 := mul_le_of_le_one_left (by linarith) hκ1
      rw [e, hT]
      linarith
    have hEpos : 0 ≤ Cj := hCj.le
    calc ‖RowLowContour.JCont D (exceptionalSet D ρ ((2 : ℝ) ^ k)) Scales.rightLine Scales.wLine Scales.zLine Z‖
        ≤ Cj * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * ((2 : ℝ) ^ k) ^ (317 / 500 + 1 / 25 + ε / 4) := hJc
      _ ≤ Cj * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) *
            Z ^ (Scales.largeCutoffExponent * (317 / 500 + 1 / 25 + ε / 4)) :=
          mul_le_mul_of_nonneg_left hUp (by positivity)
      _ = Cj * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine +
            Scales.largeCutoffExponent * (317 / 500 + 1 / 25 + ε / 4)) := by
          rw [Real.rpow_add hZpos]; ring
      _ ≤ Cj * Z ^ T := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp) hEpos
  have hsum_le : ‖exceptionalDyadSum D ρ Z‖ ≤
      ∑ k ∈ intermediateDyads Z, Cj * Z ^ T := by
    unfold exceptionalDyadSum
    exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hcnt := card_intermediateDyads_le (ε / 4) hδ Z hZ2
  have hTpos : 0 ≤ Cj * Z ^ T := by positivity
  have hfin2 : ((intermediateDyads Z).card : ℝ) * (Cj * Z ^ T) ≤
      ((1 / (ε / 4 * Real.log 2) + 1) * Z ^ (ε / 4)) * (Cj * Z ^ T) :=
    mul_le_mul_of_nonneg_right hcnt hTpos
  have hsum : Z ^ (ε / 4) * Z ^ T = Z ^ (Scales.mainExponent - 2617 / 80000 + ε / 2) := by
    rw [← Real.rpow_add hZpos, hT]; congr 1; ring
  have hfinal : Z ^ (Scales.mainExponent - 2617 / 80000 + ε / 2) ≤ Z ^ (Scales.mainExponent - 2617 / 80000 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc ‖exceptionalDyadSum D ρ Z‖ ≤ _ := hsum_le
    _ ≤ _ := hfin2
    _ = (1 / (ε / 4 * Real.log 2) + 1) * Cj * (Z ^ (ε / 4) * Z ^ T) := by ring
    _ = (1 / (ε / 4 * Real.log 2) + 1) * Cj * Z ^ (Scales.mainExponent - 2617 / 80000 + ε / 2) := by
        rw [hsum]
    _ ≤ (1 / (ε / 4 * Real.log 2) + 1) * Cj * Z ^ (Scales.mainExponent - 2617 / 80000 + ε) := by
        apply mul_le_mul_of_nonneg_left hfinal
        positivity

end

end DedekindZetaZeroFree.Quantitative.RowsExceptional

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.GoodCentralSum
section







namespace DedekindZetaZeroFree.Quantitative.RowsGoodCentral

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel DedekindZetaZeroFree.Quantitative.DetectorDef
  DedekindZetaZeroFree.Quantitative.DetectorHeight DedekindZetaZeroFree.Quantitative.RowsExceptional

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def goodRows (ρ U : ℝ) : Set D.Row :=
  {u | u ∈ dyadRows D U ∧ u ∉ principalRows D ∧ u ∉ exceptionalSet D ρ U}

theorem entireNumerator_of_ne_one (u : D.Row) (hu : u.u ≠ 1) :
    RowKernelGrowth.EntireNumerator D u := by
  have hnp : ¬ (D.inducers u).plus.character.IsPrincipal :=
    (RowNonprincipal.inducers_nonprincipal D u hu).1
  obtain ⟨G, hG, hGL⟩ := RowHeckeBridge.hecke_exists_entire D.recipe.A (D.inducers u).plus hnp
  have hm := RowHeckeBridge.mask_differentiable D.recipe.A (D.inducers u).plus hnp
    (RowHeckeBridge.deletionSet D u) (RowHeckeBridge.deletionSet_finite D u)
  refine ⟨fun s => Detector.finiteEulerDeletionMask F (RowHeckeBridge.deletionSet D u)
    (fun v => (D.inducers u).plus.character v.asIdeal) s * G s, hm.mul hG, fun s hs => ?_⟩
  beta_reduce
  rw [hGL s (by linarith)]
  exact (RowHeckeBridge.Lpsi_eq_mask_mul D u hnp s hs).symm

theorem rows_good_central_dyad (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ Z : ℝ, 2 ≤ Z → ∀ U : ℝ, U₀ ≤ U →
      Z ^ Scales.smallCutoffExponent < U → U ≤ Z ^ Scales.largeCutoffExponent →
        ‖Jcentral D (goodRows D ρ U) Scales.goodLine Scales.wLine Scales.zLine (U ^ ρ) Z‖ ≤
          C * Z ^ Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine * U ^ (26 / 25 + ε) := by
  classical
  obtain ⟨C1, hC1, U1, hU1, h1⟩ :=
    RowKernelGrowth.wzIntegral_decay_rect D A_F ρ hA hconv hρ ε hε 2 (by norm_num)
  obtain ⟨C2, hC2, hcnt⟩ := ActualRowCount.dyadRows_count D
  have hint : MeasureTheory.Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    integrable_one_add_norm (by simp)
  set K : ℝ := ∫ t : ℝ, (1 + ‖t‖) ^ (-(2 : ℝ)) with hK
  have hK0 : 0 ≤ K := MeasureTheory.integral_nonneg (fun t => by positivity)
  refine ⟨(C2 * (C1 * (K + 1))) + 1, by positivity, U1, hU1, ?_⟩
  intro Z hZ U hU _ _
  have hU2 : 2 ≤ U := hU1.trans hU
  have hU0 : 0 < U := by linarith
  have hZ0 : 0 < Z := by linarith
  obtain ⟨hfinD, hcard⟩ := hcnt U (by linarith)
  have hfin : (goodRows D ρ U).Finite := hfinD.subset (fun u (hu : u ∈ goodRows D ρ U) => hu.1)
  have hcardG : ((goodRows D ρ U).ncard : ℝ) ≤ C2 * U := by
    refine le_trans ?_ hcard
    exact_mod_cast Set.ncard_le_ncard (fun u (hu : u ∈ goodRows D ρ U) => hu.1) hfinD
  set E0 := Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine with hE0
  set P := U ^ ((11 / 25 : ℝ) + ε - Scales.zLine) with hP
  have hPnn : 0 ≤ P := by positivity
  have hZE : 0 ≤ Z ^ E0 := by positivity

  have hrow : ∀ u ∈ goodRows D ρ U,
      ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ t in Set.Icc (-(U ^ ρ)) (U ^ ρ),
        wzIntegral D u ((Scales.goodLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z‖ ≤
        (C1 * (K + 1)) * Z ^ E0 * P := by
    intro u hu
    obtain ⟨hud, hup, hue⟩ := hu
    have hu1 : u.u ≠ 1 := hup
    have hent := entireNumerator_of_ne_one D u hu1
    have hρU : 0 ≤ U ^ ρ := by positivity
    have hb : ∀ t ∈ Set.Icc (-(U ^ ρ)) (U ^ ρ),
        ‖wzIntegral D u ((Scales.goodLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z‖ ≤
          (C1 * Z ^ E0 * P) * (1 + ‖t‖) ^ (-(2 : ℝ)) := by
      intro t ht
      have htab : |t| ≤ U ^ ρ := abs_le.mpr ⟨ht.1, ht.2⟩
      have := h1 U hU u hu1 hent hud.1 hud.2 hue ((Scales.goodLine : ℂ) + (t : ℂ) * Complex.I) Z hZ0
        (by simp) (by
          have : Scales.goodLine ≤ Scales.rightLine := by
            unfold Scales.goodLine Scales.rightLine Scales.contourOffset; norm_num
          simpa using this) (by simpa using htab.trans (by linarith))
      simpa [hE0, Scales.kernelExponent, hP, Real.norm_eq_abs, mul_assoc, mul_comm, mul_left_comm] using this
    have hg : MeasureTheory.Integrable (fun t : ℝ => (C1 * Z ^ E0 * P) * (1 + ‖t‖) ^ (-(2 : ℝ))) :=
      hint.const_mul _
    have h2 : ‖∫ t in Set.Icc (-(U ^ ρ)) (U ^ ρ),
        wzIntegral D u ((Scales.goodLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z‖ ≤
        ∫ t in Set.Icc (-(U ^ ρ)) (U ^ ρ), (C1 * Z ^ E0 * P) * (1 + ‖t‖) ^ (-(2 : ℝ)) :=
      MeasureTheory.norm_integral_le_of_norm_le hg.integrableOn
        (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc hb)
    have h3 : ∫ t in Set.Icc (-(U ^ ρ)) (U ^ ρ), (C1 * Z ^ E0 * P) * (1 + ‖t‖) ^ (-(2 : ℝ)) ≤
        ∫ t : ℝ, (C1 * Z ^ E0 * P) * (1 + ‖t‖) ^ (-(2 : ℝ)) :=
      MeasureTheory.setIntegral_le_integral hg
        (Filter.Eventually.of_forall (fun t => by positivity))
    have e3 : ∫ t : ℝ, (C1 * Z ^ E0 * P) * (1 + ‖t‖) ^ (-(2 : ℝ)) = (C1 * Z ^ E0 * P) * K :=
      MeasureTheory.integral_const_mul _ _
    have hpi : ‖(2 * (Real.pi : ℂ))⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_mul]
      simp only [Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have := Real.pi_gt_three
      rw [inv_le_one₀ (by positivity)]
      linarith
    rw [norm_mul]
    have hB : 0 ≤ C1 * Z ^ E0 * P := by positivity
    calc ‖(2 * (Real.pi : ℂ))⁻¹‖ * ‖∫ t in Set.Icc (-(U ^ ρ)) (U ^ ρ),
          wzIntegral D u ((Scales.goodLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z‖
        ≤ 1 * ((C1 * Z ^ E0 * P) * K) :=
          mul_le_mul hpi (h2.trans (h3.trans e3.le)) (norm_nonneg _) zero_le_one
      _ ≤ (C1 * (K + 1)) * Z ^ E0 * P := by
          have : 0 ≤ C1 * Z ^ E0 * P := hB
          nlinarith [mul_nonneg this hK0]

  unfold Jcentral
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hsum := norm_sum_le hfin.toFinset (fun u => (2 * (Real.pi : ℂ))⁻¹ *
    ∫ t in Set.Icc (-(U ^ ρ)) (U ^ ρ),
      wzIntegral D u ((Scales.goodLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z)
  refine hsum.trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ (fun u hu => hrow u ((Set.Finite.mem_toFinset hfin).mp hu))).trans ?_
  rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin]
  have hUp : U * P = U ^ (26 / 25 + ε) := by
    rw [hP, ← Real.rpow_one_add' hU0.le (by unfold Scales.zLine; linarith)]
    congr 1
    unfold Scales.zLine; ring
  have hB : 0 ≤ (C1 * (K + 1)) * Z ^ E0 * P := by positivity
  calc ((goodRows D ρ U).ncard : ℝ) * ((C1 * (K + 1)) * Z ^ E0 * P)
      ≤ (C2 * U) * ((C1 * (K + 1)) * Z ^ E0 * P) := mul_le_mul_of_nonneg_right hcardG hB
    _ = (C2 * (C1 * (K + 1))) * Z ^ E0 * (U * P) := by ring
    _ = (C2 * (C1 * (K + 1))) * Z ^ E0 * U ^ (26 / 25 + ε) := by rw [hUp]
    _ ≤ ((C2 * (C1 * (K + 1))) + 1) * Z ^ E0 * U ^ (26 / 25 + ε) := by
        have : 0 ≤ Z ^ E0 * U ^ (26 / 25 + ε) := by positivity
        nlinarith

theorem exponent_sum :
    Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine + Scales.largeCutoffExponent * (26 / 25) =
      Scales.mainExponent - 7949 / 250000 := by
  unfold Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine Scales.xExponent Scales.smoothingExponent Scales.yExponent Scales.largeCutoffExponent Scales.mainExponent
  norm_num

theorem mem_intermediateDyads {Z : ℝ} (hZ : 1 ≤ Z) {k : ℕ} (hk : k ∈ intermediateDyads Z) :
    Z ^ Scales.smallCutoffExponent < (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ Z ^ Scales.largeCutoffExponent := by
  unfold intermediateDyads at hk
  rw [Finset.mem_filter, Finset.mem_range] at hk
  refine ⟨hk.2, ?_⟩
  have hpos : (0 : ℝ) < Z ^ Scales.largeCutoffExponent := Real.rpow_pos_of_pos (by linarith) _
  have h1 : (1 : ℝ) ≤ Z ^ Scales.largeCutoffExponent :=
    Real.one_le_rpow hZ (by unfold Scales.largeCutoffExponent; norm_num)
  have hnn : 0 ≤ Real.logb 2 (Z ^ Scales.largeCutoffExponent) :=
    Real.logb_nonneg (by norm_num) h1
  have hk' : (k : ℝ) ≤ Real.logb 2 (Z ^ Scales.largeCutoffExponent) := by
    have := Nat.lt_succ_iff.mp hk.1
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le hnn)
  have := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hpos).mp hk'
  simpa using this

theorem card_intermediateDyads_le {Z : ℝ} (hZ : 1 ≤ Z) :
    ((intermediateDyads Z).card : ℝ) ≤ Real.log Z / Real.log 2 + 1 := by
  unfold intermediateDyads
  have h1 : (1 : ℝ) ≤ Z ^ Scales.largeCutoffExponent :=
    Real.one_le_rpow hZ (by unfold Scales.largeCutoffExponent; norm_num)
  have hnn : 0 ≤ Real.logb 2 (Z ^ Scales.largeCutoffExponent) := Real.logb_nonneg (by norm_num) h1
  have hc : ((Finset.range (⌊Real.logb 2 (Z ^ Scales.largeCutoffExponent)⌋₊ + 1)).filter
      (fun k => Z ^ Scales.smallCutoffExponent < (2 : ℝ) ^ k)).card ≤ ⌊Real.logb 2 (Z ^ Scales.largeCutoffExponent)⌋₊ + 1 := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp
  have hc' : (((Finset.range (⌊Real.logb 2 (Z ^ Scales.largeCutoffExponent)⌋₊ + 1)).filter
      (fun k => Z ^ Scales.smallCutoffExponent < (2 : ℝ) ^ k)).card : ℝ) ≤
      Real.logb 2 (Z ^ Scales.largeCutoffExponent) + 1 := by
    have := (Nat.cast_le (α := ℝ)).mpr hc
    push_cast at this
    linarith [Nat.floor_le hnn]
  refine hc'.trans ?_
  have hlog : Real.logb 2 (Z ^ Scales.largeCutoffExponent) = Scales.largeCutoffExponent * (Real.log Z / Real.log 2) := by
    rw [Real.logb, Real.log_rpow (by linarith)]; ring
  rw [hlog]
  have hl : 0 ≤ Real.log Z / Real.log 2 :=
    div_nonneg (Real.log_nonneg hZ) (Real.log_nonneg (by norm_num))
  have : Scales.largeCutoffExponent ≤ 1 := by unfold Scales.largeCutoffExponent; norm_num
  nlinarith

theorem rows_good_central (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ Z : ℝ, Z₀ ≤ Z →
      ‖∑ k ∈ intermediateDyads Z,
          Jcentral D (goodRows D ρ ((2 : ℝ) ^ k)) Scales.goodLine Scales.wLine Scales.zLine
            (((2 : ℝ) ^ k) ^ ρ) Z‖ ≤
        C * Z ^ (Scales.mainExponent - 7949 / 250000 + ε) := by
  obtain ⟨C, hC, U₀, hU₀, hdy⟩ :=
    rows_good_central_dyad D A_F ρ hA hconv hρ (ε / 2) (by positivity)
  have hκl : Scales.largeCutoffExponent ≤ 1 := by unfold Scales.largeCutoffExponent; norm_num
  have hκl0 : 0 < Scales.largeCutoffExponent := by unfold Scales.largeCutoffExponent; norm_num
  refine ⟨C * (2 / (ε * Real.log 2) + 1), by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity, max 2 (U₀ ^ 5), le_max_left _ _, fun Z hZ => ?_⟩
  have hZ2 : 2 ≤ Z := (le_max_left _ _).trans hZ
  have hZ1 : 1 ≤ Z := by linarith
  have hZpos : 0 < Z := by linarith
  have hZU : U₀ ^ 5 ≤ Z := (le_max_right _ _).trans hZ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2 : Real.log 2 ≠ 0 := hlog2.ne'
  have hU0nn : 0 ≤ U₀ := by linarith

  have hterm : ∀ k ∈ intermediateDyads Z,
      ‖Jcentral D (goodRows D ρ ((2 : ℝ) ^ k)) Scales.goodLine Scales.wLine Scales.zLine
            (((2 : ℝ) ^ k) ^ ρ) Z‖ ≤ C * Z ^ ((Scales.mainExponent - 7949 / 250000) + ε / 2 * Scales.largeCutoffExponent) := by
    intro k hk
    obtain ⟨h1, h2⟩ := mem_intermediateDyads hZ1 hk
    have hU : U₀ ≤ (2 : ℝ) ^ k := by
      have : U₀ ≤ Z ^ Scales.smallCutoffExponent := by
        have h0 := hU0nn
        calc U₀ = (U₀ ^ 5) ^ Scales.smallCutoffExponent := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
              unfold Scales.smallCutoffExponent; norm_num
          _ ≤ Z ^ Scales.smallCutoffExponent :=
              Real.rpow_le_rpow (pow_nonneg hU0nn 5) hZU (by unfold Scales.smallCutoffExponent; norm_num)
      exact this.trans h1.le
    have := hdy Z hZ2 _ hU h1 h2
    refine this.trans ?_
    have hUpow : ((2 : ℝ) ^ k) ^ (26 / 25 + ε / 2) ≤ Z ^ (Scales.largeCutoffExponent * (26 / 25 + ε / 2)) := by
      rw [Real.rpow_mul hZpos.le]
      exact Real.rpow_le_rpow (by positivity) h2 (by positivity)
    have hexp : (Scales.mainExponent - 7949 / 250000) + ε / 2 * Scales.largeCutoffExponent = Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine + Scales.largeCutoffExponent * (26 / 25 + ε / 2) := by
      rw [← exponent_sum]; ring
    rw [hexp, Real.rpow_add hZpos, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hUpow (by positivity)) hC.le
  calc ‖∑ k ∈ intermediateDyads Z,
          Jcentral D (goodRows D ρ ((2 : ℝ) ^ k)) Scales.goodLine Scales.wLine Scales.zLine
            (((2 : ℝ) ^ k) ^ ρ) Z‖
      ≤ ∑ k ∈ intermediateDyads Z, ‖Jcentral D (goodRows D ρ ((2 : ℝ) ^ k)) Scales.goodLine
          Scales.wLine Scales.zLine (((2 : ℝ) ^ k) ^ ρ) Z‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ intermediateDyads Z, C * Z ^ ((Scales.mainExponent - 7949 / 250000) + ε / 2 * Scales.largeCutoffExponent) :=
        Finset.sum_le_sum hterm
    _ = ((intermediateDyads Z).card : ℝ) * (C * Z ^ ((Scales.mainExponent - 7949 / 250000) + ε / 2 * Scales.largeCutoffExponent)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log Z / Real.log 2 + 1) * (C * Z ^ ((Scales.mainExponent - 7949 / 250000) + ε / 2 * Scales.largeCutoffExponent)) :=
        mul_le_mul_of_nonneg_right (card_intermediateDyads_le hZ1) (by positivity)
    _ ≤ ((2 / (ε * Real.log 2) + 1) * Z ^ (ε / 2)) * (C * Z ^ ((Scales.mainExponent - 7949 / 250000) + ε / 2 * Scales.largeCutoffExponent)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hl : Real.log Z ≤ Z ^ (ε / 2) / (ε / 2) := Real.log_le_rpow_div hZpos.le (by positivity)
        have h1 : 1 ≤ Z ^ (ε / 2) := Real.one_le_rpow hZ1 (by positivity)
        have : Real.log Z / Real.log 2 ≤ 2 / (ε * Real.log 2) * Z ^ (ε / 2) := by
          rw [div_le_iff₀ hlog2]
          calc Real.log Z ≤ Z ^ (ε / 2) / (ε / 2) := hl
            _ = 2 / (ε * Real.log 2) * Z ^ (ε / 2) * Real.log 2 := by
              have : ε ≠ 0 := hε.ne'
              field_simp
        nlinarith
    _ ≤ (C * (2 / (ε * Real.log 2) + 1)) * Z ^ ((Scales.mainExponent - 7949 / 250000) + ε) := by
        have h3 : Z ^ (ε / 2) * Z ^ ((Scales.mainExponent - 7949 / 250000) + ε / 2 * Scales.largeCutoffExponent) ≤ Z ^ ((Scales.mainExponent - 7949 / 250000) + ε) := by
          rw [← Real.rpow_add hZpos]
          exact Real.rpow_le_rpow_of_exponent_le hZ1 (by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hκl)])
        have hc : 0 ≤ C * (2 / (ε * Real.log 2) + 1) := by positivity
        calc ((2 / (ε * Real.log 2) + 1) * Z ^ (ε / 2)) * (C * Z ^ ((Scales.mainExponent - 7949 / 250000) + ε / 2 * Scales.largeCutoffExponent))
            = (C * (2 / (ε * Real.log 2) + 1)) *
              (Z ^ (ε / 2) * Z ^ ((Scales.mainExponent - 7949 / 250000) + ε / 2 * Scales.largeCutoffExponent)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 hc

end

end DedekindZetaZeroFree.Quantitative.RowsGoodCentral

end
