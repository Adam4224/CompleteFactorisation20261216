-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0460
public import DZ436.P0688
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import DZ436.P0302
public import DZ436.P0664
public import DZ436.P0666
public import DZ436.P0672
public import DZ436.P0687
public import DZ436.P0422
public import DZ436.P0228
public import DZ436.P0503
public import DZ436.P0416

@[expose] public section

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.FiniteEulerFactorNonvanishing
section







namespace DedekindZetaZeroFree.PrincipalMellin

open scoped NumberField
open NumberField IsDedekindDomain

private theorem rayChar_transport_apply
    {F : Type} [Field F] [NumberField F] {𝔪 𝔪' : Ideal (𝓞 F)} (h : 𝔪 = 𝔪')
    (η : RayClassCharacter F 𝔪) :
    ((h ▸ η : RayClassCharacter F 𝔪') : Ideal (𝓞 F) → ℂ) = η := by
  cases h
  rfl

theorem incomplete_nonzero_of_enlargement
    (F : Type) [Field F] [NumberField F]
    (S A : SArithmeticData F) (hSA : S.Sf ⊆ A.Sf)
    (hmod : A.modulus = S.modulus)
    (η : RayClassCharacter F S.modulus) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F S.modulus η)
    (hηA : (hmod.symm ▸ η).IsPrincipal)
    (Q : PrincipalRayHeckeData F A.modulus (hmod.symm ▸ η))
    (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1)
    (hA : comparisonPrincipalIncompleteL F A (hmod.symm ▸ η) hηA Q s ≠ 0) :
    comparisonPrincipalIncompleteL F S η hη P s ≠ 0 := by
  classical
  have hchar : ∀ I : Ideal (𝓞 F), (hmod.symm ▸ η) I = η I := by
    intro I
    rw [rayChar_transport_apply (hmod.symm) η]

  have hright : ∀ z : ℂ, 1 < z.re → P.L z = Q.L z := by
    intro z hz
    have hseries : HasSum (fun I : Ideal (𝓞 F) =>
        η I * (Ideal.absNorm I : ℂ) ^ (-z)) (Q.L z) := by
      convert Q.series z hz using 1
      ext I
      rw [hchar I]
    exact (P.series z hz).unique hseries

  have hopen := mellin_punctured_halfplane_isOpen 0 (by norm_num)
  have hPa : AnalyticOnNhd ℂ P.L {s : ℂ | 0 < s.re ∧ s ≠ 1} :=
    P.L_holo.analyticOnNhd hopen
  have hQa : AnalyticOnNhd ℂ Q.L {s : ℂ | 0 < s.re ∧ s ≠ 1} :=
    Q.L_holo.analyticOnNhd hopen
  have hfreq : ∃ᶠ z in nhdsWithin (2 : ℂ) {2}ᶜ, P.L z = Q.L z := by
    apply (accPt_iff_frequently_nhdsNE.mp mellin_punctured_halfplane_two_accPt).mono
    rintro z ⟨t, ht, rfl⟩
    apply hright
    simp
  have heq := hPa.eqOn_of_preconnected_of_frequently_eq hQa
    (mellin_punctured_halfplane_isPreconnected 0 (by norm_num))
    (mellin_punctured_halfplane_two_mem 0 (by norm_num)) hfreq
  have hL : P.L s = Q.L s := heq ⟨hs, hs1⟩

  set f : HeightOneSpectrum (𝓞 F) → ℂ := fun v =>
    (1 - η v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s)) with hf
  have hchar' : ∀ v : HeightOneSpectrum (𝓞 F),
      (1 - (hmod.symm ▸ η) v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))
        = f v := by
    intro v
    rw [hf, hchar v.asIdeal]
  have hsplit : ∏ v ∈ A.Sf, f v =
      (∏ v ∈ S.Sf, f v) * ∏ v ∈ A.Sf \ S.Sf, f v := by
    rw [← Finset.prod_sdiff hSA, mul_comm]
  have key : comparisonPrincipalIncompleteL F A (hmod.symm ▸ η) hηA Q s =
      comparisonPrincipalIncompleteL F S η hη P s * (∏ v ∈ A.Sf \ S.Sf, f v) := by
    unfold comparisonPrincipalIncompleteL
    rw [hL]
    simp only [hchar']
    rw [hsplit]
    ring
  intro hS
  exact hA (by rw [key, hS, zero_mul])

end DedekindZetaZeroFree.PrincipalMellin

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.HolomorphicZeroTransfer
section







open Filter
open scoped Topology

namespace DedekindZetaZeroFree

theorem mellin_holomorphic_zero_transfer
    (σ : ℝ) (hσ : σ < 1) (L T N : ℂ → ℂ)
    (hL : AnalyticOnNhd ℂ L {s : ℂ | σ < s.re ∧ s ≠ 1})
    (hT : AnalyticOnNhd ℂ T {s : ℂ | σ < s.re ∧ s ≠ 1})
    (hN : AnalyticOnNhd ℂ N {s : ℂ | σ < s.re ∧ s ≠ 1})
    (haxis : ∀ t : ℝ,
      L ((2 : ℂ) + t * Complex.I) * T ((2 : ℂ) + t * Complex.I) =
        N ((2 : ℂ) + t * Complex.I))
    (hN_ne : ∀ s ∈ {s : ℂ | σ < s.re ∧ s ≠ 1}, N s ≠ 0) :
    ∀ s ∈ {s : ℂ | σ < s.re ∧ s ≠ 1}, L s ≠ 0 := by

  have hprod : AnalyticOnNhd ℂ (fun z => L z * T z) {s : ℂ | σ < s.re ∧ s ≠ 1} :=
    hL.mul hT

  have hacc : AccPt (2 : ℂ) (𝓟 {z : ℂ | ∃ t : ℝ, t ≠ 0 ∧ z = (2 : ℂ) + t * Complex.I}) :=
    mellin_punctured_halfplane_two_accPt
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), L z * T z = N z := by
    refine (accPt_iff_frequently_nhdsNE.mp hacc).mono ?_
    rintro z ⟨t, -, rfl⟩
    exact haxis t

  have heq : Set.EqOn (fun z => L z * T z) N {s : ℂ | σ < s.re ∧ s ≠ 1} :=
    hprod.eqOn_of_preconnected_of_frequently_eq hN
      (mellin_punctured_halfplane_isPreconnected σ hσ)
      (mellin_punctured_halfplane_two_mem σ hσ) hfreq
  intro s hs hLs
  have hzero : L s * T s = N s := heq hs
  simp only [hLs, zero_mul] at hzero
  exact hN_ne s hs hzero.symm

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.ProbeInversion
section












namespace DedekindZetaZeroFree.MomentSources
open MeasureTheory Filter Asymptotics

theorem fixed_probe_assembly
    (I f : ℝ → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hI : ∀ ε : ℝ, 0 < ε → I =O[atTop] (fun x : ℝ => x ^ (933 / 2000 + ε : ℝ)))
    (hcomparison : (fun x : ℝ => I x - c * f x) =O[atTop]
      (fun x : ℝ => x ^ ((7 / 15 : ℝ) - 1 / 2500)))
    (L N G : ℂ → ℂ)
    (hL : AnalyticOnNhd ℂ L {s : ℂ | (5999 / 6000 : ℝ) < s.re ∧ s ≠ 1})
    (hN : AnalyticOnNhd ℂ N {s : ℂ | (5999 / 6000 : ℝ) < s.re ∧ s ≠ 1})
    (hN_ne : ∀ s ∈ {s : ℂ | (5999 / 6000 : ℝ) < s.re ∧ s ≠ 1}, N s ≠ 0)
    (hG : DifferentiableOn ℂ G {s : ℂ | 1 < s.re})
    (hdecay : ∀ a b : ℝ, 1 < a → a ≤ b → ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ Set.Icc a b, ∀ t : ℝ, ‖G ((r : ℂ) + t * Complex.I)‖ ≤ C / (1 + t ^ 2))
    (hinv : ∀ x : ℝ, 0 < x → ((x ^ (8 / 15 : ℝ) : ℝ) : ℂ) * f x =
      mellinInv (-2) (fun z : ℂ => G (-z)) x)
    (hquotient : ∀ s : ℂ, 1 < s.re → G s = N s / L s)
    (hL_right : ∀ s : ℂ, 1 < s.re → L s ≠ 0) :
    ∀ s : ℂ, (5999 / 6000 : ℝ) < s.re → s ≠ 1 → L s ≠ 0 := by
  let g : ℝ → ℂ := fun x => ((x ^ (8 / 15 : ℝ) : ℝ) : ℂ) * f x
  have htop : ∀ ε : ℝ, 0 < ε → g =O[atTop]
      (fun x : ℝ => x ^ (5999 / 6000 + ε : ℝ)) :=
    (mellin_probe_growth I f c hc hI hcomparison).2
  obtain ⟨hg_cont, hg_local, hg_zero, -⟩ := mellin_right_shift_flat G g hG hdecay hinv
  have hT := mellin_arbitrary_epsilon_holomorphic g (5999 / 6000) hg_local htop hg_zero
  have hg_mellin : MellinConvergent g (-(2 : ℂ)) :=
    mellin_arbitrary_epsilon_convergent g (5999 / 6000) hg_local htop hg_zero 2 (by norm_num)
  have hG_cont : Continuous (fun t : ℝ => G ((2 : ℂ) + t * Complex.I)) := by
    apply hG.continuousOn.comp_continuous
    · fun_prop
    · intro t; simp
  obtain ⟨C, -, hb⟩ := hdecay 2 2 (by norm_num) le_rfl
  have hG_int : Integrable (fun t : ℝ => G ((2 : ℂ) + t * Complex.I)) := by
    refine (integrable_inv_one_add_sq.const_mul C).mono' hG_cont.aestronglyMeasurable ?_
    filter_upwards [] with t
    simpa [div_eq_mul_inv] using hb 2 ⟨le_rfl, le_rfl⟩ t
  have haxis := mellin_converse_axis_inversion 2 g G (by norm_num) hg_cont hg_mellin
    hG_int hG_cont hinv
  have hprod : ∀ t : ℝ, L ((2 : ℂ) + t * Complex.I) *
      mellin g (-((2 : ℂ) + t * Complex.I)) = N ((2 : ℂ) + t * Complex.I) := by
    intro t
    have ht : 1 < ((2 : ℂ) + t * Complex.I).re := by simp
    have haxis_t : mellin g (-((2 : ℂ) + t * Complex.I)) =
        G ((2 : ℂ) + t * Complex.I) := by simpa using haxis t
    rw [haxis_t, hquotient _ ht]
    exact mul_div_cancel₀ _ (hL_right _ ht)
  have hzero := mellin_holomorphic_zero_transfer (5999 / 6000) (by norm_num)
    L (fun s => mellin g (-s)) N hL (hT.mono (fun s hs => hs.1)) hN hprod hN_ne
  intro s hs hs1
  exact hzero s ⟨hs, hs1⟩

theorem inverse_formula
    (F : Type) [Field F] [NumberField F] (S : SArithmeticData F)
    (η : RayClassCharacter F S.modulus) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F S.modulus η) (Hη : ℂ → ℂ)
    (x : ℝ) (hx : 0 < x) :
    ((x ^ (8 / 15 : ℝ) : ℝ) : ℂ) * comparisonPrincipalSpectralTransform F S η hη P Hη x =
      mellinInv (-2) (fun z : ℂ => Complex.exp ((-z - 5 / 6) ^ 2) * Hη (-z) /
        comparisonPrincipalIncompleteL F S η hη P (-z)) x := by
  have hpow (s : ℂ) : ((x ^ (8 / 15 : ℝ) : ℝ) : ℂ) *
      comparisonRealPower x (comparisonC s) = (x : ℂ) ^ s := by
    rw [Complex.ofReal_cpow hx.le]
    unfold comparisonRealPower comparisonC
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      Complex.ofReal_log hx.le, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hreflect (t : ℝ) : -((-2 : ℂ) + (t : ℂ) * Complex.I) =
      (2 : ℂ) + (-t : ℝ) * Complex.I := by push_cast; ring
  unfold comparisonPrincipalSpectralTransform comparisonVerticalIntegral mellinInv
  simp only [Complex.real_smul, smul_eq_mul]
  norm_num only [Complex.ofReal_neg, Complex.ofReal_ofNat]
  simp_rw [hreflect]
  rw [integral_neg_eq_self (fun t : ℝ =>
    (x : ℂ) ^ ((2 : ℂ) + t * Complex.I) *
      (Complex.exp (((2 : ℂ) + t * Complex.I - 5 / 6) ^ 2) *
        Hη ((2 : ℂ) + t * Complex.I) /
        comparisonPrincipalIncompleteL F S η hη P ((2 : ℂ) + t * Complex.I))) volume]
  rw [mul_left_comm, ← integral_const_mul]
  have hcoeff : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (2 * (Real.pi : ℂ))⁻¹ := by push_cast; simp only [one_div]
  rw [hcoeff]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  rw [← hpow]
  ring

theorem recipe_zero_free_of_moment
    {F : Type} [Field F] [NumberField F] {S : SArithmeticData F}
    {η : RayClassCharacter F S.modulus} (R : PrincipalMellin.ActualRecipe S η)
    (hmoment : PoissonProbe.BalancedReflectedMomentConclusion R.A R.probe.coefficients) :
    ∀ s : ℂ, (5999 / 6000 : ℝ) < s.re → s ≠ 1 → R.L s ≠ 0 := by
  have hgrowth : ∀ ε : ℝ, 0 < ε → R.I =O[atTop]
      (fun x : ℝ => x ^ (933 / 2000 + ε : ℝ)) := by
    intro ε hε
    obtain ⟨C, _, hbound⟩ := PoissonProbe.principal_reflected_exponent_bound_of_moment
      R.A R.σ R.target R.traceBad R.probe hmoment ε hε
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with Z hZ
    change ‖NormalizedProbe.probe R.A R.probe.coefficients R.probe.domain
      R.probe.W0 R.probe.W1 (Z ^ (9 / 10 : ℝ)) (Z ^ (133 / 1000 : ℝ)) Z‖ ≤ _
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] using hbound Z hZ
  obtain ⟨hc, hcomparison⟩ := PrincipalMellin.actual_principal_comparison S η R
  obtain ⟨hN, hNne, hG, hdecay, hright⟩ := PrincipalMellin.actual_principal_spectral_properties S η R
  have hL : AnalyticOnNhd ℂ R.L {s : ℂ | (5999 / 6000 : ℝ) < s.re ∧ s ≠ 1} := by
    apply DifferentiableOn.analyticOnNhd _ (mellin_punctured_halfplane_isOpen (5999 / 6000) (by norm_num))
    unfold PrincipalMellin.ActualRecipe.L comparisonPrincipalIncompleteL
    apply (R.continuation.L_holo.mono (fun s (hs : s ∈ {s : ℂ | (5999 / 6000 : ℝ) < s.re ∧ s ≠ 1}) => ⟨by linarith [hs.1], hs.2⟩)).mul
    apply DifferentiableOn.fun_finsetProd
    intro v hv
    unfold comparisonRealPower
    fun_prop
  exact fixed_probe_assembly R.I R.f R.c hc hgrowth hcomparison R.L R.N R.G hL
    hN hNne hG hdecay (fun x hx => inverse_formula F R.A R.target R.probe.principal R.continuation R.H x hx)
    (fun _ _ => rfl) hright

end DedekindZetaZeroFree.MomentSources

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.ZeroExclusion
section







namespace DedekindZetaZeroFree.Quantitative.RecipeZeroFree

noncomputable section

open DedekindZetaZeroFree NumberField

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem zetaSCont_analytic :
    AnalyticOnNhd ℂ D.zetaSCont {s : ℂ | 31 / 32 < s.re ∧ s ≠ 1} := by
  have h1 : IsOpen {s : ℂ | 31 / 32 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {s : ℂ | s ≠ 1} := isOpen_ne
  have hopen : IsOpen {s : ℂ | 31 / 32 < s.re ∧ s ≠ 1} := h1.inter h2
  have hsub : {s : ℂ | 31 / 32 < s.re ∧ s ≠ 1} ⊆ {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
    rintro s ⟨hs1, hs2⟩
    exact ⟨lt_trans (by norm_num) hs1, hs2⟩
  have hL : DifferentiableOn ℂ D.recipe.continuation.L {s : ℂ | 0 < s.re ∧ s ≠ 1} :=
    D.recipe.continuation.L_holo
  have hE : Differentiable ℂ (fun s : ℂ => ∏ v ∈ D.recipe.A.Sf,
      (1 - D.recipe.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))) := by
    apply Differentiable.fun_finsetProd
    intro v _
    unfold comparisonRealPower
    fun_prop
  have hfun : D.zetaSCont = fun s : ℂ => D.recipe.continuation.L s *
      ∏ v ∈ D.recipe.A.Sf,
        (1 - D.recipe.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s)) := rfl
  have hd : DifferentiableOn ℂ D.zetaSCont {s : ℂ | 31 / 32 < s.re ∧ s ≠ 1} := by
    rw [hfun]
    exact (hL.mono hsub).mul hE.differentiableOn
  exact hd.analyticOnNhd hopen

theorem recipe_zero_free (s : ℂ) (hs : 31 / 32 < s.re) (hs1 : s ≠ 1) :
    D.zetaSCont s ≠ 0 := by
  have h1 : IsOpen {s : ℂ | 31 / 32 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {s : ℂ | s ≠ 1} := isOpen_ne
  have hU : IsOpen {s : ℂ | 31 / 32 < s.re ∧ s ≠ 1} := h1.inter h2
  have hT : AnalyticOnNhd ℂ (DedekindZetaZeroFree.Quantitative.MellinTransform.T D)
      {s : ℂ | 31 / 32 < s.re ∧ s ≠ 1} :=
    ((DedekindZetaZeroFree.Quantitative.MellinHolomorphic.T_differentiableOn D).mono
      (fun z (hz : z ∈ {s : ℂ | 31 / 32 < s.re ∧ s ≠ 1}) => hz.1)).analyticOnNhd hU
  have hN : AnalyticOnNhd ℂ
      (fun s : ℂ => Complex.exp ((s - 5 / 6) ^ 2) * DedekindZetaZeroFree.Quantitative.Spectral.H D s)
      {s : ℂ | 31 / 32 < s.re ∧ s ≠ 1} :=
    ((DedekindZetaZeroFree.Quantitative.SpectralData.numerator_differentiableOn D).mono
      (fun z (hz : z ∈ {s : ℂ | 31 / 32 < s.re ∧ s ≠ 1}) => hz.1)).analyticOnNhd hU
  have key := DedekindZetaZeroFree.mellin_holomorphic_zero_transfer (31 / 32) (by norm_num)
    D.zetaSCont (DedekindZetaZeroFree.Quantitative.MellinTransform.T D)
    (fun s : ℂ => Complex.exp ((s - 5 / 6) ^ 2) * DedekindZetaZeroFree.Quantitative.Spectral.H D s)
    (zetaSCont_analytic D) hT hN
    (fun t : ℝ => DedekindZetaZeroFree.Quantitative.MellinAxis.zetaS_mul_T_axis D t)
    (fun s hs => DedekindZetaZeroFree.Quantitative.SpectralData.numerator_ne_zero D s hs.1)
  have hmem : s ∈ {s : ℂ | 31 / 32 < s.re ∧ s ≠ 1} := ⟨hs, hs1⟩
  exact key s hmem

end

end DedekindZetaZeroFree.Quantitative.RecipeZeroFree

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Dedekind.FiniteEulerRestoration
section









namespace DedekindZetaZeroFree
namespace PrincipalPointwise

noncomputable section
open scoped NumberField Classical Topology
open Filter

theorem principal_top_series_eq_dedekindZeta
    (F : Type) [Field F] [NumberField F]
    (η : RayClassCharacter F ⊤) (hη : η.IsPrincipal)
    (s : ℂ) (hs : 1 < s.re) :
    (∑' I : Ideal (𝓞 F), η I * (Ideal.absNorm I : ℂ) ^ (-s)) =
      NumberField.dedekindZeta F s := by
  have hsum := (heckeDirichlet_right_edge F s.re hs ⊤ top_ne_bot η s le_rfl).1
  have hgroup := hsum.hasSum.tsum_fiberwise (fun I : Ideal (𝓞 F) => Ideal.absNorm I)
  have hfiber (n : ℕ) :
      (∑' I : {I : Ideal (𝓞 F) // Ideal.absNorm I = n},
        η I.val * (Ideal.absNorm I.val : ℂ) ^ (-s)) =
      LSeries.term (fun n => (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ)) s n := by
    by_cases hn : n = 0
    · subst n
      have hz (I : {I : Ideal (𝓞 F) // Ideal.absNorm I = 0}) :
          η I.val * (Ideal.absNorm I.val : ℂ) ^ (-s) = 0 := by
        have hI : I.val = ⊥ := Ideal.absNorm_eq_zero_iff.mp I.property
        rw [hI, (η.eq_zero_iff' ⊥).mpr (Or.inl rfl), zero_mul]
      simp [hz, LSeries.term]
    · have hterm (I : {I : Ideal (𝓞 F) // Ideal.absNorm I = n}) :
          η I.val * (Ideal.absNorm I.val : ℂ) ^ (-s) = (n : ℂ) ^ (-s) := by
        have hI : I.val ≠ ⊥ := by
          intro h
          exact hn (by simpa [h] using I.property.symm)
        rw [hη I.val hI (by simp), one_mul, I.property]
      simp_rw [hterm]
      rw [tsum_const, nsmul_eq_mul, LSeries.term_of_ne_zero hn]
      simp [Complex.cpow_neg, div_eq_mul_inv]
  have heq : (fun n => ∑' I : {I : Ideal (𝓞 F) // Ideal.absNorm I = n},
      η I.val * (Ideal.absNorm I.val : ℂ) ^ (-s)) =
      LSeries.term (fun n => (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ)) s :=
    funext hfiber
  change HasSum (fun n => ∑' I : {I : Ideal (𝓞 F) // Ideal.absNorm I = n},
    η I.val * (Ideal.absNorm I.val : ℂ) ^ (-s)) _ at hgroup
  rw [heq] at hgroup
  exact hgroup.tsum_eq.symm

theorem continuation_eq_of_right_match
    (L f : ℂ → ℂ)
    (hL : DifferentiableOn ℂ L {s : ℂ | 0 < s.re ∧ s ≠ 1})
    (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hmatch : ∀ s : ℂ, 1 < s.re → L s = f s) :
    ∀ s : ℂ, 0 < s.re → s ≠ 1 → L s = f s := by
  have hopen := mellin_punctured_halfplane_isOpen 0 (by norm_num)
  have hLa : AnalyticOnNhd ℂ L {s : ℂ | 0 < s.re ∧ s ≠ 1} :=
    hL.analyticOnNhd hopen
  have hfa : AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re ∧ s ≠ 1} :=
    (hf.mono (fun s (hs : s ∈ {s : ℂ | 0 < s.re ∧ s ≠ 1}) => hs.2)).analyticOnNhd hopen
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), L z = f z := by
    have hacc := mellin_punctured_halfplane_two_accPt
    apply (accPt_iff_frequently_nhdsNE.mp hacc).mono
    rintro z ⟨t, ht, rfl⟩
    apply hmatch
    simp
  have heq := hLa.eqOn_of_preconnected_of_frequently_eq hfa
    (mellin_punctured_halfplane_isPreconnected 0 (by norm_num))
    (mellin_punctured_halfplane_two_mem 0 (by norm_num)) hfreq
  intro s hs hs1
  exact heq ⟨hs, hs1⟩

theorem principal_top_continuation_eq
    (F : Type) [Field F] [NumberField F]
    (η : RayClassCharacter F ⊤) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F ⊤ η)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hmatch : ∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta F s) :
    ∀ s : ℂ, 0 < s.re → s ≠ 1 → P.L s = f s := by
  apply continuation_eq_of_right_match P.L f P.L_holo hf
  intro s hs
  rw [← (P.series s hs).tsum_eq,
    principal_top_series_eq_dedekindZeta F η hη s hs, hmatch s hs]

theorem continuation_ne_zero_of_incomplete_ne_zero
    (F : Type) [Field F] [NumberField F]
    (S : SArithmeticData F) (hmod : S.modulus = ⊤)
    (η : RayClassCharacter F S.modulus) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F S.modulus η)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hmatch : ∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta F s)
    (hzero : ∀ s : ℂ, (5999 / 6000 : ℝ) < s.re → s ≠ 1 →
      comparisonPrincipalIncompleteL F S η hη P s ≠ 0) :
    ∀ s : ℂ, (5999 / 6000 : ℝ) < s.re → s ≠ 1 → f s ≠ 0 := by
  have hLf : ∀ s : ℂ, 0 < s.re → s ≠ 1 → P.L s = f s := by
    clear hzero
    revert η hη P
    rw [hmod]
    intro η hη P
    exact principal_top_continuation_eq F η hη P f hf hmatch
  intro s hs hs1 hfs
  apply hzero s hs hs1
  simp [comparisonPrincipalIncompleteL, hLf s (by linarith) hs1, hfs]

end
end PrincipalPointwise
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.PrincipalSourceCriterion
section







namespace DedekindZetaZeroFree.MomentSources

theorem principal_zero_free_of_selected_source
    (F : Type) [Field F] [NumberField F]
    (S : SArithmeticData F) (η : RayClassCharacter F S.modulus)
    (hη : η.IsPrincipal) (P : PrincipalRayHeckeData F S.modulus η)
    (R : PrincipalMellin.ActualRecipe S η) (M : SelectedMomentSource R) :
    ∀ s : ℂ, (5999 / 6000 : ℝ) < s.re → s ≠ 1 →
      comparisonPrincipalIncompleteL F S η hη P s ≠ 0 := by
  have hzero := recipe_zero_free_of_moment R (moment_of_source R M)
  intro s hs hs1
  exact PrincipalMellin.incomplete_nonzero_of_enlargement F S R.A
    R.containsOriginal R.sameModulus η hη P R.probe.principal R.continuation
    s (by linarith) hs1 (hzero s hs hs1)

end DedekindZetaZeroFree.MomentSources

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.PrincipalNonvanishing
section








namespace DedekindZetaZeroFree.Quantitative

open DedekindZetaZeroFree

theorem comparisonPrincipalIncompleteL_ne_zero
    (F : Type) [Field F] [NumberField F] (S : SArithmeticData F)
    (η : RayClassCharacter F S.modulus) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F S.modulus η) :
    ∀ s : ℂ, 31 / 32 < s.re → s ≠ 1 →
      comparisonPrincipalIncompleteL F S η hη P s ≠ 0 := by
  obtain ⟨R, hR, ⟨M⟩⟩ := DedekindZetaZeroFree.MomentSources.source_exists S η hη P
  intro s hs hs1
  have hzero : R.L s ≠ 0 :=
    RecipeZeroFree.recipe_zero_free (⟨R, hR, M⟩ : FixedData S η) s hs hs1
  exact PrincipalMellin.incomplete_nonzero_of_enlargement F S R.A
    R.containsOriginal R.sameModulus η hη P R.probe.principal R.continuation
    s (by linarith) hs1 hzero

end DedekindZetaZeroFree.Quantitative

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.PrincipalIncompleteLFunction
section







namespace DedekindZetaZeroFree

theorem principal_mellin_zero_free
    (F : Type) [Field F] [NumberField F]
    (S : SArithmeticData F)
    (η : RayClassCharacter F S.modulus) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F S.modulus η) :
    ∀ s : ℂ, (5999 / 6000 : ℝ) < s.re → s ≠ 1 →
      comparisonPrincipalIncompleteL F S η hη P s ≠ 0 := by
  obtain ⟨R, _, ⟨M⟩⟩ := MomentSources.source_exists S η hη P
  exact MomentSources.principal_zero_free_of_selected_source F S η hη P R M

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Dedekind.TwelfthRootPointwiseNonvanishing
section







section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.PrincipalMu12Pointwise

theorem trivial_modulus_arithmetic_data_exists
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    ∃ S : SArithmeticData F, S.zeta12 = ζ ∧ S.modulus = ⊤ := by
  classical
  have h6 : (Ideal.span {(6 : 𝓞 F)} : Ideal (𝓞 F)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast (show (6 : ℚ) ≠ 0 by norm_num)
  refine ⟨{
    zeta12 := ζ
    primitive_zeta12 := hζ
    Sf := (Ideal.finite_factors h6).toFinset
    S₀ := ∅
    bad_subset := Finset.empty_subset _
    modulus := ⊤
    modulus_ne_zero := ?_
    above_six := ?_
    modulus_support := ?_ }, rfl, rfl⟩
  · intro h
    have hmem : (1 : 𝓞 F) ∈ (⊥ : Ideal (𝓞 F)) := by rw [← h]; exact Submodule.mem_top
    exact one_ne_zero (Ideal.mem_bot.mp hmem)
  · intro v hv
    rw [Set.Finite.mem_toFinset]
    exact Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_iff_mem v.asIdeal |>.mpr hv)
  · intro v hv
    exact absurd (top_le_iff.mp hv) v.isPrime.ne_top

end DedekindZetaZeroFree.PrincipalMu12Pointwise

end

section

namespace DedekindZetaZeroFree

theorem principal_mu12_continuation_ne_zero
    (F : Type) [Field F] [NumberField F]
    (htc : NumberField.IsTotallyComplex F) (hmu : ∃ ζ : F, IsPrimitiveRoot ζ 12)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hmatch : ∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta F s) :
    ∀ s : ℂ, 5999 / 6000 < s.re → s ≠ 1 → f s ≠ 0 := by
  obtain ⟨ζ, hζ⟩ := hmu
  obtain ⟨S, _, hmod⟩ :=
    PrincipalMu12Pointwise.trivial_modulus_arithmetic_data_exists F ζ hζ
  have hchar : ∃ η : RayClassCharacter F S.modulus,
      η.IsPrincipal ∧ η.IsPrimitive := by
    rw [hmod]
    exact PrincipalMu12Pointwise.principal_primitive_top_character_exists F
  obtain ⟨η, hη, hprim⟩ := hchar
  obtain ⟨P⟩ := principalRayHeckeData_exists F htc S.modulus
    S.modulus_ne_zero η hprim hη
  exact PrincipalPointwise.continuation_ne_zero_of_incomplete_ne_zero
    F S hmod η hη P f hf hmatch
    (principal_mellin_zero_free F S η hη P)

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.TwelfthRootNonvanishing
section








namespace DedekindZetaZeroFree.Quantitative

open DedekindZetaZeroFree

theorem mu12_continuation_ne_zero (F : Type) [Field F] [NumberField F]
    (htc : NumberField.IsTotallyComplex F) (hmu : ∃ ζ : F, IsPrimitiveRoot ζ 12) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
      (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta F s) ∧
      ∀ s : ℂ, 31 / 32 < s.re → s ≠ 1 → f s ≠ 0 := by
  obtain ⟨f, hf, hmatch⟩ := DedekindZetaZeroFree.dedekindZeta_continuation F
  refine ⟨f, hf, hmatch, ?_⟩
  obtain ⟨ζ, hζ⟩ := hmu
  obtain ⟨S, _, hmod⟩ :=
    PrincipalMu12Pointwise.trivial_modulus_arithmetic_data_exists F ζ hζ
  have hchar : ∃ η : RayClassCharacter F S.modulus,
      η.IsPrincipal ∧ η.IsPrimitive := by
    rw [hmod]
    exact PrincipalMu12Pointwise.principal_primitive_top_character_exists F
  obtain ⟨η, hη, hprim⟩ := hchar
  obtain ⟨P⟩ := principalRayHeckeData_exists F htc S.modulus
    S.modulus_ne_zero η hprim hη
  have hLf : ∀ s : ℂ, 0 < s.re → s ≠ 1 → P.L s = f s := by
    clear hprim
    revert η hη P
    rw [hmod]
    intro η hη P
    exact PrincipalPointwise.principal_top_continuation_eq F η hη P f hf hmatch
  intro s hs hs1 hfs
  apply comparisonPrincipalIncompleteL_ne_zero F S η hη P s hs hs1
  simp [comparisonPrincipalIncompleteL, hLf s (by linarith) hs1, hfs]

end DedekindZetaZeroFree.Quantitative

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.DedekindZetaNonvanishing
section








namespace DedekindZetaZeroFree.Quantitative

open DedekindZetaZeroFree

theorem dedekindZeta_ne_zero (K : Type) [Field K] [NumberField K] :
    ∃ f : Complex → Complex,
      DifferentiableOn Complex f (({1} : Set Complex)ᶜ) ∧
      (∀ s : Complex, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧
      ∀ s : Complex, 31 / 32 < s.re → s ≠ 1 → f s ≠ 0 := by
  obtain ⟨hGal, hcomm, hTC, hζ⟩ := cyclotomic12_context K
  obtain ⟨fF, hfF, hagF, hnzF⟩ :=
    mu12_continuation_ne_zero (CyclotomicField 12 K) hTC ⟨hζ.choose, hζ.choose_spec.1⟩
  exact dedekindZeta_zeroFree_of_abelian_extension K (CyclotomicField 12 K)
    hcomm (31 / 32) fF hfF hagF hnzF

end DedekindZetaZeroFree.Quantitative

end
