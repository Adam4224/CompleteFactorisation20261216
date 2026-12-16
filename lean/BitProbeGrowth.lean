module

public import RiemannJensen.Dedekind.EulerLogComparison
public import RiemannJensen.Dedekind.ZetaStripBounds

@[expose] public section

/-!
# Field-uniform bounds on the regularized Dedekind zeta function

The vertical strip and left edge proofs adapt RiemannJensen, commit
99f4e82d63ea2decb9a671d7e49595b7f79dcee6 (Apache-2.0),
Dedekind/ZetaStripBounds.lean and Dedekind/EulerLogComparison.lean.
We retain the explicit Phragmén–Lindelöf constant and replace the
field-dependent prime sum with a bound exponential in the degree.
-/

noncomputable section
namespace BitProbeGrowth
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
open RiemannJensen AntRHScratch
open NumberField IsDedekindDomain Complex Filter Set
open scoped Topology ComplexConjugate
open P2MW.S_NumberField_exists_norm_sub_one_mul_dedekindZeta_continuation_le_mul_exp_mul_im_sq.R4Z2a
  (absDiscr absDiscr_pos intCast_abs_discr_eq_ofReal_absDiscr invGammaFactor
    differentiable_invGammaFactor isOpen_compl01 isPreconnected_compl01
    dedekindZeta_eq_mul_invGammaFactor)
open P2MW.S_PhragmenLindelof_exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip.R4PLpoly
open Topology

def A : ℝ := |Real.log (riemannZeta (((3/2 : ℝ)) : ℂ)).re|

theorem A_nonneg : 0 ≤ A := abs_nonneg _

private theorem compare {σ : ℝ} (hσ : 3/2 ≤ σ) :
    Real.log (riemannZeta (σ : ℂ)).re ≤ A := by
  apply le_trans _ (le_abs_self _)
  rw [← tsum_neg_log_one_sub_prime_rpow_eq_log_riemannZeta (by linarith : 1 < σ),
    ← tsum_neg_log_one_sub_prime_rpow_eq_log_riemannZeta (by norm_num : (1 : ℝ) < 3/2)]
  refine Summable.tsum_le_tsum (fun p => ?_) (summable_neg_log_one_sub_prime_rpow (by linarith))
    (summable_neg_log_one_sub_prime_rpow (by norm_num))
  have hp1 : (1 : ℝ) < p := by exact_mod_cast p.2.one_lt
  rw [neg_le_neg_iff]
  exact Real.log_le_log (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)))
    (sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)) 1)

variable (K : Type) [Field K] [NumberField K]

theorem right (s : ℂ) (hs : 3/2 ≤ s.re) :
    Real.exp (-(Module.finrank ℚ K : ℝ) * A) ≤ ‖dedekindZeta K s‖ ∧
      ‖dedekindZeta K s‖ ≤ Real.exp ((Module.finrank ℚ K : ℝ) * A) := by
  have hs' : 1 < s.re := by linarith
  have bound : ‖dedekindEulerLog K s‖ ≤ (Module.finrank ℚ K : ℝ) * A :=
    (norm_dedekindEulerLog_le_log_riemannZeta K hs').trans
      (mul_le_mul_of_nonneg_left (compare hs) (Nat.cast_nonneg _))
  have eq : analyticDedekindZeta K s = dedekindZeta K s := analyticDedekindZeta_eq_raw K s hs'
  rw [← eq, ← dedekindEulerLog_exp K hs', Complex.norm_exp, neg_mul]
  exact ⟨Real.exp_le_exp.mpr ((neg_le_neg bound).trans
    ((neg_le_neg (abs_re_le_norm _)).trans (neg_abs_le _))),
    Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans bound)⟩

private theorem vertical (a b α : ℝ) (hab : a < b) (hα : 0 ≤ α) :

      ∀ (f : ℂ → ℂ) (M : ℝ), 0 ≤ M →
        DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo a b) →
        (∃ c : ℝ, c < Real.pi / (b - a) ∧ ∃ B : ℝ, ∀ z : ℂ, a < z.re → z.re < b →
            ‖f z‖ ≤ Real.exp (B * Real.exp (c * |z.im|))) →
        (∀ z : ℂ, z.re = a → ‖f z‖ ≤ M * (1 + |z.im|) ^ α) →
        (∀ z : ℂ, z.re = b → ‖f z‖ ≤ M * (1 + |z.im|) ^ α) →
        ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖f z‖ ≤ (2 * (1 + (b - a))) ^ α * M * (1 + |z.im|) ^ α := by
  intro f M hM hfd hgrowth hle_a hle_b z hza hzb
  set c₀ : ℂ := ((1 - a : ℝ) : ℂ) with hc₀
  set g : ℂ → ℂ := fun z => ((z + c₀) ^ (α : ℂ))⁻¹ with hg
  set F : ℂ → ℂ := fun z => g z * f z with hF
  have hnorm_pow : ∀ w : ℂ, ‖(w + c₀) ^ (α : ℂ)‖ = ‖w + c₀‖ ^ α := fun w => norm_cpow_real _ _
  have hg_norm : ∀ w : ℂ, ‖g w‖ = (‖w + c₀‖ ^ α)⁻¹ := fun w => by
    simp only [hg, norm_inv, hnorm_pow]
  have hg_dc : DiffContOnCl ℂ g (Complex.re ⁻¹' Set.Ioo a b) := diffContOnCl_inv_shift_cpow hab α
  have hF_dc : DiffContOnCl ℂ F (Complex.re ⁻¹' Set.Ioo a b) := hg_dc.smul hfd
  have hg_le_one : ∀ w : ℂ, a ≤ w.re → ‖g w‖ ≤ 1 := by
    intro w hwa
    have hre : 1 ≤ (w + c₀).re := by
      simp only [hc₀, add_re, ofReal_re]
      linarith
    rw [hg_norm]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (hre.trans (Complex.re_le_norm _)) hα)
  have hbdry : ∀ w : ℂ, a ≤ w.re → ‖f w‖ ≤ M * (1 + |w.im|) ^ α → ‖F w‖ ≤ (2 : ℝ) ^ α * M := by
    intro w hwa hfw
    rw [hF, norm_mul, hg_norm]
    exact inv_norm_shift_rpow_mul_le hα hM w hwa hfw
  have hFa : ∀ w : ℂ, w.re = a → ‖F w‖ ≤ (2 : ℝ) ^ α * M :=
    fun w hw => hbdry w hw.symm.le (hle_a w hw)
  have hFb : ∀ w : ℂ, w.re = b → ‖F w‖ ≤ (2 : ℝ) ^ α * M :=
    fun w hw => hbdry w (by rw [hw]; exact hab.le) (hle_b w hw)
  have hFgrowth : ∃ c < Real.pi / (b - a), ∃ B : ℝ,
      F =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo a b)]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    obtain ⟨c, hc, B, hB⟩ := hgrowth
    refine ⟨c, hc, B, Asymptotics.IsBigO.of_bound 1 ?_⟩
    refine eventually_inf_principal.2 (Eventually.of_forall fun w hw => ?_)
    simp only [mem_preimage, mem_Ioo] at hw
    rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hF, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg_le_one w hw.1.le)).trans (hB w hw.1 hw.2)
  have hPL : ‖F z‖ ≤ (2 : ℝ) ^ α * M :=
    PhragmenLindelof.vertical_strip hF_dc hFgrowth hFa hFb hza hzb
  rw [hF, norm_mul, hg_norm] at hPL
  exact le_of_inv_norm_shift_rpow_mul_le hα z hza hzb (norm_nonneg _) hPL



variable {K}

private theorem leftEdge {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hfζ : ∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s) :
    ∀ s : ℂ, s.re = -1 / 2 →
      ‖f s‖ ≤ (absDiscr K * Real.exp ((Module.finrank ℚ K : ℝ) * A)) * (1 + |s.im|) ^ Module.finrank ℚ K := by
  obtain ⟨Λ, hΛd, hFE, hΛeq, -, -⟩ := _root_.NumberField.exists_completedDedekindZeta_package_core K
  obtain ⟨r₁, hr₁⟩ : ∃ r : ℕ, NumberField.InfinitePlace.nrRealPlaces K = r := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r : ℕ, NumberField.InfinitePlace.nrComplexPlaces K = r := ⟨_, rfl⟩
  have hN : Module.finrank ℚ K = r₁ + 2 * r₂ := by
    rw [← NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K, hr₁, hr₂]
  intro s hs
  have hs0 : s ≠ 0 := ne_zero_of_re s hs
  have hs1 : s ≠ 1 := ne_one_of_re s hs
  have hsmem : s ∈ ({(0 : ℂ), 1}ᶜ : Set ℂ) := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hs0, hs1⟩
  have hfeq : f s = Λ s * invGammaFactor K s := f_eq hf hfζ Λ hΛd hΛeq hsmem
  have hΛs : Λ s = Λ (1 - s) := (hFE s hs0 hs1).symm
  have h1s : 1 < (1 - s).re := by rw [sub_re, one_re, hs]; norm_num
  have h1s' : 3 / 2 ≤ (1 - s).re := by rw [sub_re, one_re, hs]; norm_num
  have hΛ1s : Λ (1 - s) = (absDiscr K : ℂ) ^ ((1 - s) / 2) * Gammaℝ (1 - s) ^ r₁ *
      Gammaℂ (1 - s) ^ r₂ * dedekindZeta K (1 - s) := by
    rw [hΛeq (1 - s) h1s, intCast_abs_discr_eq_ofReal_absDiscr, hr₁, hr₂]
  have hinv : invGammaFactor K s =
      ((absDiscr K : ℂ) ^ (s / 2))⁻¹ * (Gammaℝ s)⁻¹ ^ r₁ * (Gammaℂ s)⁻¹ ^ r₂ := by
    unfold invGammaFactor; rw [hr₁, hr₂]
  have hζ := (right K (1 - s) h1s').2
  set dA : ℝ := ‖(absDiscr K : ℂ) ^ ((1 - s) / 2)‖ with hdA
  set dB : ℝ := ‖((absDiscr K : ℂ) ^ (s / 2))⁻¹‖ with hdB
  set gA : ℝ := ‖Gammaℝ (1 - s)‖ with hgA
  set gB : ℝ := ‖(Gammaℝ s)⁻¹‖ with hgB
  set cA : ℝ := ‖Gammaℂ (1 - s)‖ with hcA
  set cB : ℝ := ‖(Gammaℂ s)⁻¹‖ with hcB
  set z : ℝ := ‖dedekindZeta K (1 - s)‖ with hz
  have hnorm : ‖f s‖ = (dA * dB) * (gA * gB) ^ r₁ * (cA * cB) ^ r₂ * z := by
    rw [hfeq, hΛs, hΛ1s, hinv]
    simp only [norm_mul, norm_pow]
    rw [mul_pow, mul_pow]
    ring
  rw [hnorm, norm_absDiscr_cpow_one_sub_mul_norm_inv K s hs, hN]
  calc absDiscr K * (gA * gB) ^ r₁ * (cA * cB) ^ r₂ * z
      ≤ absDiscr K * (1 + |s.im|) ^ r₁ * ((1 + |s.im|) ^ 2) ^ r₂ * Real.exp ((Module.finrank ℚ K : ℝ) * A) := by
        have h3 : (gA * gB) ^ r₁ ≤ (1 + |s.im|) ^ r₁ :=
          pow_le_pow_left₀ (by positivity) (norm_Gammaℝ_one_sub_mul_norm_inv_le s hs) r₁
        have h4 : (cA * cB) ^ r₂ ≤ ((1 + |s.im|) ^ 2) ^ r₂ :=
          pow_le_pow_left₀ (by positivity) (norm_Gammaℂ_one_sub_mul_norm_inv_le s hs) r₂
        have hDK := (absDiscr_pos K).le
        have hMK := (Real.exp_pos ((Module.finrank ℚ K : ℝ) * A)).le
        gcongr
    _ = absDiscr K * Real.exp ((Module.finrank ℚ K : ℝ) * A) * (1 + |s.im|) ^ (r₁ + 2 * r₂) := by
        rw [← pow_mul, pow_add]; ring
    _ = _ := by rw [hN]

theorem stripBound {R f : ℂ → ℂ} (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hfζ : ∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s)
    (hR : Differentiable ℂ R)
    (hRζ : ∀ s : ℂ, 1 < s.re → R s = (s - 1) * dedekindZeta K s)
    (s : ℂ) (hs1 : -1/2 ≤ s.re) (hs2 : s.re ≤ 3/2) :
    ‖R s / (s - 2)‖ ≤ 6 ^ Module.finrank ℚ K *
      (absDiscr K * Real.exp ((Module.finrank ℚ K : ℝ) * A) + Real.exp ((Module.finrank ℚ K : ℝ) * A))
      * (1 + |s.im|) ^ Module.finrank ℚ K := by
  set N : ℕ := Module.finrank ℚ K
  set CL := absDiscr K * Real.exp ((Module.finrank ℚ K : ℝ) * A)
  have hL := leftEdge hf hfζ
  have hfR := sub_one_mul_eq_of_continuation hf hfζ hR hRζ
  obtain ⟨B, C2, hBC⟩ :=
    _root_.NumberField.exists_norm_sub_one_mul_dedekindZeta_continuation_le_mul_exp_mul_im_sq
      K R hR hRζ (-1 / 2) (3 / 2)
  have hPL := vertical
      (-1 / 2) (3 / 2) (N : ℝ) (by norm_num) (Nat.cast_nonneg _)
  set M : ℝ := max CL 0 + Real.exp ((Module.finrank ℚ K : ℝ) * A)
  have hM0 : 0 ≤ M := add_nonneg (le_max_right _ _) (Real.exp_pos ((Module.finrank ℚ K : ℝ) * A)).le
  set g : ℂ → ℂ := fun z => R z / (z - 2)
  have hgf : ∀ z : ℂ, z.re ≤ 3 / 2 → z ≠ 1 → ‖g z‖ ≤ ‖f z‖ := fun z hz hz1 =>
    norm_div_sub_two_le hz (hfR z hz1)
  have hgrowth : ∃ c : ℝ, c < Real.pi / (3 / 2 - -1 / 2) ∧ ∃ B' : ℝ, ∀ z : ℂ,
      -1 / 2 < z.re → z.re < 3 / 2 → ‖g z‖ ≤ Real.exp (B' * Real.exp (c * |z.im|)) :=
    exists_growth_div_sub_two hBC
  have hleft : ∀ z : ℂ, z.re = -1 / 2 → ‖g z‖ ≤ M * (1 + |z.im|) ^ (N : ℝ) := by
    intro z hz
    have hz1 : z ≠ 1 := ne_one_of_re z hz
    rw [Real.rpow_natCast]
    calc ‖g z‖ ≤ ‖f z‖ := hgf z (by rw [hz]; norm_num) hz1
      _ ≤ CL * (1 + |z.im|) ^ N := hL z hz
      _ ≤ max CL 0 * (1 + |z.im|) ^ N :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ M * (1 + |z.im|) ^ N :=
          mul_le_mul_of_nonneg_right (by linarith [(Real.exp_pos ((Module.finrank ℚ K : ℝ) * A)).le]) (by positivity)
  have hright : ∀ z : ℂ, z.re = 3 / 2 → ‖g z‖ ≤ M * (1 + |z.im|) ^ (N : ℝ) := by
    intro z hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; norm_num at hz
    have hfz : ‖f z‖ ≤ Real.exp ((Module.finrank ℚ K : ℝ) * A) := by
      rw [hfζ z (by rw [hz]; norm_num)]; exact (right K z hz.ge).2
    exact ((hgf z hz.le hz1).trans (by linarith [le_max_right CL 0])).trans
      (le_mul_of_one_le_right hM0
        (Real.one_le_rpow (by linarith [abs_nonneg z.im]) (Nat.cast_nonneg _)))
  have hgs := hPL g M hM0 (diffContOnCl_div_sub_two hR) hgrowth hleft hright s hs1 hs2
  have cl : 0 ≤ CL := mul_nonneg (absDiscr_pos K).le (Real.exp_pos _).le
  unfold M at hgs
  rw [max_eq_left cl, show (2 * (1 + (3/2 - -1/2)) : ℝ) = 6 by norm_num,
    Real.rpow_natCast, Real.rpow_natCast] at hgs
  exact hgs

end BitProbeGrowth
