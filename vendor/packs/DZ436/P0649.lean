-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0638
public import DZ436.P0442
public import DZ436.P0447
public import DZ436.P0503
public import DZ436.P0385
public import DZ436.P0422
public import DZ436.P0460
public import DZ436.P0472
public import DZ436.P0642
public import DZ436.P0461
public import DZ436.P0434
public import DZ436.P0600
public import DZ436.P0430
public import DZ436.P0535
public import DZ436.P0637

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Corrections.BadPrimeEstimates
section






open scoped NumberField Classical

noncomputable section
namespace DedekindZetaZeroFree.CorrectionFactors
set_option autoImplicit false

open LocalFiniteSums
open Filter Set Metric

private theorem normal_holomorphic {ι : Type*} (g : ι → Coordinates → ℂ)
    (hg : ∀ i, Differentiable ℂ (g i)) (U : Set Coordinates) (hU : IsOpen U)
    (hM : ∀ K : Set Coordinates, K ⊆ U → IsCompact K →
      ∃ M : ι → ℝ, Summable M ∧ ∀ i x, x ∈ K → ‖g i x‖ ≤ M i) :
    DifferentiableOn ℂ (fun x => ∑' i, g i x) U := by
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  obtain ⟨M, hMs, hMb⟩ := hM (closedBall x r) hsub (isCompact_closedBall x r)
  have hhalf : 0 < r / 2 := by positivity
  have hinside {y : Coordinates} (hy : y ∈ ball x (r / 2)) : y ∈ closedBall x r := by
    exact ball_subset_closedBall (ball_subset_ball (by linarith) hy)
  have hderiv : ∀ i y, y ∈ ball x (r / 2) → ‖fderiv ℂ (g i) y‖ ≤ (4 / r) * M i := by
    intro i y hy
    have hball : ball y (r / 2) ⊆ closedBall x r := by
      intro z hz
      apply mem_closedBall.mpr
      have := dist_triangle z y x
      have hz' := mem_ball.mp hz
      have hy' := mem_ball.mp hy
      linarith
    have hnorm := Complex.norm_fderiv_le_div_of_mapsTo_ball
      ((hg i).differentiableOn : DifferentiableOn ℂ (g i) (ball y (r / 2)))
      (R₂ := 2 * M i) (by
        intro z hz
        apply mem_closedBall.mpr
        calc
          dist (g i z) (g i y) ≤ ‖g i z‖ + ‖g i y‖ := by simpa only [dist_eq_norm_sub] using norm_sub_le (g i z) (g i y)
          _ ≤ 2 * M i := by linarith [hMb i z (hball hz), hMb i y (hinside hy)]) hhalf
    convert hnorm using 1 <;> field_simp <;> ring
  have hs := hasFDerivAt_tsum_of_isPreconnected (hMs.mul_left (4 / r)) isOpen_ball
    (convex_ball x (r / 2)).isPreconnected
    (fun i y _ => (hg i y).hasFDerivAt) hderiv
    (mem_ball_self hhalf)
    (Summable.of_norm_bounded hMs (fun i => hMb i x (mem_closedBall_self hr.le)))
    (mem_ball_self hhalf)
  exact hs.differentiableAt.differentiableWithinAt

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private lemma Q_pos (p : ExteriorPrime A) : 0 < Q p := A.exteriorNorm_pos (primeIdeal p)

private lemma two_le_Q (p : ExteriorPrime A) : 2 ≤ Q p :=
  idealNorm_prime_ge_two (primeIdeal p).val (by simpa [primeIdeal] using p.val.prime)

private lemma norm_qPower (p : ExteriorPrime A) (s : ℂ) :
    ‖qPower p s‖ = (Q p) ^ s.re := by
  rw [qPower, Complex.norm_exp, Real.rpow_def_of_pos (Q_pos p)]
  congr 1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

private lemma norm_vartheta (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) : ‖vartheta C p‖ = 1 := by
  rw [vartheta]
  exact Circle.norm_coe _

private lemma norm_gammaTwo (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) : ‖gammaTwo C p‖ ≤ 1 := by
  rw [gammaTwo]
  exact NormalizedProbe.PrincipalData.norm_idealGauss_le_one A σ hS (primeIdeal p)
    (generator C p) (generator_generates C p) 2

private lemma region_lower (x : Coordinates) (hx : x ∈ Omega) :
    (99799 / 100000 : ℝ) < x.1.re ∧ (299 / 100000 : ℝ) < x.2.1.re ∧
      (15999 / 100000 : ℝ) < x.2.2.re := by
  rcases hx with h | h <;> rcases h with ⟨ha, hb, hc⟩ <;>
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma norm_series_le (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (j : Fin 6) (θ : {θ : ℂ // ‖θ‖ = 1})
    (e : Fin 2) (l k m : ℕ) (x : Coordinates) :
    ‖seriesTerm C p j θ e l k m x.1 x.2.1 x.2.2‖ ≤
      ‖Ctk C p (e.val + 3 * l) k (j.val + 6 * m)‖ *
        (Q p) ^ (-(e.val : ℝ) * (1 / 2 + x.1.re) -
          (l : ℝ) * (1 + 3 * x.1.re) - (k : ℝ) * x.2.1.re -
          6 * (m : ℝ) * x.2.2.re) := by
  unfold seriesTerm
  simp only [norm_mul, norm_pow, norm_vartheta, one_pow, mul_one,
    norm_zpow, θ.property, one_zpow, norm_qPower]
  have he : ‖gammaTwo C p‖ ^ e.val ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_gammaTwo C p)
  have hexp : (-(e.val : ℂ) * (1 / 2 + x.1) - (l : ℂ) * (1 + 3 * x.1) -
      (k : ℂ) * x.2.1 - 6 * (m : ℂ) * x.2.2).re =
      -(e.val : ℝ) * (1 / 2 + x.1.re) - (l : ℝ) * (1 + 3 * x.1.re) -
      (k : ℝ) * x.2.1.re - 6 * (m : ℝ) * x.2.2.re := by simp
  rw [hexp]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) he) (Real.rpow_nonneg (Q_pos p).le _)

private lemma shell_bound (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t k J : ℕ) (ht : 0 < t) (hk : k ≤ 1) :
    ‖Ctk C p t k J‖ ≤ (Q p) ^ ((t : ℝ) + (k : ℝ) / 2) := by
  interval_cases k
  · simpa only [Nat.cast_zero, zero_div, add_zero, Real.rpow_natCast] using
      norm_Ctk_zero_le C p t J ht
  · simpa using norm_Ctk_one_le C p t J ht

private lemma shell_exponent (e : Fin 2) (l k m : ℕ) (ht : 0 < e.val + 3 * l)
    (hk : k ≤ 1) (x : Coordinates) (hx : x ∈ Omega) :
    ((e.val + 3 * l : ℕ) : ℝ) + (k : ℝ) / 2 - (e.val : ℝ) * (1 / 2 + x.1.re) -
      (l : ℝ) * (1 + 3 * x.1.re) - (k : ℝ) * x.2.1.re - 6 * (m : ℝ) * x.2.2.re ≤
      -(1 / 4000 : ℝ) - (l : ℝ) / 4 - (m : ℝ) / 4 := by
  obtain ⟨ha, hb, hc⟩ := region_lower x hx
  have hl : 0 ≤ (l : ℝ) := Nat.cast_nonneg _
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have he := e.isLt
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  interval_cases k <;> interval_cases e.val <;> simp only [Nat.cast_zero, Nat.cast_one] at *
  all_goals
    by_cases h : l = 0
    · subst l
      simp only [Nat.cast_zero] at *
      nlinarith
    · have h : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      nlinarith

 def ratio : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))

private lemma ratio_pos : 0 < ratio := Real.rpow_pos_of_pos (by norm_num) _

private lemma ratio_lt_one : ratio < 1 := by
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

 def weight (i : Fin 2 × ℕ × ℕ × ℕ) : ℝ :=
  4 * ratio ^ i.2.1 * (1 / 2 : ℝ) ^ i.2.2.1 * ratio ^ i.2.2.2

private lemma weight_nonneg (i : Fin 2 × ℕ × ℕ × ℕ) : 0 ≤ weight i := by
  have := ratio_pos
  unfold weight
  positivity

private lemma weight_summable : Summable weight := by
  have := ratio_pos
  have hr : Summable (fun n : ℕ => ratio ^ n) :=
    summable_geometric_of_lt_one ratio_pos.le ratio_lt_one
  have hh : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hkm := hh.mul_of_nonneg hr (fun n => by positivity) (fun n => by positivity)
  have hlkm := hr.mul_of_nonneg hkm (fun n => by positivity) (fun n => by dsimp; positivity)
  have h := (Summable.of_finite : Summable (fun _ : Fin 2 => (4 : ℝ))).mul_of_nonneg hlkm
    (fun _ => by norm_num) (fun n => by dsimp; positivity)
  change Summable (fun i : Fin 2 × ℕ × ℕ × ℕ =>
    4 * ratio ^ i.2.1 * (1 / 2 : ℝ) ^ i.2.2.1 * ratio ^ i.2.2.2)
  simpa only [mul_assoc] using h

private lemma decay_split (p : ExteriorPrime A) (l m : ℕ) :
    (Q p) ^ (-(1 / 4000 : ℝ) - (l : ℝ) / 4 - (m : ℝ) / 4) ≤
      (Q p) ^ (-(1 / 4000 : ℝ)) * ratio ^ l * ratio ^ m := by
  have hq := Q_pos p
  have hpow (n : ℕ) : (Q p) ^ (-(n : ℝ) / 4) ≤ ratio ^ n := by
    calc
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) / 4) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (two_le_Q p) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      _ = ratio ^ n := by
        rw [ratio, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
  simp only [sub_eq_add_neg, Real.rpow_add hq, neg_div]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by simpa only [neg_div] using hpow l) (Real.rpow_nonneg hq.le _))
    (by simpa only [neg_div] using hpow m) (Real.rpow_nonneg hq.le _) (by have := ratio_pos; positivity)

private lemma positive_term_bound (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (j : Fin 6) (θ : {θ : ℂ // ‖θ‖ = 1})
    (e : Fin 2) (l k m : ℕ) (ht : 0 < e.val + 3 * l)
    (x : Coordinates) (hx : x ∈ Omega) :
    ‖seriesTerm C p j θ e l k m x.1 x.2.1 x.2.2‖ ≤
      (Q p) ^ (-(1 / 4000 : ℝ)) * (weight (e, l, k, m) / 2) := by
  have hr := ratio_pos
  by_cases hk : k ≤ 1
  · have h := (norm_series_le C p j θ e l k m x).trans
      (mul_le_mul_of_nonneg_right (shell_bound C p _ _ _ ht hk)
        (Real.rpow_nonneg (Q_pos p).le _))
    rw [← Real.rpow_add (Q_pos p)] at h
    have h' := Real.rpow_le_rpow_of_exponent_le (x := Q p) (by linarith [two_le_Q p])
      (shell_exponent e l k m ht hk x hx)
    have hex : ((e.val + 3 * l : ℕ) : ℝ) + (k : ℝ) / 2 +
        (-(e.val : ℝ) * (1 / 2 + x.1.re) - (l : ℝ) * (1 + 3 * x.1.re) -
          (k : ℝ) * x.2.1.re - 6 * (m : ℝ) * x.2.2.re) =
        ((e.val + 3 * l : ℕ) : ℝ) + (k : ℝ) / 2 - (e.val : ℝ) * (1 / 2 + x.1.re) -
          (l : ℝ) * (1 + 3 * x.1.re) - (k : ℝ) * x.2.1.re - 6 * (m : ℝ) * x.2.2.re := by ring
    rw [hex] at h
    have h'' := h.trans (h'.trans (decay_split p l m))
    interval_cases k <;> unfold weight <;> simp only [pow_zero, pow_one] <;>
      nlinarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg (Q_pos p).le (-(1 / 4000 : ℝ)))
        (pow_nonneg hr.le l)) (pow_nonneg hr.le m)]
  · have hk : 2 ≤ k := by omega
    simp only [seriesTerm, Ctk_eq_zero_of_two_le C p _ _ _ ht hk, mul_zero, zero_mul,
      norm_zero]
    exact mul_nonneg (Real.rpow_nonneg (Q_pos p).le _) (div_nonneg (weight_nonneg _) (by norm_num))

private lemma norm_V_bound (p : ExteriorPrime A) (x : Coordinates) (hx : x ∈ Omega) :
    ‖V p x.2.2‖ ≤ ratio := by
  rw [V, norm_qPower]
  have h := (region_lower x hx).2.2
  have he : (-6 * x.2.2).re ≤ -(1 / 4 : ℝ) := by simp; linarith
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith [two_le_Q p]) he).trans
    (Real.rpow_le_rpow_of_nonpos (by norm_num) (two_le_Q p) (by norm_num))

private lemma zero_term (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (j : Fin 6) (hj : j.val ≠ 0)
    (θ : {θ : ℂ // ‖θ‖ = 1}) (k m : ℕ) (x : Coordinates) :
    seriesTerm C p j θ 0 0 k m x.1 x.2.1 x.2.2 =
      if k = 0 then V p x.2.2 ^ m else 0 := by
  by_cases hk : k = 0
  · subst k
    simp only [seriesTerm, Fin.val_zero, pow_zero, Nat.mul_zero, Nat.add_zero,
      Int.ofNat_zero, sub_zero, zero_sub, zpow_zero, one_mul, Ctk_zero_zero, zero_mul,
      sub_self, sub_zero, if_true]
    rw [V, qPower, qPower, ← Complex.exp_nat_mul]
    norm_num only [mul_zero, neg_zero, zpow_zero, one_mul, mul_one, Nat.cast_zero,
      zero_mul, sub_zero, zero_sub]
    congr 1
    push_cast
    ring
  · have hJ : j.val + 6 * m ≠ 0 := by omega
    unfold seriesTerm
    rw [show (0 : Fin 2).val + 3 * 0 = 0 by rfl,
      Ctk_zero_pos C p k _ (Nat.pos_of_ne_zero hk), if_neg hJ]
    simp only [mul_zero, zero_mul, if_neg hk]

private lemma term_bound (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (j : Fin 6) (hj : j.val ≠ 0)
    (θ : {θ : ℂ // ‖θ‖ = 1}) (i : Fin 2 × ℕ × ℕ × ℕ)
    (x : Coordinates) (hx : x ∈ Omega) :
    ‖seriesTerm C p j θ i.1 i.2.1 i.2.2.1 i.2.2.2 x.1 x.2.1 x.2.2‖ ≤ weight i / 2 := by
  have hr := ratio_pos
  by_cases ht : 0 < i.1.val + 3 * i.2.1
  · apply (positive_term_bound C p j θ _ _ _ _ ht x hx).trans
    exact mul_le_of_le_one_left (div_nonneg (weight_nonneg _) (by norm_num))
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [two_le_Q p]) (by norm_num))
  · have he : i.1 = 0 := Fin.ext (by simp; omega)
    have hl : i.2.1 = 0 := by omega
    rw [he, hl, zero_term C p j hj θ]
    split_ifs with hk
    · rw [norm_pow]
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_V_bound p x hx) i.2.2.2
      simp only [weight, he, hl, hk, pow_zero, mul_one]
      nlinarith [pow_nonneg hr.le i.2.2.2]
    · simp only [norm_zero]
      exact div_nonneg (weight_nonneg _) (by norm_num)

theorem bad_factor_normal_majorants (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (j : Fin 6) (hj : j.val ≠ 0)
    (θ : {θ : ℂ // ‖θ‖ = 1}) :
    ∀ K : Set Coordinates, K ⊆ Omega → IsCompact K →
      ∃ M : (Fin 2 × ℕ × ℕ × ℕ) → ℝ, Summable M ∧
        ∀ (i : Fin 2 × ℕ × ℕ × ℕ) (x : Coordinates), x ∈ K →
          ‖(1 - V p x.2.2) *
            seriesTerm C p j θ i.1 i.2.1 i.2.2.1 i.2.2.2 x.1 x.2.1 x.2.2‖ ≤
            M i := by
  intro K hKO _
  refine ⟨weight, weight_summable, ?_⟩
  intro i x hx
  have hV : ‖1 - V p x.2.2‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖V p x.2.2‖ := norm_sub_le _ _
      _ ≤ 2 := by have h := (norm_V_bound p x (hKO hx)).trans ratio_lt_one.le; simp only [norm_one]; linarith
  rw [norm_mul]
  have ht := term_bound C p j hj θ i x (hKO hx)
  nlinarith [norm_nonneg (seriesTerm C p j θ i.1 i.2.1 i.2.2.1 i.2.2.2 x.1 x.2.1 x.2.2)]

theorem bad_factor_holomorphic (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (j : Fin 6) (hj : j.val ≠ 0)
    (θ : {θ : ℂ // ‖θ‖ = 1}) :
    DifferentiableOn ℂ
      (fun x : Coordinates => badFactor C p j θ x.1 x.2.1 x.2.2) Omega := by
  have hg : ∀ i : Fin 2 × ℕ × ℕ × ℕ, Differentiable ℂ
      (fun x : Coordinates => (1 - V p x.2.2) *
        seriesTerm C p j θ i.1 i.2.1 i.2.2.1 i.2.2.2 x.1 x.2.1 x.2.2) := by
    intro i
    unfold V seriesTerm qPower
    fun_prop
  have h := normal_holomorphic _ hg Omega isOpen_Omega
    (bad_factor_normal_majorants C p j hj θ)
  simpa only [badFactor, f, tsum_mul_left] using h

 def baseline (p : ExteriorPrime A) (x : Coordinates)
    (i : Fin 2 × ℕ × ℕ × ℕ) : ℂ :=
  if i.1 = 0 ∧ i.2.1 = 0 ∧ i.2.2.1 = 0 then V p x.2.2 ^ i.2.2.2 else 0

private lemma remainder_bound (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (j : Fin 6) (hj : j.val ≠ 0)
    (θ : {θ : ℂ // ‖θ‖ = 1}) (x : Coordinates) (hx : x ∈ Omega)
    (i : Fin 2 × ℕ × ℕ × ℕ) :
    ‖seriesTerm C p j θ i.1 i.2.1 i.2.2.1 i.2.2.2 x.1 x.2.1 x.2.2 - baseline p x i‖ ≤
      (Q p) ^ (-(1 / 4000 : ℝ)) * (weight i / 2) := by
  by_cases ht : 0 < i.1.val + 3 * i.2.1
  · have hb : baseline p x i = 0 := by
      unfold baseline
      split_ifs with h
      · have := congrArg Fin.val h.1
        simp only [Fin.val_zero] at this
        omega
      · rfl
    rw [hb, sub_zero]
    exact positive_term_bound C p j θ _ _ _ _ ht x hx
  · have he : i.1 = 0 := Fin.ext (by simp; omega)
    have hl : i.2.1 = 0 := by omega
    rw [he, hl, zero_term C p j hj θ]
    simp only [baseline, he, hl, true_and]
    split_ifs <;> simp only [sub_self, norm_zero] <;>
      exact mul_nonneg (Real.rpow_nonneg (Q_pos p).le _) (div_nonneg (weight_nonneg _) (by norm_num))

private lemma baseline_norm_bound (p : ExteriorPrime A) (x : Coordinates) (hx : x ∈ Omega)
    (i : Fin 2 × ℕ × ℕ × ℕ) : ‖baseline p x i‖ ≤ weight i / 2 := by
  have hr := ratio_pos
  unfold baseline
  split_ifs with h
  · rcases h with ⟨he, hl, hk⟩
    rw [norm_pow]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_V_bound p x hx) i.2.2.2
    simp only [weight, he, hl, hk, pow_zero, mul_one]
    nlinarith [pow_nonneg hr.le i.2.2.2]
  · simp only [norm_zero]
    exact div_nonneg (weight_nonneg _) (by norm_num)

private lemma baseline_sum (p : ExteriorPrime A) (x : Coordinates) (hx : x ∈ Omega) :
    (1 - V p x.2.2) * (∑' i, baseline p x i) = 1 := by
  have hs : Summable (baseline p x) := Summable.of_norm_bounded
    (weight_summable.div_const 2) (baseline_norm_bound p x hx)
  rw [hs.tsum_prod]
  have hs0 := hs.prod_factor (0 : Fin 2)
  have hs00 := hs0.prod_factor (0 : ℕ)
  simp only [baseline]
  rw [tsum_eq_single (0 : Fin 2)]
  · simp only [ite_true]
    rw [show (∑' c : ℕ × ℕ × ℕ, if True ∧ c.1 = 0 ∧ c.2.1 = 0 then V p x.2.2 ^ c.2.2 else 0) =
      ∑' l : ℕ, ∑' c : ℕ × ℕ, baseline p x (0, l, c) by
        simpa only [baseline, Fin.val_zero] using hs0.tsum_prod]
    simp only [baseline, true_and]
    rw [tsum_eq_single (0 : ℕ)]
    · simp only [ite_true]
      rw [show (∑' c : ℕ × ℕ, if True ∧ c.1 = 0 then V p x.2.2 ^ c.2 else 0) =
        ∑' k : ℕ, ∑' m : ℕ, baseline p x (0, 0, k, m) by
          simpa only [baseline, true_and] using hs00.tsum_prod]
      simp only [baseline, true_and]
      rw [tsum_eq_single (0 : ℕ)]
      · simp only [ite_true]
        exact (summable_geometric_of_norm_lt_one ((norm_V_bound p x hx).trans_lt ratio_lt_one)).one_sub_mul_tsum_pow
      · intro k hk
        simp [hk]
    · intro l hl
      simp [hl]
  · intro e he
    simp [he]

theorem bad_factor_uniform_estimate (C : A.GeneralArithmeticContext σ η hS) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (p : ExteriorPrime A) (j : Fin 6), j.val ≠ 0 →
        ∀ (θ : {θ : ℂ // ‖θ‖ = 1}) (x : Coordinates), x ∈ Omega →
          ‖badFactor C p j θ x.1 x.2.1 x.2.2 - 1‖ ≤
            B * Real.rpow (Q p) (-(1 / 4000 : ℝ)) := by
  refine ⟨1 + ∑' i, weight i, ?_, ?_⟩
  · have h : 0 ≤ ∑' i, weight i := tsum_nonneg weight_nonneg
    linarith
  intro p j hj θ x hx
  let g : (Fin 2 × ℕ × ℕ × ℕ) → ℂ := fun i =>
    seriesTerm C p j θ i.1 i.2.1 i.2.2.1 i.2.2.2 x.1 x.2.1 x.2.2
  let r : (Fin 2 × ℕ × ℕ × ℕ) → ℂ := fun i => g i - baseline p x i
  let d : ℝ := (Q p) ^ (-(1 / 4000 : ℝ))
  have hd : 0 ≤ d := Real.rpow_nonneg (Q_pos p).le _
  have hs : Summable g := Summable.of_norm_bounded
    (weight_summable.div_const 2) (term_bound C p j hj θ · x hx)
  have hb : Summable (baseline p x) := Summable.of_norm_bounded
    (weight_summable.div_const 2) (baseline_norm_bound p x hx)
  have hr : Summable (fun i => ‖r i‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (remainder_bound C p j hj θ x hx) ((weight_summable.div_const 2).mul_left d)
  have hid : badFactor C p j θ x.1 x.2.1 x.2.2 - 1 =
      (1 - V p x.2.2) * (∑' i, r i) := by
    rw [show (∑' i, r i) = (∑' i, g i) - (∑' i, baseline p x i) from hs.tsum_sub hb,
      mul_sub, baseline_sum p x hx]
    rfl
  have hV : ‖1 - V p x.2.2‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖V p x.2.2‖ := norm_sub_le _ _
      _ ≤ 2 := by have h := (norm_V_bound p x hx).trans ratio_lt_one.le; simp only [norm_one]; linarith
  have ht : ‖∑' i, r i‖ ≤ d * ((∑' i, weight i) / 2) := by
    calc
      _ ≤ ∑' i, ‖r i‖ := norm_tsum_le_tsum_norm hr
      _ ≤ ∑' i, d * (weight i / 2) :=
        hr.tsum_le_tsum (remainder_bound C p j hj θ x hx) ((weight_summable.div_const 2).mul_left d)
      _ = d * ((∑' i, weight i) / 2) := by rw [tsum_mul_left, tsum_div_const]
  rw [hid, norm_mul]
  have hw : 0 ≤ ∑' i, weight i := tsum_nonneg weight_nonneg
  change ‖1 - V p x.2.2‖ * ‖∑' i, r i‖ ≤ (1 + ∑' i, weight i) * d
  nlinarith [norm_nonneg (∑' i, r i)]

end DedekindZetaZeroFree.CorrectionFactors

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Corrections.GoodPrimeEstimates
section






open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section
namespace DedekindZetaZeroFree.CorrectionFactors
set_option autoImplicit false

open LocalFiniteSums

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private lemma correction_Q_gt_one (p : ExteriorPrime A) : 1 < Q p := by
  change 1 < (Ideal.absNorm p.val.asIdeal : ℝ)
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p.val

private lemma correction_Q_ge_two (p : ExteriorPrime A) : 2 ≤ Q p := by
  change 2 ≤ (Ideal.absNorm p.val.asIdeal : ℝ)
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p.val

private lemma correction_chi_le (p : ExteriorPrime A) (u : A.R) :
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

private lemma correction_eta_le (p : ExteriorPrime A) : ‖η p.val.asIdeal‖ ≤ 1 := by
  by_cases h : η p.val.asIdeal = 0
  · simp [h]
  · exact (RayClassBridge.rayClassCharacter_norm_of_ne_zero F
      (primitive12_totallyComplex F A.zeta12 A.primitive_zeta12)
      A.modulus A.modulus_ne_zero η p.val.asIdeal h).le

private lemma correction_qPower_norm (p : ExteriorPrime A) (s : ℂ) :
    ‖qPower p s‖ = Real.exp (s.re * Real.log (Q p)) := by
  simp [qPower, Complex.norm_exp]

private lemma correction_norm_V (p : ExteriorPrime A) (z : ℂ) :
    ‖V p z‖ = Real.exp ((-6 * z.re) * Real.log (Q p)) := by
  simp [V, correction_qPower_norm]

private lemma correction_norm_W (p : ExteriorPrime A) (u : A.R) (w : ℂ) :
    ‖W (σ := σ) p u w‖ ≤ Real.exp (-w.re * Real.log (Q p)) := by
  simp only [W, norm_mul, correction_qPower_norm, Complex.neg_re]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (correction_chi_le p u)

private lemma correction_norm_D (p : ExteriorPrime A) (u : A.R) (ξ : ℂ) :
    ‖D (σ := σ) (η := η) p u ξ‖ ≤ Real.exp (-ξ.re * Real.log (Q p)) := by
  simp only [D, norm_mul, norm_star, correction_qPower_norm, Complex.neg_re]
  exact mul_le_of_le_one_left (Real.exp_pos _).le
    (mul_le_one₀ (correction_eta_le p) (norm_nonneg _) (correction_chi_le p u))

private lemma correction_norm_E (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (ξ z : ℂ) :
    ‖E C p ξ z‖ = Real.exp ((4 - 6 * ξ.re - 6 * z.re) * Real.log (Q p)) := by
  have hθ : ‖vartheta C p‖ = 1 := Circle.norm_coe _
  simp only [E, norm_mul, norm_pow, hθ, one_pow, one_mul,
    correction_qPower_norm, correction_norm_V]
  rw [← Real.exp_add]
  congr 1
  simp
  ring

private lemma correction_region (x : Coordinates) (hx : x ∈ Omega) :
    1 / 1000 < 6 * x.2.2.re ∧ 1 / 1000 < x.2.1.re ∧
    1 / 1000 < x.1.re ∧ 1 / 1000 < 6 * x.1.re + 6 * x.2.2.re - 4 := by
  rcases hx with h | h <;> rcases h with ⟨hξ, hw, hz⟩ <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma correction_norms_lt_one (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (u : A.R) (x : Coordinates) (hx : x ∈ Omega) :
    ‖V p x.2.2‖ < 1 ∧ ‖W (σ := σ) p u x.2.1‖ < 1 ∧
    ‖D (σ := σ) (η := η) p u x.1‖ < 1 ∧ ‖E C p x.1 x.2.2‖ < 1 := by
  obtain ⟨hz, hw, hξ, he⟩ := correction_region x hx
  have hlog := Real.log_pos (correction_Q_gt_one p)
  have hexp : ∀ a : ℝ, a < 0 → Real.exp (a * Real.log (Q p)) < 1 := by
    intro a ha
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hlog)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [correction_norm_V]; exact hexp _ (by linarith)
  · exact (correction_norm_W p u _).trans_lt (hexp _ (by linarith))
  · exact (correction_norm_D p u _).trans_lt (hexp _ (by linarith))
  · rw [correction_norm_E]; exact hexp _ (by linarith)

private lemma correction_decay_exponents (x : Coordinates) (hx : x ∈ Omega) :
    -6 * x.2.2.re - x.2.1.re ≤ -(1 + 1 / 4000 : ℝ) ∧
    -x.1.re - 6 * x.2.2.re ≤ -(1 + 1 / 4000 : ℝ) ∧
    -x.1.re - x.2.1.re ≤ -(1 + 1 / 4000 : ℝ) ∧
    1 - x.1.re - x.2.1.re - 6 * x.2.2.re ≤ -(1 + 1 / 4000 : ℝ) ∧
    4 - 6 * x.1.re - 6 * x.2.2.re ≤ -(1 + 1 / 4000 : ℝ) := by
  rcases hx with h | h <;> rcases h with ⟨hξ, hw, hz⟩ <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma correction_monomial_bounds (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (u : A.R) (x : Coordinates) (hx : x ∈ Omega) :
    let t := (Q p) ^ (-(1 + 1 / 4000 : ℝ))
    ‖V p x.2.2‖ * ‖W (σ := σ) p u x.2.1‖ ≤ t ∧
    ‖D (σ := σ) (η := η) p u x.1‖ * ‖V p x.2.2‖ ≤ t ∧
    ‖D (σ := σ) (η := η) p u x.1‖ * ‖W (σ := σ) p u x.2.1‖ ≤ t ∧
    Q p * ‖D (σ := σ) (η := η) p u x.1‖ * ‖W (σ := σ) p u x.2.1‖ * ‖V p x.2.2‖ ≤ t ∧
    ‖E C p x.1 x.2.2‖ ≤ t := by
  obtain ⟨hvw, hdv, hdw, hdwv, he⟩ := correction_decay_exponents x hx
  have hQ := correction_Q_gt_one p
  have hQ0 := (lt_trans zero_lt_one hQ)
  have hlog := (Real.log_pos hQ).le
  have ht : (Q p) ^ (-(1 + 1 / 4000 : ℝ)) =
      Real.exp ((-(1 + 1 / 4000 : ℝ)) * Real.log (Q p)) := by
    rw [Real.rpow_def_of_pos hQ0]; congr 1; (try simp only [Real.log_exp]); ring
  have hm : ∀ a : ℝ, a ≤ -(1 + 1 / 4000 : ℝ) →
      Real.exp (a * Real.log (Q p)) ≤ (Q p) ^ (-(1 + 1 / 4000 : ℝ)) := by
    intro a ha; rw [ht]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hlog)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ Real.exp ((-6 * x.2.2.re) * Real.log (Q p)) *
          Real.exp (-x.2.1.re * Real.log (Q p)) := by
        rw [correction_norm_V]; gcongr; exact correction_norm_W p u _
      _ = Real.exp ((-6 * x.2.2.re - x.2.1.re) * Real.log (Q p)) := by
        rw [← Real.exp_add]; congr 1; (try simp only [Real.log_exp]); ring
      _ ≤ _ := hm _ hvw
  · calc
      _ ≤ Real.exp (-x.1.re * Real.log (Q p)) *
          Real.exp ((-6 * x.2.2.re) * Real.log (Q p)) := by
        rw [correction_norm_V]; gcongr; exact correction_norm_D p u _
      _ = Real.exp ((-x.1.re - 6 * x.2.2.re) * Real.log (Q p)) := by
        rw [← Real.exp_add]; congr 1; (try simp only [Real.log_exp]); ring
      _ ≤ _ := hm _ hdv
  · calc
      _ ≤ Real.exp (-x.1.re * Real.log (Q p)) *
          Real.exp (-x.2.1.re * Real.log (Q p)) := by
        gcongr
        · exact correction_norm_D p u _
        · exact correction_norm_W p u _
      _ = Real.exp ((-x.1.re - x.2.1.re) * Real.log (Q p)) := by
        rw [← Real.exp_add]; congr 1; (try simp only [Real.log_exp]); ring
      _ ≤ _ := hm _ hdw
  · calc
      _ ≤ Q p * Real.exp (-x.1.re * Real.log (Q p)) *
          Real.exp (-x.2.1.re * Real.log (Q p)) *
          Real.exp ((-6 * x.2.2.re) * Real.log (Q p)) := by
        rw [correction_norm_V]; gcongr
        · exact correction_norm_D p u _
        · exact correction_norm_W p u _
      _ = Real.exp ((1 - x.1.re - x.2.1.re - 6 * x.2.2.re) * Real.log (Q p)) := by
        rw [← Real.exp_log hQ0, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; (try simp only [Real.log_exp]); ring
      _ ≤ _ := hm _ hdwv
  · rw [correction_norm_E]; exact hm _ he

private lemma correction_denominator_gap (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (u : A.R) (x : Coordinates) (hx : x ∈ Omega) :
    let c := 1 - Real.exp (-(1 / 1000 : ℝ) * Real.log 2)
    c ≤ ‖1 - D (σ := σ) (η := η) p u x.1‖ ∧ c ≤ ‖1 - E C p x.1 x.2.2‖ := by
  obtain ⟨hz, hw, hξ, he⟩ := correction_region x hx
  have hlog : Real.log 2 ≤ Real.log (Q p) :=
    Real.log_le_log (by norm_num) (correction_Q_ge_two p)
  have hm : ∀ a : ℝ, a ≤ -(1 / 1000 : ℝ) →
      Real.exp (a * Real.log (Q p)) ≤ Real.exp (-(1 / 1000 : ℝ) * Real.log 2) := by
    intro a ha
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -(1 / 1000 : ℝ) * Real.log (Q p) :=
        mul_le_mul_of_nonneg_right ha (Real.log_pos (correction_Q_gt_one p)).le
      _ ≤ _ := mul_le_mul_of_nonpos_left hlog (by norm_num)
  have hd := (correction_norm_D (σ := σ) (η := η) p u x.1).trans
    (hm _ (by linarith))
  have he' : ‖E C p x.1 x.2.2‖ ≤ Real.exp (-(1 / 1000 : ℝ) * Real.log 2) := by
    rw [correction_norm_E]; exact hm _ (by linarith)
  have hsub : ∀ a : ℂ, 1 - ‖a‖ ≤ ‖1 - a‖ := by
    intro a; simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) a
  dsimp only
  constructor
  · linarith [hsub (D (σ := σ) (η := η) p u x.1)]
  · linarith [hsub (E C p x.1 x.2.2)]

private lemma correction_numerator_bound (q t : ℝ) (hq : 2 ≤ q) (ht : 0 ≤ t)
    (v w d e : ℂ) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hvw : ‖v‖ * ‖w‖ ≤ t) (hdv : ‖d‖ * ‖v‖ ≤ t)
    (hdw : ‖d‖ * ‖w‖ ≤ t) (hdwv : q * ‖d‖ * ‖w‖ * ‖v‖ ≤ t)
    (he : ‖e‖ ≤ t) :
    ‖-v * w + d * v + d * w - (q : ℂ) * d * w * v +
      ((q : ℂ) - 1) * d * w ^ 2 * v +
      e * ((1 - (q : ℂ)⁻¹) + (q : ℂ)⁻¹ * w - w ^ 2 + w ^ 2 * v - d)‖ ≤ 12 * t := by
  have hq0 : 0 ≤ q := by linarith
  have hqn : ‖(q : ℂ)‖ = q := by simp [Complex.norm_real, abs_of_nonneg hq0]
  have hqi : ‖(q : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, hqn]; exact inv_le_one_of_one_le₀ (by linarith)
  have hqm : ‖(q : ℂ) - 1‖ ≤ 2 * q := by
    have h := norm_sub_le (q : ℂ) 1
    rw [hqn, norm_one] at h; linarith
  have hw2 : ‖w ^ 2‖ ≤ 1 := by simpa using (pow_le_one₀ (norm_nonneg w) hw : ‖w‖ ^ 2 ≤ 1)
  have hw2v : ‖w ^ 2 * v‖ ≤ 1 := by
    rw [norm_mul]; exact mul_le_one₀ hw2 (norm_nonneg _) hv
  have hbr : ‖(1 - (q : ℂ)⁻¹) + (q : ℂ)⁻¹ * w - w ^ 2 + w ^ 2 * v - d‖ ≤ 6 := by
    calc
      _ ≤ (1 + ‖(q : ℂ)⁻¹‖) + ‖(q : ℂ)⁻¹‖ * ‖w‖ +
          ‖w ^ 2‖ + ‖w ^ 2 * v‖ + ‖d‖ := by
        calc
          _ ≤ ‖(1 - (q : ℂ)⁻¹) + (q : ℂ)⁻¹ * w - w ^ 2 + w ^ 2 * v‖ + ‖d‖ := norm_sub_le _ _
          _ ≤ (‖(1 - (q : ℂ)⁻¹) + (q : ℂ)⁻¹ * w - w ^ 2‖ + ‖w ^ 2 * v‖) + ‖d‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ((‖(1 - (q : ℂ)⁻¹) + (q : ℂ)⁻¹ * w‖ + ‖w ^ 2‖) + ‖w ^ 2 * v‖) + ‖d‖ := by gcongr; exact norm_sub_le _ _
          _ ≤ (((‖1 - (q : ℂ)⁻¹‖ + ‖(q : ℂ)⁻¹ * w‖) + ‖w ^ 2‖) + ‖w ^ 2 * v‖) + ‖d‖ := by gcongr; exact norm_add_le _ _
          _ ≤ _ := by simp only [norm_mul]; gcongr; simpa using norm_sub_le (1 : ℂ) (q : ℂ)⁻¹
      _ ≤ 6 := by
        have hp := mul_le_one₀ hqi (norm_nonneg _) hw
        linarith
  have h5 : ‖((q : ℂ) - 1) * d * w ^ 2 * v‖ ≤ 2 * t := by
    simp only [norm_mul, norm_pow]
    calc
      _ ≤ (2 * q) * ‖d‖ * ‖w‖ ^ 2 * ‖v‖ := by gcongr
      _ = 2 * (q * ‖d‖ * ‖w‖ * ‖v‖) * ‖w‖ := by ring
      _ ≤ 2 * t * 1 := by gcongr
      _ = _ := by ring
  have h6 : ‖e * ((1 - (q : ℂ)⁻¹) + (q : ℂ)⁻¹ * w - w ^ 2 + w ^ 2 * v - d)‖ ≤ 6 * t := by
    rw [norm_mul]
    calc
      _ ≤ t * 6 := mul_le_mul he hbr (norm_nonneg _) ht
      _ = _ := by ring
  calc
    _ ≤ ‖-v * w + d * v + d * w - (q : ℂ) * d * w * v + ((q : ℂ) - 1) * d * w ^ 2 * v‖ +
        ‖e * ((1 - (q : ℂ)⁻¹) + (q : ℂ)⁻¹ * w - w ^ 2 + w ^ 2 * v - d)‖ := norm_add_le _ _
    _ ≤ (‖-v * w + d * v + d * w - (q : ℂ) * d * w * v‖ + ‖((q : ℂ) - 1) * d * w ^ 2 * v‖) + 6 * t := by gcongr; exact norm_add_le _ _
    _ ≤ ((‖-v * w + d * v + d * w‖ + ‖(q : ℂ) * d * w * v‖) + 2 * t) + 6 * t := by gcongr; exact norm_sub_le _ _
    _ ≤ (((‖-v * w + d * v‖ + ‖d * w‖) + ‖(q : ℂ) * d * w * v‖) + 2 * t) + 6 * t := by gcongr; exact norm_add_le _ _
    _ ≤ ((((‖-v * w‖ + ‖d * v‖) + ‖d * w‖) + ‖(q : ℂ) * d * w * v‖) + 2 * t) + 6 * t := by gcongr; exact norm_add_le _ _
    _ ≤ 12 * t := by simp only [norm_mul, norm_neg, hqn]; linarith

theorem good_correction_denominators_ne_zero
    (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (u : A.R)
    (hu : IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) u))
    (x : Coordinates) (hx : x ∈ Omega) :
    1 - V p x.2.2 ≠ 0 ∧
    1 - W (σ := σ) p u x.2.1 ≠ 0 ∧
    1 - D (σ := σ) (η := η) p u x.1 ≠ 0 ∧
    1 - E C p x.1 x.2.2 ≠ 0 := by
  obtain ⟨hv, hw, hd, he⟩ := correction_norms_lt_one C p u x hx
  have h : ∀ a : ℂ, ‖a‖ < 1 → 1 - a ≠ 0 := by
    intro a ha heq
    have : a = 1 := (sub_eq_zero.mp heq).symm
    simp [this] at ha
  exact ⟨h _ hv, h _ hw, h _ hd, h _ he⟩

set_option maxHeartbeats 1500000 in

theorem good_correction_holomorphic
    (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (u : A.R)
    (hu : IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) u)) :
    DifferentiableOn ℂ (fun x : Coordinates => goodFactor C p u x.1 x.2.1 x.2.2)
      Omega := by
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
  obtain ⟨nv, nw, nd, ne⟩ := good_correction_denominators_ne_zero C p u hu x hx
  have hvx := hv x
  have hwx := hw' x
  have hdx := hd x
  have hex := he x
  apply DifferentiableAt.differentiableWithinAt
  unfold goodFactor goodRational
  dsimp only
  fun_prop (disch := assumption)

theorem good_correction_numerator
    (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (u : A.R)
    (hu : IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) u))
    (x : Coordinates) (hx : x ∈ Omega) :
    let v := V p x.2.2
    let w := W (σ := σ) p u x.2.1
    let d := D (σ := σ) (η := η) p u x.1
    let e := E C p x.1 x.2.2
    let q : ℂ := Q p
    (1 - e) * (1 - d) * (goodFactor C p u x.1 x.2.1 x.2.2 - 1) =
      -v * w + d * v + d * w - q * d * w * v +
        (q - 1) * d * w ^ 2 * v +
        e * ((1 - q⁻¹) + q⁻¹ * w - w ^ 2 + w ^ 2 * v - d) := by
  obtain ⟨hv, hw, hd, he⟩ := good_correction_denominators_ne_zero C p u hu x hx
  dsimp only
  unfold goodFactor goodRational
  dsimp only
  field_simp
  <;> ring

theorem good_correction_uniform_bound :
    ∃ M : ℝ, 0 < M ∧
      ∀ (F : Type) [Field F] [NumberField F]
        (A : SArithmeticData F) (σ : F →+* ℂ)
        (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
        (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (u : A.R),
        IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) u) →
        ∀ x : Coordinates, x ∈ Omega →
          ‖goodFactor C p u x.1 x.2.1 x.2.2 - 1‖ ≤
            M * (Q p) ^ (-(1 + 1 / 4000 : ℝ)) := by
  let c : ℝ := 1 - Real.exp (-(1 / 1000 : ℝ) * Real.log 2)
  have hc : 0 < c := by
    dsimp [c]
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have he : Real.exp (-(1 / 1000 : ℝ) * Real.log 2) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num) hl)
    linarith
  refine ⟨12 / (c * c), by positivity, ?_⟩
  intro F _ _ A σ η hS C p u hu x hx
  have ht : 0 ≤ (Q p) ^ (-(1 + 1 / 4000 : ℝ)) :=
    (Real.rpow_pos_of_pos (lt_trans zero_lt_one (correction_Q_gt_one p)) _).le
  obtain ⟨hv, hw, hd, he⟩ := correction_norms_lt_one C p u x hx
  obtain ⟨hvw, hdv, hdw, hdwv, he'⟩ := correction_monomial_bounds C p u x hx
  have hn := correction_numerator_bound (Q p) _ (correction_Q_ge_two p) ht
    (V p x.2.2) (W (σ := σ) p u x.2.1) (D (σ := σ) (η := η) p u x.1)
    (E C p x.1 x.2.2) hv.le hw.le hd.le hvw hdv hdw hdwv he'
  rw [← good_correction_numerator C p u hu x hx] at hn
  simp only [norm_mul] at hn
  obtain ⟨hdgap, hegap⟩ := correction_denominator_gap C p u x hx
  change c ≤ _ at hdgap hegap
  have hg : c * c ≤ ‖1 - E C p x.1 x.2.2‖ *
      ‖1 - D (σ := σ) (η := η) p u x.1‖ :=
    mul_le_mul hegap hdgap hc.le (norm_nonneg _)
  have hh : (c * c) * ‖goodFactor C p u x.1 x.2.1 x.2.2 - 1‖ ≤
      12 * (Q p) ^ (-(1 + 1 / 4000 : ℝ)) :=
    (mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans hn
  have hc2 : 0 < c * c := mul_pos hc hc
  calc
    _ ≤ (12 * (Q p) ^ (-(1 + 1 / 4000 : ℝ))) / (c * c) :=
      (le_div_iff₀ hc2).mpr (by simpa only [mul_comm] using hh)
    _ = _ := by ring

end DedekindZetaZeroFree.CorrectionFactors

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Corrections.NormalProductConvergence
section








open scoped NumberField Classical

noncomputable section
namespace DedekindZetaZeroFree.CorrectionFactors
set_option autoImplicit false

open LocalFiniteSums

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private theorem frequency_good_cofinite
    (C : A.GeneralArithmeticContext σ η hS) (U : Frequency C) :
    ∀ᶠ p : ExteriorPrime A in Filter.cofinite, (U.j p).val = 0 := by
  apply Filter.eventually_cofinite.mpr
  have hinj : Function.Injective (fun p : ExteriorPrime A => p.val.asIdeal) :=
    IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.comp Subtype.val_injective
  simpa [Frequency.j, idealPrimeExponent, Multiset.count_eq_zero] using
    (UniqueFactorizationMonoid.normalizedFactors U.ideal.val).finite_toSet.preimage
      hinj.injOn

private theorem frequency_good_unit
    (C : A.GeneralArithmeticContext σ η hS) (U : Frequency C)
    (p : ExteriorPrime A) (hp : (U.j p).val = 0) :
    IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) := by
  have hs := U.unitPart_spec p
  rw [hs.1, hp, pow_zero, one_mul]
  exact hs.2

private theorem exterior_not_mem (p : ExteriorPrime A) : p.val ∉ A.Sf := by
  intro hp
  have he := (A.exterior_iff ⟨p.val.asIdeal, p.val.ne_bot⟩).mp p.property p.val hp
  simp only [sup_idem] at he
  exact p.val.isPrime.ne_top he

private theorem summable_correction_majorant (M : ℝ) :
    Summable (fun p : ExteriorPrime A =>
      M * (Q p) ^ (-(1 + 1 / 4000 : ℝ))) := by
  let i : ExteriorPrime A → {p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // p ∉ A.Sf} :=
    fun p => ⟨p.val, exterior_not_mem p⟩
  have hi : Function.Injective i := by
    intro p q h
    apply Subtype.ext
    exact congrArg (fun r : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // p ∉ A.Sf} => r.val) h
  have hs := (summable_exterior_prime_norm_rpow F A.Sf (1 + 1 / 4000) (by norm_num)).comp_injective hi
  simpa [Function.comp_def, i, Q, SArithmeticData.exteriorNorm, idealNorm, primeIdeal]
    using hs.mul_left M

theorem hasProdUniformlyOn_localFactor
    (C : A.GeneralArithmeticContext σ η hS) (U : Frequency C)
    (K : Set Coordinates) (hK : IsCompact K) (hKO : K ⊆ Omega) :
    HasProdUniformlyOn
      (fun (p : ExteriorPrime A) (x : Coordinates) =>
        localFactor C U p x.1 x.2.1 x.2.2)
      (fun x : Coordinates =>
        ∏' p : ExteriorPrime A, localFactor C U p x.1 x.2.1 x.2.2) K := by
  obtain ⟨M, hM, hbound⟩ := good_correction_uniform_bound
  have hb : ∀ᶠ p : ExteriorPrime A in Filter.cofinite, ∀ x ∈ K,
      ‖localFactor C U p x.1 x.2.1 x.2.2 - 1‖ ≤
        M * (Q p) ^ (-(1 + 1 / 4000 : ℝ)) := by
    filter_upwards [frequency_good_cofinite C U] with p hp
    intro x hx
    simpa [localFactor, hp] using
      hbound F A σ η hS C p U.u (frequency_good_unit C U p hp) x (hKO hx)
  have hcts : ∀ p : ExteriorPrime A,
      ContinuousOn (fun x : Coordinates => localFactor C U p x.1 x.2.1 x.2.2 - 1) K := by
    intro p
    have hc : ContinuousOn (fun x : Coordinates => localFactor C U p x.1 x.2.1 x.2.2) Omega := by
      by_cases hp : (U.j p).val = 0
      · simpa [localFactor, hp] using
          (good_correction_holomorphic C p U.u (frequency_good_unit C U p hp)).continuousOn
      · simpa [localFactor, hp] using
          (bad_factor_holomorphic C p (U.j p) hp (U.theta p)).continuousOn
    exact (hc.mono hKO).sub continuousOn_const
  simpa only [add_sub_cancel] using
    (summable_correction_majorant (A := A) M).hasProdUniformlyOn_one_add hK hb hcts

theorem multipliable_localFactor
    (C : A.GeneralArithmeticContext σ η hS) (U : Frequency C)
    (x : Coordinates) (hx : x ∈ Omega) :
    Multipliable (fun p : ExteriorPrime A =>
      localFactor C U p x.1 x.2.1 x.2.2) := by
  exact ((hasProdUniformlyOn_localFactor C U {x}
    isCompact_singleton (Set.singleton_subset_iff.mpr hx)).hasProd (Set.mem_singleton x)).multipliable

theorem hasProdLocallyUniformlyOn_localFactor
    (C : A.GeneralArithmeticContext σ η hS) (U : Frequency C) :
    HasProdLocallyUniformlyOn
      (fun (p : ExteriorPrime A) (x : Coordinates) =>
        localFactor C U p x.1 x.2.1 x.2.2)
      (fun x : Coordinates =>
        ∏' p : ExteriorPrime A, localFactor C U p x.1 x.2.1 x.2.2) Omega := by
  exact hasProdLocallyUniformlyOn_of_forall_compact isOpen_Omega
    (fun K hKO hK => hasProdUniformlyOn_localFactor C U K hK hKO)

end DedekindZetaZeroFree.CorrectionFactors

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Corrections.CoordinateHolomorphy
section






open scoped NumberField Classical

noncomputable section
namespace DedekindZetaZeroFree.CorrectionFactors
set_option autoImplicit false

open LocalFiniteSums

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private theorem localFactor_differentiableOn
    (C : A.GeneralArithmeticContext σ η hS) (U : Frequency C)
    (p : ExteriorPrime A) :
    DifferentiableOn ℂ (fun x : Coordinates => localFactor C U p x.1 x.2.1 x.2.2)
      Omega := by
  by_cases hj : (U.j p).val = 0
  · have hu : IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) := by
      have heq : U.u = U.unitPart p := by
        simpa [hj] using (U.unitPart_spec p).1
      rw [heq]
      exact (U.unitPart_spec p).2
    simpa only [localFactor, if_pos hj] using good_correction_holomorphic C p U.u hu
  · simpa only [localFactor, if_neg hj] using
      bad_factor_holomorphic C p (U.j p) hj (U.theta p)

private theorem product_slice_differentiableOn
    (C : A.GeneralArithmeticContext σ η hS) (U : Frequency C)
    (e : ℂ → Coordinates) (he : Differentiable ℂ e) :
    DifferentiableOn ℂ
      (fun t : ℂ => ∏' p : ExteriorPrime A, localFactor C U p (e t).1 (e t).2.1 (e t).2.2)
      (e ⁻¹' Omega) := by
  have hlim := (hasProdLocallyUniformlyOn_localFactor C U).comp e
    (fun t (ht : t ∈ e ⁻¹' Omega) => ht) he.continuous.continuousOn
  apply hlim.differentiableOn
  · apply Filter.Eventually.of_forall
    intro s
    simpa only [Finset.prod_fn, Function.comp_apply] using
      (DifferentiableOn.finsetProd (u := s) fun p _ =>
        (localFactor_differentiableOn C U p).comp he.differentiableOn (fun t (ht : t ∈ e ⁻¹' Omega) => ht))
  · exact isOpen_Omega.preimage he.continuous

theorem continuous_H_u
    (C : A.GeneralArithmeticContext σ η hS) (U : Frequency C) :
    Continuous (fun x : Omega =>
      H_u C U x.val.1 x.val.2.1 x.val.2.2
        (multipliable_localFactor C U x.val x.property)) := by
  change Continuous (Omega.domRestrict (fun x : Coordinates =>
    ∏' p : ExteriorPrime A, localFactor C U p x.1 x.2.1 x.2.2))
  apply continuousOn_iff_continuous_restrict.mp
  apply (hasProdLocallyUniformlyOn_localFactor C U).continuousOn
  apply Filter.Eventually.frequently
  apply Filter.Eventually.of_forall
  intro s
  exact continuousOn_finsetProd s fun p _ =>
    (localFactor_differentiableOn C U p).continuousOn

theorem differentiableOn_H_u_xi
    (C : A.GeneralArithmeticContext σ η hS) (U : Frequency C) (w z : ℂ) :
    DifferentiableOn ℂ
      (fun ξ : ℂ => ∏' p : ExteriorPrime A, localFactor C U p ξ w z)
      {ξ : ℂ | (ξ, w, z) ∈ Omega} := by
  exact product_slice_differentiableOn C U (fun ξ => (ξ, w, z))
    (differentiable_id.prodMk ((differentiable_const w).prodMk (differentiable_const z)))

theorem differentiableOn_H_u_w
    (C : A.GeneralArithmeticContext σ η hS) (U : Frequency C) (ξ z : ℂ) :
    DifferentiableOn ℂ
      (fun w : ℂ => ∏' p : ExteriorPrime A, localFactor C U p ξ w z)
      {w : ℂ | (ξ, w, z) ∈ Omega} := by
  exact product_slice_differentiableOn C U (fun w => (ξ, w, z))
    ((differentiable_const ξ).prodMk (differentiable_id.prodMk (differentiable_const z)))

theorem differentiableOn_H_u_z
    (C : A.GeneralArithmeticContext σ η hS) (U : Frequency C) (ξ w : ℂ) :
    DifferentiableOn ℂ
      (fun z : ℂ => ∏' p : ExteriorPrime A, localFactor C U p ξ w z)
      {z : ℂ | (ξ, w, z) ∈ Omega} := by
  exact product_slice_differentiableOn C U (fun z => (ξ, w, z))
    ((differentiable_const ξ).prodMk ((differentiable_const w).prodMk differentiable_id))

end DedekindZetaZeroFree.CorrectionFactors

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Corrections.FrequencySubpowerBound
section







open scoped NumberField Classical

noncomputable section
namespace DedekindZetaZeroFree.CorrectionFactors
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

theorem H_u_uniform_subpower_bound
    (C : A.GeneralArithmeticContext σ η hS) (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 < Cε ∧ ∀ (U : Frequency C) (x : Coordinates) (hx : x ∈ Omega),
      ‖H_u C U x.1 x.2.1 x.2.2 (multipliable_localFactor C U x hx)‖ ≤
        Cε * (A.exteriorNorm U.ideal) ^ ε := by
  classical
  open LocalFiniteSums in
  obtain ⟨M, hM, hg⟩ := good_correction_uniform_bound
  obtain ⟨B, hB, hb⟩ := bad_factor_uniform_estimate C
  obtain ⟨K, hK, hsmall⟩ := fixed_small_prime_subpower F A.cS B (1 / 4000) ε
    hB.le (by norm_num) hε
  let g : LocalFiniteSums.ExteriorPrime A → ℝ := fun p =>
    M * LocalFiniteSums.Q p ^ (-(1 + 1 / 4000 : ℝ))
  have hg0 : ∀ p, 0 ≤ g p := by
    intro p
    exact mul_nonneg hM.le (Real.rpow_nonneg (by
      simp [LocalFiniteSums.Q, SArithmeticData.exteriorNorm, idealNorm]) _)
  have hgs : Summable g := by
    let e : LocalFiniteSums.ExteriorPrime A → NonzeroIdeal F :=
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
  have hloc : ∀ p : LocalFiniteSums.ExteriorPrime A,
      ‖localFactor C U p x.1 x.2.1 x.2.2‖ ≤
        Real.exp (g p) * (if (U.j p).val = 0 then 1 else
          1 + B * LocalFiniteSums.Q p ^ (-(1 / 4000 : ℝ))) := by
    intro p
    have hn (a : ℂ) : ‖a‖ ≤ ‖a - 1‖ + 1 := by
      simpa [norm_sub_rev, add_comm] using norm_le_insert 1 a
    by_cases hj : (U.j p).val = 0
    · have hu : IsUnit (Ideal.Quotient.mk (A.extendIdeal (LocalFiniteSums.primeIdeal p)) U.u) := by
        have hs := U.unitPart_spec p
        have he : U.u = U.unitPart p := by simpa [hj] using hs.1
        rw [he]
        exact hs.2
      simp only [localFactor, hj, if_true, mul_one]
      exact (hn _).trans ((add_le_add_left
        (hg F A σ η hS C p U.u hu x hx) 1).trans (by
          simpa [g, add_comm] using Real.add_one_le_exp (g p)))
    · simp only [localFactor, hj, if_false]
      have hm := (hn _).trans (add_le_add_left (hb p (U.j p) hj (U.theta p) x hx) 1)
      apply (hm.trans_eq (add_comm _ _)).trans
      exact le_mul_of_one_le_left (by
        have hq : 0 ≤ LocalFiniteSums.Q p := by
          simp [LocalFiniteSums.Q, SArithmeticData.exteriorNorm, idealNorm]
        exact add_nonneg zero_le_one (mul_nonneg hB.le (Real.rpow_nonneg hq _)))
        (Real.one_le_exp_iff.mpr (hg0 p))
  have hfinite : ∀ s : Finset (LocalFiniteSums.ExteriorPrime A),
      ‖∏ p ∈ s, localFactor C U p x.1 x.2.1 x.2.2‖ ≤
        (Real.exp (∑' p, g p) * K) * A.exteriorNorm U.ideal ^ ε := by
    intro s
    let t := s.filter (fun p => (U.j p).val ≠ 0)
    let b : Ideal (𝓞 F) → ℝ := fun p => 1 + B * idealNorm p ^ (-(1 / 4000 : ℝ))
    have hb1 : ∀ p, 1 ≤ b p := by
      intro p
      have hp : 0 ≤ idealNorm p := by unfold idealNorm; positivity
      dsimp [b]
      nlinarith [Real.rpow_nonneg hp (-(1 / 4000 : ℝ))]
    have hinj : Function.Injective (fun p : LocalFiniteSums.ExteriorPrime A => p.val.asIdeal) := by
      intro p q hpq
      exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective hpq)
    have ht : t.image (fun p => p.val.asIdeal) ⊆ idealPrimeSupport U.ideal.val := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hj := (Finset.mem_filter.mp hq).2
      simp only [Frequency.j, idealPrimeExponent] at hj
      simpa only [idealPrimeSupport, Multiset.mem_toFinset] using
        Multiset.count_ne_zero.mp hj
    have hbad : (∏ p ∈ s, if (U.j p).val = 0 then 1 else
        1 + B * LocalFiniteSums.Q p ^ (-(1 / 4000 : ℝ))) ≤
        K * A.exteriorNorm U.ideal ^ ε := by
      calc
        _ = ∏ p ∈ t, b p.val.asIdeal := by
          rw [Finset.prod_ite]
          simp [t, b, LocalFiniteSums.Q, LocalFiniteSums.primeIdeal,
            SArithmeticData.exteriorNorm]
        _ = ∏ p ∈ t.image (fun p => p.val.asIdeal), b p :=
          (Finset.prod_image (fun p _ q _ h => hinj h)).symm
        _ ≤ ∏ p ∈ idealPrimeSupport U.ideal.val, b p := by
          apply Finset.prod_le_prod_of_subset_of_one_le₀ ht
          · intro p _; exact zero_le_one.trans (hb1 p)
          · intro p _ _; exact hb1 p
        _ ≤ K * A.exteriorNorm U.ideal ^ ε := hsmall U.ideal
    calc
      _ ≤ ∏ p ∈ s, ‖localFactor C U p x.1 x.2.1 x.2.2‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ p ∈ s, Real.exp (g p) * (if (U.j p).val = 0 then 1 else
          1 + B * LocalFiniteSums.Q p ^ (-(1 / 4000 : ℝ))) :=
        Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p _ => hloc p)
      _ = Real.exp (∑ p ∈ s, g p) * (∏ p ∈ s, if (U.j p).val = 0 then 1 else
          1 + B * LocalFiniteSums.Q p ^ (-(1 / 4000 : ℝ))) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      _ ≤ Real.exp (∑' p, g p) * (K * A.exteriorNorm U.ideal ^ ε) := by
        apply mul_le_mul
        · exact Real.exp_le_exp.mpr (hgs.sum_le_tsum s (fun p _ => hg0 p))
        · exact hbad
        · exact Finset.prod_nonneg (fun p _ => by
            split_ifs
            · norm_num
            · have hq : 0 ≤ LocalFiniteSums.Q p := by
                simp [LocalFiniteSums.Q, SArithmeticData.exteriorNorm, idealNorm]
              positivity)
        · exact (Real.exp_pos _).le
      _ = _ := by ring
  unfold H_u
  apply le_of_tendsto' (multipliable_localFactor C U x hx).hasProd.norm
  intro s
  simpa only [norm_prod] using hfinite s

end DedekindZetaZeroFree.CorrectionFactors

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Corrections.PrincipalSpecialization
section







open scoped NumberField Classical

noncomputable section
namespace DedekindZetaZeroFree.CorrectionFactors
set_option autoImplicit false

def principalRational (Q : ℝ) (d e : ℂ) : ℂ :=
  let r : ℂ := (Q : ℂ)⁻¹
  1 / (1 - r) + r / (1 - r) +
    e / (1 - e) * ((1 - r) / (1 - r) + r) -
    d / (1 - e) * (1 + ((Q : ℂ) - 1) * r * r / (1 - r))

def principalCorrection (Q : ℝ) (d e : ℂ) : ℂ :=
  (1 - (Q : ℂ)⁻¹) ^ 2 * principalRational Q d e / (1 - d)

theorem principal_rational_specialization (Q : ℝ) (hQ : 2 ≤ Q)
    (d e : ℂ) (hd : d ≠ 1) (he : e ≠ 1) :
    let r : ℂ := (Q : ℂ)⁻¹
    principalRational Q d e =
      (1 + r) / (1 - r) + (1 + r) * (e - d) / (1 - e) := by
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by linarith)
  have hr : 1 - (Q : ℂ)⁻¹ ≠ 0 := sub_ne_zero.mpr
    (Ne.symm (inv_ne_one.mpr (by exact_mod_cast (show Q ≠ 1 by linarith))))
  have he' : 1 - e ≠ 0 := sub_ne_zero.mpr he.symm
  dsimp [principalRational]
  have hQ1 : (Q : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast (show Q ≠ 1 by linarith))
  field_simp [hQ0, hr, he', hQ1]
  <;> field_simp [hQ1]
  <;> ring

theorem principal_correction_formula (Q : ℝ) (hQ : 2 ≤ Q)
    (d e : ℂ) (hd : d ≠ 1) (he : e ≠ 1) :
    let r : ℂ := (Q : ℂ)⁻¹
    principalCorrection Q d e =
      (1 - r ^ 2) * (1 - (1 - r) * d - r * e) /
        ((1 - e) * (1 - d)) := by
  have hr : 1 - (Q : ℂ)⁻¹ ≠ 0 := sub_ne_zero.mpr
    (Ne.symm (inv_ne_one.mpr (by exact_mod_cast (show Q ≠ 1 by linarith))))
  have hd' : 1 - d ≠ 0 := sub_ne_zero.mpr hd.symm
  have he' : 1 - e ≠ 0 := sub_ne_zero.mpr he.symm
  unfold principalCorrection
  rw [principal_rational_specialization Q hQ d e hd he]
  exact Audit.Euler.principalCorrection_identity (Q : ℂ)⁻¹ d e hr hd' he'

open LocalFiniteSums

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private lemma principal_Q_ge_two (p : ExteriorPrime A) : 2 ≤ Q p := by
  change (2 : ℝ) ≤ (Ideal.absNorm p.val.asIdeal : ℝ)
  exact_mod_cast (show 2 ≤ Ideal.absNorm p.val.asIdeal from
    NumberField.HeightOneSpectrum.one_lt_absNorm p.val)

private lemma principal_qPower_mul (p : ExteriorPrime A) (s t : ℂ) :
    qPower p s * qPower p t = qPower p (s + t) := by
  simp only [qPower, add_mul, Complex.exp_add]

private lemma principal_qPower_neg_one (p : ExteriorPrime A) :
    qPower p (-1) = (Q p : ℂ)⁻¹ := by
  have hQ : 0 < Q p := by have := principal_Q_ge_two p; linarith
  simp only [qPower, neg_one_mul, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hQ]

private lemma principal_denominators (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (s : ℂ) (hs : (2 / 3 : ℝ) < s.re) :
    η p.val.asIdeal * qPower p (-s) ≠ 1 ∧
      vartheta C p ^ 6 * qPower p (3 - 6 * s) ≠ 1 := by
  have hlog : 0 < Real.log (Q p) := Real.log_pos (by
    have := principal_Q_ge_two p; linarith)
  have hn (t : ℂ) : ‖qPower p t‖ = Real.exp (t.re * Real.log (Q p)) := by
    simp [qPower, Complex.norm_exp]
  have hη := RayUnitary.ray_character_norm_le_one F A.modulus A.modulus_ne_zero η p.val.asIdeal
  have hd : ‖η p.val.asIdeal * qPower p (-s)‖ < 1 := by
    rw [norm_mul, hn]
    calc
      ‖η p.val.asIdeal‖ * Real.exp ((-s).re * Real.log (Q p)) ≤
          1 * Real.exp ((-s).re * Real.log (Q p)) :=
        mul_le_mul_of_nonneg_right hη (Real.exp_pos _).le
      _ < 1 := by
        simp only [one_mul, Complex.neg_re]
        exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) hlog)
  have he : ‖vartheta C p ^ 6 * qPower p (3 - 6 * s)‖ < 1 := by
    rw [norm_mul, norm_pow, show ‖vartheta C p‖ = 1 from Circle.norm_coe _, hn]
    simp only [one_pow, one_mul]
    apply Real.exp_lt_one_iff.mpr
    apply mul_neg_of_neg_of_pos _ hlog
    norm_num [Complex.sub_re, Complex.mul_re]
    linarith
  constructor
  · intro h; simpa [h] using hd
  · intro h; simpa [h] using he

theorem principal_correction_eq_h_p (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (s : ℂ) (hs : (2 / 3 : ℝ) < s.re) :
    principalCorrection (Q p) (η p.val.asIdeal * qPower p (-s))
      (vartheta C p ^ 6 * qPower p (3 - 6 * s)) = h_p C p s := by
  obtain ⟨hd, he⟩ := principal_denominators C p s hs
  rw [principal_correction_formula (Q p) (principal_Q_ge_two p) _ _ hd he]
  have h2 : qPower p (-2) = (Q p : ℂ)⁻¹ ^ 2 := by
    rw [pow_two, ← principal_qPower_neg_one, principal_qPower_mul]
    congr 1
    ring
  have he2 : (Q p : ℂ)⁻¹ * qPower p (3 - 6 * s) = qPower p (2 - 6 * s) := by
    rw [← principal_qPower_neg_one, principal_qPower_mul]
    congr 1
    ring
  unfold h_p
  rw [h2, principal_qPower_neg_one]
  congr 2
  calc
    _ = 1 - (1 - (Q p : ℂ)⁻¹) * η p.val.asIdeal * qPower p (-s) -
        vartheta C p ^ 6 * ((Q p : ℂ)⁻¹ * qPower p (3 - 6 * s)) := by ring
    _ = _ := by rw [he2]

theorem principal_goodFactor_eq_h_p (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (s : ℂ) (hs : (2 / 3 : ℝ) < s.re) :
    goodFactor C p (1 : A.R) s 1 (1 / 6) = h_p C p s := by
  have hv : V p (1 / 6) = (Q p : ℂ)⁻¹ := by
    unfold V
    norm_num
    exact principal_qPower_neg_one p
  have hw : W (σ := σ) p (1 : A.R) 1 = (Q p : ℂ)⁻¹ := by
    simp [W, principal_qPower_neg_one]
  have hd : D (σ := σ) (η := η) p (1 : A.R) s =
      η p.val.asIdeal * qPower p (-s) := by simp [D]
  have he : E C p s (1 / 6) = vartheta C p ^ 6 * qPower p (3 - 6 * s) := by
    unfold E
    rw [hv, ← principal_qPower_neg_one, mul_assoc, principal_qPower_mul]
    congr 2
    ring
  rw [← principal_correction_eq_h_p C p s hs]
  simp only [goodFactor, goodRational, hv, hw, hd, he, principalCorrection,
    principalRational]
  ring

theorem principal_localFactor_eq_h_p (C : A.GeneralArithmeticContext σ η hS)
    (U : Frequency C) (hU : U.u = 1) (p : ExteriorPrime A)
    (s : ℂ) (hs : (2 / 3 : ℝ) < s.re) :
    localFactor C U p s 1 (1 / 6) = h_p C p s := by
  have hext : A.extendIdeal U.ideal = ⊤ := by
    rw [← U.generates.2, hU, Ideal.span_singleton_one]
  have hcard : Ideal.absNorm U.ideal.val = 1 := by
    rw [← A.exteriorResidue_card U.ideal]
    letI : Subsingleton (A.R ⧸ A.extendIdeal U.ideal) :=
      Ideal.Quotient.subsingleton_iff.mpr hext
    exact Nat.card_unique
  have hideal : U.ideal.val = ⊤ := Ideal.absNorm_eq_one_iff.mp hcard
  have hj : (U.j p).val = 0 := by
    simp [Frequency.j, idealPrimeExponent, hideal, ← Ideal.one_eq_top]
  simp only [localFactor, hj, if_true, hU]
  exact principal_goodFactor_eq_h_p C p s hs

theorem principal_product_specialization (C : A.GeneralArithmeticContext σ η hS)
    (U : Frequency C) (hU : U.u = 1) (s : ℂ)
    (hs : (499 / 500 : ℝ) - 1 / 100000 < s.re) :
    ∃ hm : Multipliable (fun p : ExteriorPrime A => localFactor C U p s 1 (1 / 6)),
      H_u C U s 1 (1 / 6) hm = H_eta C s := by
  have hx : (s, (1 : ℂ), (1 / 6 : ℂ)) ∈ Omega := by
    apply Or.inr
    change (499 / 500 : ℝ) - 1 / 100000 < s.re ∧
      (19 / 20 : ℝ) - 1 / 100000 < (1 : ℂ).re ∧
      (4 / 25 : ℝ) - 1 / 100000 < (1 / 6 : ℂ).re
    refine ⟨hs, ?_, ?_⟩ <;> norm_num
  refine ⟨multipliable_localFactor C U (s, 1, 1 / 6) hx, ?_⟩
  unfold H_u H_eta
  apply tprod_congr
  intro p
  apply principal_localFactor_eq_h_p C U hU p s
  linarith

end DedekindZetaZeroFree.CorrectionFactors

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Corrections.LocalNonvanishing
section







open scoped NumberField Classical

noncomputable section
namespace DedekindZetaZeroFree.CorrectionFactors
set_option autoImplicit false

open LocalFiniteSums

def localPrincipalRegion : Set ℂ := {s | (1 / 2 : ℝ) < s.re}

def principalModel (Q : ℝ) (α β : ℂ) (s : ℂ) : ℂ :=
  Audit.Euler.principalCorrection (Q : ℂ)⁻¹
    (α * Complex.exp (-s * (Real.log Q : ℂ)))
    (β * Complex.exp ((3 - 6 * s) * (Real.log Q : ℂ)))

def principalGap (σ₀ : ℝ) : ℝ :=
  1 - max (Real.rpow 2 (-σ₀)) (Real.rpow 2 (3 - 6 * σ₀))

theorem principalGap_pos (σ₀ : ℝ) (hσ₀ : (1 / 2 : ℝ) < σ₀) :
    0 < principalGap σ₀ := by
  unfold principalGap
  have h₁ : Real.rpow 2 (-σ₀) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h₂ : Real.rpow 2 (3 - 6 * σ₀) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  exact sub_pos.mpr (max_lt h₁ h₂)

private lemma model_moduli (σ₀ Q : ℝ) (hσ₀ : (1 / 2 : ℝ) < σ₀)
    (hQ : 2 ≤ Q) (α β s : ℂ) (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (hs : σ₀ ≤ s.re) :
    ‖α * Complex.exp (-s * (Real.log Q : ℂ))‖ ≤ 1 - principalGap σ₀ ∧
    ‖β * Complex.exp ((3 - 6 * s) * (Real.log Q : ℂ))‖ ≤ 1 - principalGap σ₀ := by
  have hQ0 : 0 < Q := by linarith
  have hn (z : ℂ) : ‖Complex.exp (z * (Real.log Q : ℂ))‖ = Real.rpow Q z.re := by
    rw [Complex.norm_exp, Real.rpow_eq_pow, Real.rpow_def_of_pos hQ0]
    simp [mul_comm]
  simp only [norm_mul, hα, hβ, one_mul, hn]
  have hre : (3 - 6 * s).re = 3 - 6 * s.re := by simp
  rw [Complex.neg_re, hre]
  have hd : Real.rpow Q (-s.re) ≤ Real.rpow 2 (-σ₀) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs)).trans
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hQ (by linarith))
  have he : Real.rpow Q (3 - 6 * s.re) ≤ Real.rpow 2 (3 - 6 * σ₀) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hQ (by linarith))
  constructor
  · simpa [principalGap] using hd.trans (le_max_left _ _)
  · simpa [principalGap] using he.trans (le_max_right _ _)

private lemma rational_bounds (r M : ℝ) (D E : ℂ) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 2) (hM : M < 1) (hD : ‖D‖ ≤ M) (hE : ‖E‖ ≤ M) :
    3 * (1 - M) / 16 ≤ ‖Audit.Euler.principalCorrection (r : ℂ) D E‖ ∧
      1 - M ≤ ‖1 - E‖ ∧ 1 - M ≤ ‖1 - D‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg D).trans hD
  have hdn : 1 - M ≤ ‖1 - D‖ := by
    have := norm_sub_norm_le (1 : ℂ) D
    simp only [norm_one] at this
    linarith
  have hen : 1 - M ≤ ‖1 - E‖ := by
    have := norm_sub_norm_le (1 : ℂ) E
    simp only [norm_one] at this
    linarith
  have hw : ‖(1 - (r : ℂ)) * D + (r : ℂ) * E‖ ≤ M := by
    calc
      _ ≤ ‖(1 - (r : ℂ)) * D‖ + ‖(r : ℂ) * E‖ := norm_add_le _ _
      _ = (1 - r) * ‖D‖ + r * ‖E‖ := by
        rw [norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
        simp only [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hr0, abs_of_nonneg (show 0 ≤ 1 - r by linarith)]
      _ ≤ (1 - r) * M + r * M := by gcongr <;> linarith
      _ = M := by ring
  have hn : 1 - M ≤ ‖1 - (1 - (r : ℂ)) * D - (r : ℂ) * E‖ := by
    have := norm_sub_norm_le (1 : ℂ) ((1 - (r : ℂ)) * D + (r : ℂ) * E)
    rw [norm_one] at this
    rw [sub_sub]
    linarith
  have hc : (3 / 4 : ℝ) ≤ ‖1 - (r : ℂ) ^ 2‖ := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1 - r ^ 2 by nlinarith)]
    nlinarith
  have hdu : ‖1 - D‖ ≤ 2 := (norm_sub_le _ _).trans (by simpa using (show 1 + ‖D‖ ≤ 2 by linarith))
  have heu : ‖1 - E‖ ≤ 2 := (norm_sub_le _ _).trans (by simpa using (show 1 + ‖E‖ ≤ 2 by linarith))
  have hden : 0 < ‖1 - E‖ * ‖1 - D‖ := mul_pos (by linarith) (by linarith)
  have hdenu : ‖1 - E‖ * ‖1 - D‖ ≤ 4 := by nlinarith [norm_nonneg (1 - E), norm_nonneg (1 - D)]
  refine ⟨?_, hen, hdn⟩
  unfold Audit.Euler.principalCorrection
  rw [norm_div, norm_mul, norm_mul]
  apply (le_div_iff₀ hden).mpr
  have hnum : (3 / 4 : ℝ) * (1 - M) ≤ ‖1 - (r : ℂ) ^ 2‖ *
      ‖1 - (1 - (r : ℂ)) * D - (r : ℂ) * E‖ := by gcongr
  nlinarith

theorem principalModel_uniform_lower_bounds
    (σ₀ : ℝ) (hσ₀ : (1 / 2 : ℝ) < σ₀)
    (Q : ℝ) (hQ : 2 ≤ Q) (α β : ℂ) (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (s : ℂ) (hs : σ₀ ≤ s.re) :
    3 * principalGap σ₀ / 16 ≤ ‖principalModel Q α β s‖ ∧
      principalGap σ₀ ≤ ‖1 - β * Complex.exp ((3 - 6 * s) * (Real.log Q : ℂ))‖ ∧
      principalGap σ₀ ≤ ‖1 - α * Complex.exp (-s * (Real.log Q : ℂ))‖ := by
  obtain ⟨hd, he⟩ := model_moduli σ₀ Q hσ₀ hQ α β s hα hβ hs
  have hg := principalGap_pos σ₀ hσ₀
  have hr : Q⁻¹ ≤ 1 / 2 := by
    simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hQ)
  simpa [principalModel] using rational_bounds Q⁻¹ (1 - principalGap σ₀)
    (α * Complex.exp (-s * (Real.log Q : ℂ)))
    (β * Complex.exp ((3 - 6 * s) * (Real.log Q : ℂ)))
    (inv_nonneg.mpr (by linarith)) hr (by linarith) hd he

end DedekindZetaZeroFree.CorrectionFactors

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Corrections.SummableMajorants
section







namespace DedekindZetaZeroFree

open NumberField IsDedekindDomain

private lemma exp_norm_bound (Q t u : ℝ) (hQ : 2 ≤ Q) (htu : t ≤ u)
    (a : ℂ) (ha : ‖a‖ = 1) (z : ℂ) (hz : z.re = t) :
    ‖a * Complex.exp (z * (Real.log Q : ℂ))‖ ≤ Real.rpow Q u := by
  rw [norm_mul, ha, one_mul, Complex.norm_exp]
  have hpos : 0 < Q := by linarith
  rw [Real.rpow_eq_pow, Real.rpow_def_of_pos hpos]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hz]
  apply Real.exp_le_exp.mpr
  simpa [mul_comm] using mul_le_mul_of_nonneg_right htu (Real.log_nonneg (show 1 ≤ Q by linarith))

private lemma numerator_bound (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (D E : ℂ) (hD : ‖D‖ ≤ 1) :
    ‖-(r : ℂ)^2 + ((r : ℂ)+(r : ℂ)^2-(r : ℂ)^3)*D +
      (1-(r : ℂ)+(r : ℂ)^3)*E-E*D‖ ≤
      r^2 + 2*r*‖D‖ + 3*‖E‖ := by
  have hc : ‖(r : ℂ)+(r : ℂ)^2-(r : ℂ)^3‖ ≤ 2*r := by
    have he : (r : ℂ)+(r : ℂ)^2-(r : ℂ)^3 = ((r+r^2-r^3 : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    have hr2 : r^2 ≤ r := by nlinarith
    have hr3 : 0 ≤ r^3 := by positivity
    have hr32 : r^3 ≤ r^2 := by nlinarith [mul_nonneg (sq_nonneg r) (by linarith : 0 ≤ 1-r)]
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  have hc' : ‖1-(r : ℂ)+(r : ℂ)^3‖ ≤ 2 := by
    have he : 1-(r : ℂ)+(r : ℂ)^3 = ((1-r+r^3 : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [show 0 ≤ r^3 by positivity]) ]
    have hr2 : r^2 ≤ r := by nlinarith
    have hr32 : r^3 ≤ r^2 := by nlinarith [mul_nonneg (sq_nonneg r) (by linarith : 0 ≤ 1-r)]
    linarith
  calc
    _ ≤ ‖-(r : ℂ)^2 + ((r : ℂ)+(r : ℂ)^2-(r : ℂ)^3)*D +
        (1-(r : ℂ)+(r : ℂ)^3)*E‖ + ‖E*D‖ := norm_sub_le _ _
    _ ≤ (‖-(r : ℂ)^2 + ((r : ℂ)+(r : ℂ)^2-(r : ℂ)^3)*D‖ +
        ‖(1-(r : ℂ)+(r : ℂ)^3)*E‖) + ‖E*D‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ((‖-(r : ℂ)^2‖ + ‖((r : ℂ)+(r : ℂ)^2-(r : ℂ)^3)*D‖) +
        ‖(1-(r : ℂ)+(r : ℂ)^3)*E‖) + ‖E*D‖ := by gcongr; exact norm_add_le _ _
    _ = r^2 + ‖(r : ℂ)+(r : ℂ)^2-(r : ℂ)^3‖*‖D‖ +
        ‖1-(r : ℂ)+(r : ℂ)^3‖*‖E‖ + ‖E‖*‖D‖ := by
      simp [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    _ ≤ r^2 + (2*r)*‖D‖ + 2*‖E‖ + ‖E‖*1 := by gcongr
    _ = _ := by ring

theorem principal_local_majorant (σ₀ : ℝ) (hσ₀ : (2 : ℝ) / 3 < σ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ), 2 ≤ Q →
      ∀ (α β : ℂ), ‖α‖ = 1 → ‖β‖ = 1 → ∀ (s : ℂ), σ₀ ≤ s.re →
        let D := α * Complex.exp (-s * (Real.log Q : ℂ))
        let E := β * Complex.exp ((3 - 6 * s) * (Real.log Q : ℂ))
        let h := Audit.Euler.principalCorrection (Q : ℂ)⁻¹ D E
        ‖h - 1‖ ≤ C * (Real.rpow Q (-2) + Real.rpow Q (-1 - σ₀) +
          Real.rpow Q (3 - 6 * σ₀)) ∧
        ‖h⁻¹ - 1‖ ≤ C * (Real.rpow Q (-2) + Real.rpow Q (-1 - σ₀) +
          Real.rpow Q (3 - 6 * σ₀)) := by
  let δ := CorrectionFactors.principalGap σ₀
  have hδ : 0 < δ := CorrectionFactors.principalGap_pos σ₀ (by linarith)
  let K := 3 / δ^2
  let L := 3 * δ / 16
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨K + K / L, by positivity, ?_⟩
  intro Q hQ α β hα hβ s hs
  dsimp only
  let D := α * Complex.exp (-s * (Real.log Q : ℂ))
  let E := β * Complex.exp ((3 - 6 * s) * (Real.log Q : ℂ))
  let r : ℝ := Q⁻¹
  let h := Audit.Euler.principalCorrection (Q : ℂ)⁻¹ D E
  let M := Real.rpow Q (-2) + Real.rpow Q (-1 - σ₀) + Real.rpow Q (3 - 6 * σ₀)
  have hQpos : 0 < Q := by linarith
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r ≤ 1/2 := by dsimp [r]; exact (inv_le_comm₀ hQpos (by norm_num)).mpr (by norm_num; exact hQ)
  have hD : ‖D‖ ≤ Real.rpow Q (-σ₀) :=
    exp_norm_bound Q (-s.re) (-σ₀) hQ (by linarith) α hα (-s) (by simp)
  have hE : ‖E‖ ≤ Real.rpow Q (3 - 6 * σ₀) :=
    exp_norm_bound Q (3 - 6*s.re) (3 - 6*σ₀) hQ (by linarith) β hβ (3 - 6*s) (by simp)
  have hD1 : ‖D‖ ≤ 1 := by
    apply hD.trans
    rw [Real.rpow_eq_pow]
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ Q by linarith) (show -σ₀ ≤ 0 by linarith)
  have hb := CorrectionFactors.principalModel_uniform_lower_bounds σ₀ (by linarith) Q hQ α β hα hβ s hs
  change L ≤ ‖h‖ ∧ δ ≤ ‖1-E‖ ∧ δ ≤ ‖1-D‖ at hb
  have hDne : 1-D ≠ 0 := by intro hz; rw [hz, norm_zero] at hb; linarith [hb.2.2]
  have hEne : 1-E ≠ 0 := by intro hz; rw [hz, norm_zero] at hb; linarith [hb.2.1]
  have hne : h ≠ 0 := by intro hz; rw [hz, norm_zero] at hb; linarith [hb.1]
  have hn : ((1-E)*(1-D))*(h-1) =
      -(r : ℂ)^2 + ((r : ℂ)+(r : ℂ)^2-(r : ℂ)^3)*D +
        (1-(r : ℂ)+(r : ℂ)^3)*E-E*D := by
    dsimp [h]
    unfold Audit.Euler.principalCorrection
    rw [div_sub_one (mul_ne_zero hEne hDne), mul_div_cancel₀ _ (mul_ne_zero hEne hDne)]
    simpa [r, Complex.ofReal_inv] using Audit.Euler.principalCorrection_numerator_subtraction (Q : ℂ)⁻¹ D E
  have hnum : ‖((1-E)*(1-D))*(h-1)‖ ≤ 3*M := by
    rw [hn]
    apply (numerator_bound r hr hr' D E hD1).trans
    have he1 : r^2 = Real.rpow Q (-2) := by
      rw [Real.rpow_eq_pow]
      simpa [r, Real.rpow_neg_one] using (Real.rpow_mul_natCast hQpos.le (-1) 2).symm
    have he2 : r * Real.rpow Q (-σ₀) = Real.rpow Q (-1-σ₀) := by
      simp only [Real.rpow_eq_pow]
      rw [show -1-σ₀ = (-1)+(-σ₀) by ring, Real.rpow_add hQpos, Real.rpow_neg_one]
    have he3 : r*‖D‖ ≤ Real.rpow Q (-1-σ₀) := by rw [← he2]; gcongr
    have hm2 : 0 ≤ Real.rpow Q (-2) := Real.rpow_nonneg hQpos.le _
    have hm1 : 0 ≤ Real.rpow Q (-1-σ₀) := Real.rpow_nonneg hQpos.le _
    change r^2 + 2*r*‖D‖ + 3*‖E‖ ≤ 3*(Real.rpow Q (-2) + Real.rpow Q (-1-σ₀) + Real.rpow Q (3-6*σ₀))
    nlinarith
  have hden : δ^2 ≤ ‖(1-E)*(1-D)‖ := by
    rw [norm_mul, pow_two]
    exact mul_le_mul hb.2.1 hb.2.2 hδ.le (norm_nonneg _)
  have hh : ‖h-1‖ ≤ K*M := by
    have he : δ^2 * ‖h-1‖ ≤ 3*M := by
      calc
        _ ≤ ‖(1-E)*(1-D)‖*‖h-1‖ := mul_le_mul_of_nonneg_right hden (norm_nonneg _)
        _ = ‖((1-E)*(1-D))*(h-1)‖ := (norm_mul _ _).symm
        _ ≤ _ := hnum
    have he' : ‖h-1‖ ≤ (3*M)/δ^2 := (le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by simpa [mul_comm] using he)
    simpa [K, div_mul_eq_mul_div] using he'
  have hinv : ‖h⁻¹-1‖ ≤ (K/L)*M := by
    have he : h*(h⁻¹-1) = -(h-1) := by field_simp; ring
    have hn := congrArg norm he
    rw [norm_mul, norm_neg] at hn
    have he' : L*‖h⁻¹-1‖ ≤ K*M := by
      calc
        _ ≤ ‖h‖*‖h⁻¹-1‖ := mul_le_mul_of_nonneg_right hb.1 (norm_nonneg _)
        _ = ‖h-1‖ := hn
        _ ≤ _ := hh
    have : ‖h⁻¹-1‖ ≤ (K*M)/L := (le_div_iff₀ hL).mpr (by simpa [mul_comm] using he')
    simpa [div_mul_eq_mul_div] using this
  have hM : 0 ≤ M := by dsimp [M]; positivity
  constructor
  · exact hh.trans (by nlinarith [show 0 ≤ K/L by positivity])
  · exact hinv.trans (by nlinarith)

theorem principal_majorant_summable
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (σ₀ : ℝ) (hσ₀ : (2 : ℝ) / 3 < σ₀) :
    Summable (fun p : {p : HeightOneSpectrum (RingOfIntegers F) // p ∉ S} =>
      Real.rpow (idealNorm p.val.asIdeal) (-2) +
      Real.rpow (idealNorm p.val.asIdeal) (-1 - σ₀) +
      Real.rpow (idealNorm p.val.asIdeal) (3 - 6 * σ₀)) := by
  have h₂ := summable_exterior_prime_norm_rpow F S 2 (by norm_num)
  have h₁ := summable_exterior_prime_norm_rpow F S (1 + σ₀) (by linarith)
  have h₃ := summable_exterior_prime_norm_rpow F S (6 * σ₀ - 3) (by linarith)
  have he : -(1 + σ₀) = -1 - σ₀ := by ring
  convert (h₂.add h₁).add h₃ using 1 <;>
    simp only [idealNorm, he, neg_sub, neg_neg, Real.rpow_eq_pow]

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.PrincipalProductSpectralProperties
section











open scoped Classical
open Filter
noncomputable section
namespace DedekindZetaZeroFree.PrincipalMellin
private theorem product_analytic {ι : Type} (f : ι → ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (u : ι → ℝ) (hu : Summable u) (hu0 : ∀ i, 0 ≤ u i)
    (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hb : ∀ i z, z ∈ U → ‖f i z - 1‖ ≤ u i) :
    DifferentiableOn ℂ (fun z => ∏' i, f i z) U := by
  have hs := summable_finsetProd_of_summable_nonneg hu0 hu
  have hd : DifferentiableOn ℂ
      (fun z => ∑' T : Finset ι, ∏ i ∈ T, (f i z - 1)) U := by
    apply Complex.differentiableOn_tsum_of_summable_norm hs
    · intro T
      exact DifferentiableOn.fun_finsetProd fun i _ => (hf i).sub_const 1
    · exact hU
    · intro T z hz
      refine (Finset.norm_prod_le _ _).trans ?_
      exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hb i z hz)
  apply hd.congr
  intro z hz
  have hnorm : Summable (fun i => ‖f i z - 1‖) :=
    hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hb i z hz)
  have hh := tprod_one_add (summable_finsetProd_of_summable_norm hnorm)
  simpa using hh
private theorem product_bound {ι : Type} (f : ι → ℂ) (u : ι → ℝ)
    (hu : Summable u) (hu0 : ∀ i, 0 ≤ u i) (hb : ∀ i, ‖f i - 1‖ ≤ u i) :
    ‖∏' i, f i‖ ≤ ∑' T : Finset ι, ∏ i ∈ T, u i := by
  have hnorm : Summable (fun i => ‖f i - 1‖) :=
    hu.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  have heq := tprod_one_add (summable_finsetProd_of_summable_norm hnorm)
  have hs := summable_finsetProd_of_summable_nonneg hu0 hu
  have hbT : ∀ T : Finset ι, ‖∏ i ∈ T, (f i - 1)‖ ≤ ∏ i ∈ T, u i := by
    intro T
    exact (Finset.norm_prod_le _ _).trans
      (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hb i))
  have hsum := hs.of_norm_bounded hbT
  have heq' : (∏' i, f i) = ∑' T : Finset ι, ∏ i ∈ T, (f i - 1) := by simpa using heq
  rw [heq']
  exact (norm_tsum_le_tsum_norm hsum.norm).trans
    (hsum.norm.tsum_le_tsum hbT hs)

end DedekindZetaZeroFree.PrincipalMellin
namespace DedekindZetaZeroFree.PrincipalMellin
open scoped NumberField
open IsDedekindDomain
variable {F : Type} [Field F] [NumberField F]
 def primePlace {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : ActualRecipe S η) (p : ExteriorIdealEuler.PrimeIndex R.A.cS) :
    HeightOneSpectrum (𝓞 F) :=
  ⟨p.val.val, Ideal.isPrime_of_prime p.property, p.val.property.1⟩
 def primeOutside {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : ActualRecipe S η) (p : ExteriorIdealEuler.PrimeIndex R.A.cS) :
    {v : HeightOneSpectrum (𝓞 F) // v ∉ R.A.Sf} := by
  refine ⟨primePlace R p, ?_⟩
  intro hp
  have h := (R.A.exterior_iff ⟨p.val.val, p.val.property.1⟩).mp p.val.property.2
    (primePlace R p) hp
  simp [primePlace] at h
  exact p.property.not_unit (by simpa [h] using (isUnit_one : IsUnit (1 : Ideal (𝓞 F))))
private theorem primeOutside_injective {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : ActualRecipe S η) : Function.Injective (primeOutside R) := by
  intro p q h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun v => v.val.asIdeal) h
private theorem exterior_modulus {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : ActualRecipe S η) (I : R.A.Exterior) : I.val ⊔ R.A.modulus = ⊤ := by
  by_contra h
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal (I.val ⊔ R.A.modulus) h
  have hmod : R.A.modulus ≤ p := le_sup_right.trans hle
  have hp0 : p ≠ ⊥ := ne_bot_of_le_ne_bot R.A.modulus_ne_zero hmod
  let v : HeightOneSpectrum (𝓞 F) := ⟨p, hp.isPrime, hp0⟩
  have hIv : I.val ⊔ p = ⊤ := (R.A.exterior_iff ⟨I.val, I.property.1⟩).mp
    I.property.2 v (R.A.modulus_support v hmod)
  have : (⊤ : Ideal (𝓞 F)) ≤ p := by
    rw [← hIv]; exact sup_le (le_sup_left.trans hle) le_rfl
  exact hp.ne_top (top_unique this)
private theorem local_phases {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : ActualRecipe S η) (p : ExteriorIdealEuler.PrimeIndex R.A.cS) :
    ‖R.target p.val.val‖ = 1 ∧
      ‖R.probe.coefficients.theta (R.probe.coefficients.generator p.val) ^ 6‖ = 1 := by
  constructor
  · exact RayUnitary.ray_character_norm_eq_one F R.A.modulus R.A.modulus_ne_zero
      R.target _ p.val.property.1 (exterior_modulus R p.val)
  · rw [norm_pow, NormalizedProbe.principal_theta_norm R.probe
      ⟨R.probe.coefficients.generator p.val, (R.probe.coefficients.generates p.val).1⟩]
    simp
private theorem local_ne_zero {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : ActualRecipe S η) (p : ExteriorIdealEuler.PrimeIndex R.A.cS)
    (s : ℂ) (hs : (2 / 3 : ℝ) < s.re) : R.localCorrection p s ≠ 0 := by
  have hq : 1 < idealNorm p.val.val := by
    change 1 < (Ideal.absNorm p.val.val : ℝ)
    have h := NumberField.HeightOneSpectrum.one_lt_absNorm (primePlace R p)
    exact_mod_cast h
  have hphase := local_phases R p
  unfold ActualRecipe.localCorrection
  rw [← Complex.ofReal_inv]
  apply Audit.Euler.principalCorrection_ne_zero
  · positivity
  · exact inv_lt_one_of_one_lt₀ hq
  · rw [norm_mul, hphase.1, one_mul, NormalizedProbe.comparisonRealPower_norm _ (by linarith)]
    apply Real.rpow_lt_one_of_one_lt_of_neg hq
    simp only [Complex.neg_re]; linarith
  · rw [norm_mul, hphase.2, one_mul, NormalizedProbe.comparisonRealPower_norm _ (by linarith)]
    apply Real.rpow_lt_one_of_one_lt_of_neg hq
    norm_num [Complex.sub_re, Complex.mul_re]
    linarith

private theorem local_majorized {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : ActualRecipe S η) (a : ℝ) (ha : (2 / 3 : ℝ) < a) :
    ∃ u : ExteriorIdealEuler.PrimeIndex R.A.cS → ℝ,
      Summable u ∧ (∀ p, 0 ≤ u p) ∧
      ∀ p s, a ≤ s.re → ‖R.localCorrection p s - 1‖ ≤ u p := by
  obtain ⟨C, hC, hb⟩ := principal_local_majorant a ha
  let u : ExteriorIdealEuler.PrimeIndex R.A.cS → ℝ := fun p => C *
    ((idealNorm p.val.val) ^ (-2 : ℝ) + (idealNorm p.val.val) ^ (-1 - a) +
      (idealNorm p.val.val) ^ (3 - 6 * a))
  refine ⟨u, ?_, ?_, ?_⟩
  · exact ((principal_majorant_summable F R.A.Sf a ha).comp_injective
      (primeOutside_injective R)).mul_left C
  · intro p
    dsimp [u]
    have hq : 0 ≤ idealNorm p.val.val := by unfold idealNorm; positivity
    positivity
  · intro p s hs
    have hq : 2 ≤ idealNorm p.val.val := by
      change 2 ≤ (Ideal.absNorm p.val.val : ℝ)
      have h := NumberField.HeightOneSpectrum.one_lt_absNorm (primePlace R p)
      exact_mod_cast h
    exact (hb _ hq _ _ (local_phases R p).1 (local_phases R p).2 s hs).1
private theorem local_diff {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : ActualRecipe S η) (p : ExteriorIdealEuler.PrimeIndex R.A.cS) :
    DifferentiableOn ℂ (R.localCorrection p) {s : ℂ | (2 / 3 : ℝ) < s.re} := by
  intro s hs
  change (2 / 3 : ℝ) < s.re at hs
  have hq : 1 < idealNorm p.val.val := by
    change 1 < (Ideal.absNorm p.val.val : ℝ)
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm (primePlace R p)
  have hphase := local_phases R p
  have hD : 1 - R.target p.val.val * comparisonRealPower (idealNorm p.val.val) (-s) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have hh : ‖R.target p.val.val * comparisonRealPower (idealNorm p.val.val) (-s)‖ < 1 := by
      rw [norm_mul, hphase.1, one_mul, NormalizedProbe.comparisonRealPower_norm _ (by linarith)]
      apply Real.rpow_lt_one_of_one_lt_of_neg hq
      simp only [Complex.neg_re]; linarith [hs]
    simp [← h] at hh
  have hE : 1 - R.probe.coefficients.theta (R.probe.coefficients.generator p.val) ^ 6 *
      comparisonRealPower (idealNorm p.val.val) (3 - 6 * s) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have hh : ‖R.probe.coefficients.theta (R.probe.coefficients.generator p.val) ^ 6 *
        comparisonRealPower (idealNorm p.val.val) (3 - 6 * s)‖ < 1 := by
      rw [norm_mul, hphase.2, one_mul, NormalizedProbe.comparisonRealPower_norm _ (by linarith)]
      apply Real.rpow_lt_one_of_one_lt_of_neg hq
      norm_num [Complex.sub_re, Complex.mul_re]
      linarith [hs]
    simp [← h] at hh
  unfold ActualRecipe.localCorrection Audit.Euler.principalCorrection comparisonRealPower
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.div
  · fun_prop
  · fun_prop
  · exact mul_ne_zero hE hD
theorem actual_principal_H_differentiable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : ActualRecipe S η) :
    DifferentiableOn ℂ R.H {s : ℂ | (2 / 3 : ℝ) < s.re} := by
  intro s hs
  change (2 / 3 : ℝ) < s.re at hs
  let a : ℝ := ((2 / 3 : ℝ) + s.re) / 2
  have ha : (2 / 3 : ℝ) < a := by dsimp [a]; linarith [hs]
  have has : a < s.re := by dsimp [a]; linarith [hs]
  let U : Set ℂ := {z : ℂ | a < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨u, hu, hu0, hb⟩ := local_majorized R a ha
  have hd := product_analytic R.localCorrection U hU u hu hu0
    (fun p => (local_diff R p).mono (fun z hz => lt_trans ha hz))
    (fun p z hz => hb p z hz.le)
  exact (hd.differentiableAt (hU.mem_nhds has)).differentiableWithinAt

theorem actual_principal_H_ne_zero {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : ActualRecipe S η) (s : ℂ) (hs : (2 / 3 : ℝ) < s.re) : R.H s ≠ 0 := by
  obtain ⟨u, hu, hu0, hb⟩ := local_majorized R s.re hs
  have hsum : Summable (fun p => ‖R.localCorrection p s - 1‖) :=
    hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hb p s le_rfl)
  have h := tprod_one_add_ne_zero_of_summable
    (f := fun p => R.localCorrection p s - 1)
    (fun p => by simpa using local_ne_zero R p s hs) hsum
  simpa [ActualRecipe.H] using h
theorem actual_principal_H_bound {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : ActualRecipe S η) (a : ℝ) (ha : (2 / 3 : ℝ) < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → ‖R.H s‖ ≤ C := by
  obtain ⟨u, hu, hu0, hb⟩ := local_majorized R a ha
  refine ⟨∑' T : Finset (ExteriorIdealEuler.PrimeIndex R.A.cS), ∏ p ∈ T, u p, ?_, ?_⟩
  · exact tsum_nonneg (fun T => Finset.prod_nonneg (fun p _ => hu0 p))
  · intro s hs
    exact product_bound (fun p => R.localCorrection p s) u hu hu0 (fun p => hb p s hs)

variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

private theorem spectral_full_L_inv_bounded (R : ActualRecipe S η) (a : ℝ) (ha : 1 < a) :
 ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, a ≤ s.re → ‖(R.continuation.L s)⁻¹‖ ≤ M := by
 let coeff : ExteriorIdeal (⊤ : Ideal (𝓞 F)) → ℂ := fun I => R.target I.val
 let M := (3 / 2 : ℝ) * ∑' I : NonzeroIdeal F, (idealNorm I.val) ^ (-a)
 refine ⟨Real.exp M, Real.exp_pos _, ?_⟩
 intro s hs
 have hexp : Complex.exp (HeckeLogProof.eulerLog coeff s) = R.continuation.L s := by
  rw [HeckeLogProof.exp_eulerLog _
   (HeckeLogProof.ray_isCoefficient R.A.modulus R.A.modulus_ne_zero R.target) s (ha.trans_le hs)]
  have hsupport : Function.support (fun I : Ideal (𝓞 F) =>
   R.target I * (Ideal.absNorm I : ℂ) ^ (-s)) ⊆
   {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I ⊔ ⊤ = ⊤} := by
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
  (HeckeLogProof.ray_isCoefficient R.A.modulus R.A.modulus_ne_zero R.target) a ha s hs
 rw [Complex.neg_re]
 exact ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans h
private theorem spectral_L_inv_bounded (R : ActualRecipe S η) (a : ℝ) (ha : 1 < a) :
 ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, a ≤ s.re → ‖(R.L s)⁻¹‖ ≤ M := by
 obtain ⟨M, hM, hb⟩ := spectral_full_L_inv_bounded R a ha
 let u : HeightOneSpectrum (𝓞 F) → ℝ := fun v =>
  (1 - Real.exp (-a * Real.log (idealNorm v.asIdeal)))⁻¹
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
 refine ⟨M * ∏ v ∈ R.A.Sf, u v, mul_pos hM (Finset.prod_pos (fun v hv => hupos v)), ?_⟩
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
   have hn := RayUnitary.ray_character_norm_le_one F R.A.modulus R.A.modulus_ne_zero R.target v.asIdeal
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
   · exact hb s hs
   · exact norm_nonneg _
   · exact (Finset.prod_pos (fun v hv => hupos v)).le
  _ = _ := mul_comm _ _

private theorem spectral_strip_bound (R : ActualRecipe S η) (a b : ℝ) (ha : 1 < a) (hab : a ≤ b) :
 ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Set.Icc a b, ∀ t : ℝ,
  ‖R.G ((r : ℂ) + t * Complex.I)‖ ≤ C / (1 + t ^ 2) := by
 obtain ⟨M, hM, hH⟩ := actual_principal_H_bound R a (by linarith)
 obtain ⟨B, hB, hL⟩ := spectral_L_inv_bounded R a ha
 let C := Real.exp ((b - 5 / 6) ^ 2) * (M * B)
 refine ⟨C, by dsimp [C]; positivity, ?_⟩
 intro r hr t
 have hre : ((r : ℂ) + t * Complex.I).re = r := by simp
 have hg : ‖Complex.exp ((((r : ℂ) + t * Complex.I) - 5 / 6) ^ 2)‖ ≤
  Real.exp ((b - 5 / 6) ^ 2) / (1 + t ^ 2) := by
  rw [Complex.norm_exp]
  have hexp : ((((r : ℂ) + t * Complex.I) - 5 / 6) ^ 2).re =
   (r - 5 / 6) ^ 2 - t ^ 2 := by
   simp [pow_two, Complex.mul_re, Complex.mul_im]
  rw [hexp, Real.exp_sub]
  have hsquare : (r - 5 / 6) ^ 2 ≤ (b - 5 / 6) ^ 2 := by
   nlinarith [hr.1, hr.2]
  apply div_le_div₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr hsquare)
   (by positivity : 0 < 1 + t ^ 2)
  simpa [add_comm] using Real.add_one_le_exp (t ^ 2)
 unfold ActualRecipe.G ActualRecipe.N
 rw [div_eq_mul_inv, norm_mul, norm_mul]
 have hhs := hH ((r : ℂ) + t * Complex.I) (by simpa [hre] using hr.1)
 have hls := hL ((r : ℂ) + t * Complex.I) (by simpa [hre] using hr.1)
 calc
  _ ≤ (Real.exp ((b - 5 / 6) ^ 2) / (1 + t ^ 2)) * M * B := by
   exact mul_le_mul (mul_le_mul hg hhs (norm_nonneg _) (by positivity)) hls
    (norm_nonneg _) (by positivity)
  _ = C / (1 + t ^ 2) := by dsimp [C]; ring

theorem actual_principal_spectral_properties
    (S : SArithmeticData F) (η : RayClassCharacter F S.modulus)
    (R : ActualRecipe S η) :
    AnalyticOnNhd ℂ R.N {s : ℂ | (5999 / 6000 : ℝ) < s.re ∧ s ≠ 1} ∧
    (∀ s ∈ {s : ℂ | (5999 / 6000 : ℝ) < s.re ∧ s ≠ 1}, R.N s ≠ 0) ∧
    DifferentiableOn ℂ R.G {s : ℂ | 1 < s.re} ∧
    (∀ a b : ℝ, 1 < a → a ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Set.Icc a b, ∀ t : ℝ,
        ‖R.G ((r : ℂ) + t * Complex.I)‖ ≤ C / (1 + t ^ 2)) ∧
    (∀ s : ℂ, 1 < s.re → R.L s ≠ 0) := by
  have hexp (s : ℂ) (hs : 1 < s.re) : Complex.exp
      (HeckeLogProof.eulerLog
        (fun I : ExteriorIdeal (⊤ : Ideal (𝓞 F)) => R.target I.val) s) =
      R.continuation.L s := by
    rw [HeckeLogProof.exp_eulerLog _
      (HeckeLogProof.ray_isCoefficient R.A.modulus R.A.modulus_ne_zero R.target) s hs]
    have hsupport : Function.support (fun I : Ideal (𝓞 F) =>
        R.target I * (Ideal.absNorm I : ℂ) ^ (-s)) ⊆
        {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I ⊔ ⊤ = ⊤} := by
      intro I hI
      refine ⟨?_, by simp⟩
      intro hzero
      have hη : R.target I = 0 := (R.target.eq_zero_iff' I).mpr (Or.inl hzero)
      exact hI (by simpa only [hη, zero_mul])
    exact ((hasSum_subtype_iff_of_support_subset hsupport).mpr
      (R.continuation.series s hs)).tsum_eq
  have hLzero (s : ℂ) (hs : 1 < s.re) : R.L s ≠ 0 := by
    apply MellinZeroFree.comparisonPrincipalIncompleteL_ne_zero_of_L_ne_zero
      F R.A R.target R.probe.principal R.continuation s (by linarith)
    rw [← hexp s hs]
    exact Complex.exp_ne_zero _
  have hN : DifferentiableOn ℂ R.N {s : ℂ | (2 / 3 : ℝ) < s.re} :=
    (((differentiable_id.sub_const (5 / 6)).pow 2).cexp.differentiableOn).mul
      (actual_principal_H_differentiable R)
  refine ⟨?_, ?_, ?_, ?_, hLzero⟩
  · have ho : IsOpen {s : ℂ | (2 / 3 : ℝ) < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    exact (hN.analyticOnNhd ho).mono (fun s hs => by dsimp at hs ⊢; linarith [hs.1])
  · intro s hs
    exact mul_ne_zero (Complex.exp_ne_zero _) (actual_principal_H_ne_zero R s (by
      dsimp at hs ⊢; linarith [hs.1]))
  · have hNr : DifferentiableOn ℂ R.N {s : ℂ | 1 < s.re} :=
      hN.mono (fun s hs => by dsimp at hs ⊢; linarith)
    have hL : DifferentiableOn ℂ R.L {s : ℂ | 1 < s.re} := by
      have hP := R.continuation.L_holo.mono (show {s : ℂ | 1 < s.re} ⊆
          {s : ℂ | 0 < s.re ∧ s ≠ 1} from fun s hs => ⟨by
            dsimp at hs ⊢; linarith, by intro h; simp [h] at hs⟩)
      apply hP.mul
      apply DifferentiableOn.fun_finsetProd
      intro v hv
      exact ((((differentiable_id.neg).mul_const
        (Real.log (idealNorm v.asIdeal) : ℂ)).cexp).const_mul
          (R.target v.asIdeal)).differentiableOn.const_sub 1
    exact hNr.div hL (fun s hs => hLzero s hs)
  · exact spectral_strip_bound R

end DedekindZetaZeroFree.PrincipalMellin

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Numerator.RightHalfPlaneBounds
section









namespace DedekindZetaZeroFree.PrincipalNumerator
noncomputable section
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem rightHalfPlane_bound (R : PrincipalMellin.ActualRecipe S η)
    (a : ℝ) (ha : 1 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, a ≤ s.re → ‖R.L s‖ ≤ B := by
  let C := idealAbsoluteSum F a
  have hC : 0 ≤ C := by
    unfold C idealAbsoluteSum
    exact tsum_nonneg (fun I => by unfold idealAbsoluteWeight; split_ifs <;> positivity)
  refine ⟨(C + 1) * 2 ^ R.A.Sf.card, by positivity, ?_⟩
  intro s hs
  have hfull : ‖R.continuation.L s‖ ≤ C :=
    heckeDirichlet_hasSum_norm_le F a ha R.A.modulus R.A.modulus_ne_zero
      R.target s hs _ (R.continuation.series s (ha.trans_le hs))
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
        have hr : 0 < s.re := lt_trans zero_lt_one (ha.trans_le hs)
        nlinarith
      exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (by simpa using hp)
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  change ‖R.continuation.L s * ∏ v ∈ R.A.Sf,
    (1 - R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))‖ ≤ _
  rw [norm_mul, norm_prod]
  have hmask : (∏ v ∈ R.A.Sf,
      ‖1 - R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s)‖) ≤
      2 ^ R.A.Sf.card := by
    simpa using Finset.prod_le_prod₀ (fun v hv => norm_nonneg _) hlocal
  exact mul_le_mul (hfull.trans (by dsimp [C]; linarith)) hmask
    (Finset.prod_nonneg (fun v hv => norm_nonneg _)) (by positivity)

theorem rightHalfPlane_reciprocal_bound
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

end
end DedekindZetaZeroFree.PrincipalNumerator

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.AbsoluteDigitSeries
section








open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.CRTAbsoluteSeries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {F : Type} [Field F] [NumberField F]

abbrev ExteriorIndex (A : SArithmeticData F) :=
  ExteriorSquarefreeIdeal A.cS × A.Exterior × A.Exterior × A.Exterior

private theorem generator_quotient_norm
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A) (I : A.Exterior) :
    (FiniteTransform.exteriorNorm A.R.toSubring (D.generator I) : ℝ) =
      A.exteriorNorm I := by
  change (Nat.card (A.R ⧸ Ideal.span {D.generator I}) : ℝ) = _
  rw [(D.generates I).2, A.exteriorResidue_card]
  rfl

private theorem product_quotient_norm
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) :
    (FiniteTransform.exteriorNorm A.R.toSubring (D.generator c.val * D.generator n ^ 3) : ℝ) =
      A.exteriorNorm c.val * A.exteriorNorm n ^ 3 := by
  let I := ExteriorIdealEuler.mul c.val (ExteriorIdealEuler.pow n 3)
  have he : Ideal.span {D.generator c.val * D.generator n ^ 3} = A.extendIdeal I := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
      (D.generates c.val).2, (D.generates n).2]
    change Ideal.map (algebraMap (𝓞 F) A.R) c.val.val *
      Ideal.map (algebraMap (𝓞 F) A.R) n.val ^ 3 =
      Ideal.map (algebraMap (𝓞 F) A.R) (c.val.val * n.val ^ 3)
    rw [Ideal.map_mul, Ideal.map_pow]
  change (Nat.card (A.R ⧸ Ideal.span {D.generator c.val * D.generator n ^ 3}) : ℝ) = _
  rw [he, A.exteriorResidue_card]
  change (Ideal.absNorm (c.val.val * n.val ^ 3) : ℝ) = _
  simp only [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow]
  rfl

private theorem finiteCoefficient_bound
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus)
    (hS : A.ContainsTraceBadPlaces) (G : A.GaussCorrectionOutput σ η hS)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS G)
    (c : ExteriorSquarefreeIdeal A.cS) (n s : A.Exterior) (h : A.R) :
    ‖comparisonPoissonFiniteCoefficient F A D c n s h‖ ≤
      A.exteriorNorm s * (A.exteriorNorm c.val * A.exteriorNorm n ^ 3) := by
  let a := D.generator c.val * D.generator n ^ 3
  have ha : a ≠ 0 := mul_ne_zero (D.generates c.val).1 (pow_ne_zero _ (D.generates n).1)
  letI := D.finiteResidue (D.generator s) (D.generates s).1
  letI := D.finiteResidue a ha
  have hb := FiniteTransform.finiteCoefficient_norm_le A.R.toSubring
    (D.generator s) a h (D.character (D.generator s)) (D.character a)
    D.additiveCharacter (fun x => by rw [hD.additive_recipe]; exact Circle.norm_coe _)
  change ‖FiniteTransform.finiteCoefficient A.R.toSubring (D.generator s) a h
    (D.character (D.generator s)) (D.character a) D.additiveCharacter‖ ≤ _
  convert hb using 1
  rw [generator_quotient_norm A D s, product_quotient_norm A D c n]

private theorem realPower_norm (q : ℝ) (hq : 0 < q) (s : ℂ) :
    ‖comparisonRealPower q s‖ = q ^ s.re := by
  rw [comparisonRealPower, Complex.norm_exp, Real.rpow_def_of_pos hq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [mul_comm]

 def fixedMajorant (A : SArithmeticData F) (ξ w z : ℂ) (i : ExteriorIndex A) : ℝ :=
  A.exteriorNorm i.1.val ^ (1 / 2 - ξ.re) *
    (A.exteriorNorm i.2.1 ^ (2 - 3 * ξ.re) *
      (A.exteriorNorm i.2.2.1 ^ (1 - w.re) * A.exteriorNorm i.2.2.2 ^ (-6 * z.re)))

private theorem summand_bound
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus)
    (hS : A.ContainsTraceBadPlaces) (G : A.GaussCorrectionOutput σ η hS)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS G)
    (u : A.R) (ξ w z : ℂ) (i : ExteriorIndex A) :
    ‖comparisonEulerPoissonSummand F A D u ξ w z i.1 i.2.1 i.2.2.1 i.2.2.2‖ ≤
      fixedMajorant A ξ w z i := by
  have hg : ‖D.gammaTwo i.1‖ ≤ 1 := by
    rw [hD.gammaTwo_recipe]
    exact NormalizedProbe.PrincipalData.norm_idealGauss_le_one A σ hS _ _ _ _
  have ht : ‖D.theta (D.generator i.1.val * D.generator i.2.1 ^ 3)‖ = 1 := by
    rw [hD.theta_recipe _ (mul_ne_zero (D.generates _).1 (pow_ne_zero _ (D.generates _).1))]
    exact Circle.norm_coe _
  have hf := finiteCoefficient_bound A D σ η hS G hD i.1 i.2.1 i.2.2.1
    (u * D.generator i.2.2.2 ^ 6)
  have he1 : (-1 / 2 - ξ).re = -1 / 2 - ξ.re := by
    norm_num [Complex.sub_re, Complex.neg_re, Complex.div_re, Complex.normSq]
  have he2 : (-1 - 3 * ξ).re = -1 - 3 * ξ.re := by
    norm_num [Complex.sub_re, Complex.neg_re, Complex.mul_re]
  have he3 : (-w).re = -w.re := Complex.neg_re w
  have he4 : (-6 * z).re = -6 * z.re := by
    norm_num [Complex.neg_re, Complex.mul_re]
  unfold comparisonEulerPoissonSummand
  simp only [norm_mul, ht, mul_one, realPower_norm _ (A.exteriorNorm_pos _),
    he1, he2, he3, he4]
  calc
    _ ≤ 1 * (A.exteriorNorm i.2.2.1 * (A.exteriorNorm i.1.val * A.exteriorNorm i.2.1 ^ 3)) *
        A.exteriorNorm i.1.val ^ (-1 / 2 - ξ.re) *
        A.exteriorNorm i.2.1 ^ (-1 - 3 * ξ.re) *
        A.exteriorNorm i.2.2.1 ^ (-w.re) * A.exteriorNorm i.2.2.2 ^ (-6 * z.re) := by
      gcongr <;> exact (Real.rpow_pos_of_pos (A.exteriorNorm_pos _) _).le
    _ = fixedMajorant A ξ w z i := by
      unfold fixedMajorant
      rw [show 1 / 2 - ξ.re = 1 + (-1 / 2 - ξ.re) by ring,
        show 2 - 3 * ξ.re = (3 : ℝ) + (-1 - 3 * ξ.re) by ring,
        show 1 - w.re = 1 + (-w.re) by ring]
      rw [Real.rpow_add (A.exteriorNorm_pos _), Real.rpow_add (A.exteriorNorm_pos _),
        Real.rpow_add (A.exteriorNorm_pos _)]
      rw [Real.rpow_one, Real.rpow_one,
        show (A.exteriorNorm i.2.1) ^ (3 : ℝ) = (A.exteriorNorm i.2.1) ^ (3 : ℕ) from
          Real.rpow_natCast _ 3]
      ring

private theorem fixedMajorant_summable
    (A : SArithmeticData F) (ξ w z : ℂ) (hξ : 4 < ξ.re) (hw : 4 < w.re) (hz : 2 < z.re) :
    Summable (fixedMajorant A ξ w z) := by
  have hc : Summable (fun c : ExteriorSquarefreeIdeal A.cS =>
      A.exteriorNorm c.val ^ (1 / 2 - ξ.re)) := by
    have H := (ProbeExteriorIdealCount.ideal_norm_summable F A.cS (ξ.re - 1 / 2)
      (by linarith)).subtype (fun c : A.Exterior => Squarefree c.val)
    change Summable (fun c : ExteriorSquarefreeIdeal A.cS =>
      A.exteriorNorm c.val ^ (-(ξ.re - 1 / 2))) at H
    convert H using 1
    ext c
    congr 1
    ring
  have hn : Summable (fun n : A.Exterior => A.exteriorNorm n ^ (2 - 3 * ξ.re)) := by
    convert ProbeExteriorIdealCount.ideal_norm_summable F A.cS (3 * ξ.re - 2)
      (by linarith) using 1
    ext n
    congr 1
    ring
  have hs : Summable (fun s : A.Exterior => A.exteriorNorm s ^ (1 - w.re)) := by
    convert ProbeExteriorIdealCount.ideal_norm_summable F A.cS (w.re - 1)
      (by linarith) using 1
    ext s
    congr 1
    ring
  have hr : Summable (fun r : A.Exterior => A.exteriorNorm r ^ (-6 * z.re)) := by
    convert ProbeExteriorIdealCount.ideal_norm_summable F A.cS (6 * z.re)
      (by linarith) using 1
    ext r
    congr 1
    ring
  have hnonneg : ∀ (I : A.Exterior) (t : ℝ), 0 ≤ A.exteriorNorm I ^ t :=
    fun I t => (Real.rpow_pos_of_pos (A.exteriorNorm_pos I) t).le
  have Hsr := hs.mul_of_nonneg hr (fun s => hnonneg s _) (fun r => hnonneg r _)
  have Hnsr := hn.mul_of_nonneg Hsr (fun n => hnonneg n _)
    (fun i => mul_nonneg (hnonneg i.1 _) (hnonneg i.2 _))
  exact hc.mul_of_nonneg Hnsr (fun c => hnonneg c.val _)
    (fun i => mul_nonneg (hnonneg i.1 _)
      (mul_nonneg (hnonneg i.2.1 _) (hnonneg i.2.2 _)))

section FixedFrequency

variable (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
variable (hCl : Subsingleton (ClassGroup A.R)) (σ : F →+* ℂ)
variable (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
variable (G : A.GaussCorrectionOutput σ η hS)
variable (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS G)
variable (Iu : A.Exterior) (u : A.R) (hu : A.Generates Iu u)
variable (hu_allowed : A.IsAllowed G.B (WeightedFiniteCoefficient.fieldUnit A u hu.1))
variable (hsixthfree : ∀ p : WeightedFiniteCoefficient.ExteriorPrime A,
  idealPrimeExponent p.val.asIdeal Iu.val ≤ 5)
variable (ξ w z : ℂ) (hξ : 4 < ξ.re) (hw : 4 < w.re) (hz : 2 < z.re)

include hCl σ η hS G hD Iu hu hu_allowed hsixthfree hξ hw hz in

theorem weightedSummand_summable :
    Summable (fun i : ExteriorIndex A =>
      ‖comparisonEulerPoissonSummand F A D u ξ w z
        i.1 i.2.1 i.2.2.1 i.2.2.2‖) := by
  exact (fixedMajorant_summable A ξ w z hξ hw hz).of_nonneg_of_le
    (fun i => norm_nonneg _) (summand_bound A D σ η hS G hD u ξ w z)

end FixedFrequency

end
end DedekindZetaZeroFree.CRTAbsoluteSeries

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.CoefficientFactorization
section







open scoped NumberField Classical
open IsDedekindDomain

noncomputable section
namespace DedekindZetaZeroFree.CRTEulerSeparation
set_option autoImplicit false

open LocalFiniteSums CorrectionFactors

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}
variable {C : A.GeneralArithmeticContext σ η hS}

def localCoefficient (C : A.GeneralArithmeticContext σ η hS) (U : Frequency C)
    (p : ExteriorPrime A) (e l k m : ℕ) : ℂ :=
  gammaTwo C p ^ e * vartheta C p ^ (e + 3 * l) *
    (U.theta p).val ^ ((k : ℤ) - (e : ℤ) - 3 * (l : ℤ)) *
    Ctk C p (e + 3 * l) k ((U.j p).val + 6 * m)

private theorem power_generates (p : ExteriorPrime A) (n : ℕ) :
    A.Generates (powerIdeal p n) (generator C p ^ n) := by
  refine ⟨pow_ne_zero _ (generator_generates C p).1, ?_⟩
  rw [← Ideal.span_singleton_pow, (generator_generates C p).2]
  exact (Ideal.map_pow _ _ _).symm
private theorem exponent_power (p q : ExteriorPrime A) (n : ℕ) :
    idealPrimeExponent q.val.asIdeal (powerIdeal p n).val = if q = p then n else 0 := by
  change (UniqueFactorizationMonoid.normalizedFactors (p.val.asIdeal ^ n)).count q.val.asIdeal = _
  rw [UniqueFactorizationMonoid.normalizedFactors_pow]
  simp only [UniqueFactorizationMonoid.normalizedFactors_irreducible p.val.irreducible,
    Multiset.count_nsmul, Multiset.count_singleton]
  by_cases h : q = p
  · simp [h]
  · have h' : q.val.asIdeal ≠ p.val.asIdeal := fun hh => h (Subtype.ext (HeightOneSpectrum.asIdeal_injective hh))
    simp [h, h', Ne.symm h']
private theorem power_allowed (p : ExteriorPrime A) (n : ℕ) :
    A.IsAllowed C.correction.B
      (WeightedFiniteCoefficient.fieldUnit A (generator C p ^ n) (power_generates p n).1) := by
  have he : WeightedFiniteCoefficient.fieldUnit A (generator C p ^ n) (power_generates p n).1 =
      WeightedFiniteCoefficient.fieldUnit A (generator C p) (generator_generates C p).1 ^ n := by
    apply Units.ext
    simp [WeightedFiniteCoefficient.fieldUnit]
  rw [he, SArithmeticData.IsAllowed, map_pow]
  exact C.correction.B.pow_mem (generator_allowed C p) n
private theorem local_unit_one (p : ExteriorPrime A) (n : ℕ) :
    MaskedQuotientCRT.localUnitPart C p (powerIdeal p n) (generator C p ^ n)
      (power_generates p n) = 1 := by
  apply Units.ext
  apply Subtype.ext
  rw [MaskedQuotientCRT.localUnitPart_spec]
  have hπ : (generator C p : F) ≠ 0 := by exact_mod_cast (generator_generates C p).1
  have hu : uniformizer C p ≠ 0 := (map_ne_zero (algebraMap F (LocalField p))).mpr hπ
  have hu' : algebraMap F (LocalField p) (generator C p : F) ≠ 0 := hu
  simp [MaskedQuotientCRT.primeExponent, exponent_power, uniformizer, map_pow, hπ, hu']
private theorem prime_sum_eq (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (p : ExteriorPrime A) (t k J : ℕ) :
    GlobalPairCancel.primePowerSum A D (generator C p) (generator_generates C p).1 t k J =
      Ctk C p t k J := by
  have hrec : GlobalPairCancel.HasArithmeticRecipes A σ hS C.correction.B D := by
    exact ⟨fun I => ⟨WeightedFiniteCoefficient.fieldUnit A _ (D.generates I).1,
      rfl, hD.generator_allowed I⟩, hD.character_recipe, hD.additive_recipe, hD.gammaTwo_recipe⟩
  have hc := hrec.coefficient_prime_power_crt A σ η hS C.correction.B D C
    (powerIdeal p k) (powerIdeal p t) (powerIdeal p J)
    (generator C p ^ k) (generator C p ^ t) (generator C p ^ J)
    (power_generates p k) (power_generates p t) (power_generates p J)
    (power_allowed p k) (power_allowed p t) {p}
    (fun q hq => by
      simp only [MaskedQuotientCRT.primeExponent, exponent_power, ne_eq,
        Finset.mem_singleton] at hq ⊢
      split_ifs at hq with h <;> simp_all)
    (fun q hq => by
      simp only [MaskedQuotientCRT.primeExponent, exponent_power, ne_eq,
        Finset.mem_singleton] at hq ⊢
      split_ifs at hq with h <;> simp_all)
    (fun q hq => by
      simp only [MaskedQuotientCRT.primeExponent, exponent_power, ne_eq,
        Finset.mem_singleton] at hq ⊢
      split_ifs at hq with h <;> simp_all)
  simpa [GlobalPairCancel.primePowerSum, MaskedQuotientCRT.primeExponent,
    exponent_power, local_unit_one, CompatiblePrimeRawLocal.R_one_eq_Ctk] using hc
private theorem theta_prime (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (p : ExteriorPrime A) : D.theta (D.generator (primeIdeal p)) = vartheta C p := by
  rw [hD.theta_recipe _ (D.generates _).1]
  change WeightedFiniteCoefficient.Proof.thetaHom A
    (A.correctionTheta C.correction.Λ C.correction.G C.correction.η_id)
    (WeightedFiniteCoefficient.fieldUnit A _ _) = _
  rw [WeightedFiniteCoefficient.Proof.theta_associated A _ C.correction.theta_unit
    _ _ (D.generates _).1 (generator_generates C p).1
    ((D.generates _).2.trans (generator_generates C p).2.symm)]
  rfl
private theorem theta_split (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (c n : A.Exterior) (P : Finset (ExteriorPrime A))
    (hc : ∀ p, p ∉ P → idealPrimeExponent p.val.asIdeal c.val = 0)
    (hn : ∀ p, p ∉ P → idealPrimeExponent p.val.asIdeal n.val = 0) :
    D.theta (D.generator c * D.generator n ^ 3) = ∏ p ∈ P,
      vartheta C p ^ (idealPrimeExponent p.val.asIdeal c.val +
        3 * idealPrimeExponent p.val.asIdeal n.val) := by
  have ht : D.theta (D.generator c * D.generator n ^ 3) =
      D.theta (D.generator c) * D.theta (D.generator n) ^ 3 := by
    rw [hD.theta_recipe _ (mul_ne_zero (D.generates _).1 (pow_ne_zero _ (D.generates _).1)),
      hD.theta_recipe _ (D.generates _).1, hD.theta_recipe _ (D.generates _).1]
    change WeightedFiniteCoefficient.Proof.thetaHom A _ (WeightedFiniteCoefficient.fieldUnit A _ _) =
      WeightedFiniteCoefficient.Proof.thetaHom A _ (WeightedFiniteCoefficient.fieldUnit A _ _) *
        WeightedFiniteCoefficient.Proof.thetaHom A _ (WeightedFiniteCoefficient.fieldUnit A _ _) ^ 3
    rw [WeightedFiniteCoefficient.Proof.fieldUnit_mul A _ _ (D.generates c).1
      (pow_ne_zero _ (D.generates n).1), map_mul]
    congr 1
    have he : WeightedFiniteCoefficient.fieldUnit A (D.generator n ^ 3)
        (pow_ne_zero _ (D.generates n).1) =
        WeightedFiniteCoefficient.fieldUnit A (D.generator n) (D.generates _).1 ^ 3 := by
      apply Units.ext
      simp [WeightedFiniteCoefficient.fieldUnit]
    rw [he, map_pow]
  rw [ht, WeightedFiniteCoefficient.Proof.theta_factor A D σ η hS C.correction hD c P
    (WeightedFiniteCoefficient.Proof.support_factor A c P hc),
    WeightedFiniteCoefficient.Proof.theta_factor A D σ η hS C.correction hD n P
    (WeightedFiniteCoefficient.Proof.support_factor A n P hn),
    ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  change D.theta (D.generator (primeIdeal p)) ^ _ *
    (D.theta (D.generator (primeIdeal p)) ^ _) ^ 3 = _
  rw [theta_prime D hD p, ← pow_mul, ← pow_add, Nat.mul_comm]

private theorem phase_eq (U : Frequency C) (p : ExteriorPrime A) :
    (U.theta p).val = GlobalPairCancel.frequencyTheta A σ (primeIdeal p) (U.unitPart p) := by
  change A.sexticResiduePowerChar σ (primeIdeal p) 1
    (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) (U.unitPart p)) = _
  unfold SArithmeticData.sexticResiduePowerChar
  rw [show SArithmeticData.sexticExponent 1 = 1 by decide, pow_one]
  unfold GlobalPairCancel.frequencyTheta SArithmeticData.sexticResidue SArithmeticData.residueValue
  have hx := (U.unitPart_spec p).2
  rw [← hx.unit_spec, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
  rfl

theorem finite_coefficient_factorization (U : Frequency C)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (c : ExteriorSquarefreeIdeal A.cS) (n s r : A.Exterior)
    (P : Finset (ExteriorPrime A))
    (hsupport : ∀ p : ExteriorPrime A, p ∉ P →
      idealPrimeExponent p.val.asIdeal c.val.val = 0 ∧
      idealPrimeExponent p.val.asIdeal n.val = 0 ∧
      idealPrimeExponent p.val.asIdeal s.val = 0 ∧
      idealPrimeExponent p.val.asIdeal r.val = 0 ∧
      idealPrimeExponent p.val.asIdeal U.ideal.val = 0) :
    D.gammaTwo c * D.theta (D.generator c.val * D.generator n ^ 3) *
      comparisonPoissonFiniteCoefficient F A D c n s (U.u * D.generator r ^ 6) =
        ∏ p ∈ P, localCoefficient C U p
          (idealPrimeExponent p.val.asIdeal c.val.val)
          (idealPrimeExponent p.val.asIdeal n.val)
          (idealPrimeExponent p.val.asIdeal s.val)
          (idealPrimeExponent p.val.asIdeal r.val) := by
  let emb : ExteriorPrime A ↪ HeightOneSpectrum (𝓞 F) :=
    ⟨Subtype.val, Subtype.val_injective⟩
  let Q := P.map emb
  let E : P ≃ Q := Finset.equivMap emb P
  let ep : Q → ExteriorPrime A := fun v => (E.symm v).val
  have hep : ∀ v : Q, (ep v).val = v.val := by
    intro v
    exact congrArg Subtype.val (E.apply_symm_apply v)
  have hrec : GlobalPairCancel.HasArithmeticRecipes A σ hS C.correction.B D := by
    exact ⟨fun I => ⟨WeightedFiniteCoefficient.fieldUnit A _ (D.generates I).1,
      rfl, hD.generator_allowed I⟩, hD.character_recipe, hD.additive_recipe, hD.gammaTwo_recipe⟩
  have hfac : ∀ I ∈ ({c.val, n, s, r, U.ideal} : Finset A.Exterior),
      I.val = ∏ v : Q, v.val.asIdeal ^ idealPrimeExponent v.val.asIdeal I.val := by
    intro I hI
    have hs : ∀ p : ExteriorPrime A, p ∉ P → idealPrimeExponent p.val.asIdeal I.val = 0 := by
      intro p hp
      have ht := hsupport p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hI
      rcases hI with rfl | rfl | rfl | rfl | rfl
      · exact ht.1
      · exact ht.2.1
      · exact ht.2.2.1
      · exact ht.2.2.2.1
      · exact ht.2.2.2.2
    have hr := WeightedFiniteCoefficient.Proof.support_factor A I P hs
    refine hr.trans ?_
    rw [← Finset.prod_coe_sort]
    apply Fintype.prod_equiv E
    intro v
    rfl
  have hsix : ∀ v : HeightOneSpectrum (𝓞 F), idealPrimeExponent v.asIdeal U.ideal.val ≤ 5 := by
    intro v
    by_cases hz : idealPrimeExponent v.asIdeal U.ideal.val = 0
    · simp [hz]
    · have hd : v.asIdeal ∣ U.ideal.val := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
        (Multiset.count_ne_zero.mp hz)
      have hv : v.asIdeal ⊔ A.cS = ⊤ := by
        apply top_unique
        rw [← U.ideal.property.2]
        exact sup_le_sup_right (Ideal.dvd_iff_le.mp hd) _
      have hh : idealPrimeExponent v.asIdeal U.ideal.val < 6 := U.sixthFree ⟨v, hv⟩
      omega
  have hraw := (GlobalPairCancel.global_pair_cancel A C.classGroup_trivial σ η hS C.correction D hrec
    c n s r U.ideal U.u U.generates (WeightedFiniteCoefficient.fieldUnit A U.u U.generates.1)
    rfl U.allowed hsix Q
    (fun v => primeIdeal (ep v)) (fun v => congrArg HeightOneSpectrum.asIdeal (hep v))
    (fun v => generator C (ep v)) (fun v => generator_generates C (ep v))
    (fun v => WeightedFiniteCoefficient.fieldUnit A _ (generator_generates C (ep v)).1)
    (fun v => rfl) (fun v => generator_allowed C (ep v)) hfac
    (fun v => U.unitPart (ep v))
    (fun v => by simpa only [← hep v, Frequency.j] using (U.unitPart_spec (ep v)).1)
    (fun v => (U.unitPart_spec (ep v)).2)).2
  have hrawP : D.gammaTwo c * comparisonPoissonFiniteCoefficient F A D c n s
      (U.u * D.generator r ^ 6) = ∏ p ∈ P,
      gammaTwo C p ^ idealPrimeExponent p.val.asIdeal c.val.val *
      (U.theta p).val ^ ((idealPrimeExponent p.val.asIdeal s.val : ℤ) -
        (idealPrimeExponent p.val.asIdeal c.val.val + 3 * idealPrimeExponent p.val.asIdeal n.val : ℕ)) *
      Ctk C p (idealPrimeExponent p.val.asIdeal c.val.val + 3 * idealPrimeExponent p.val.asIdeal n.val)
        (idealPrimeExponent p.val.asIdeal s.val)
        (idealPrimeExponent p.val.asIdeal U.ideal.val + 6 * idealPrimeExponent p.val.asIdeal r.val) := by
    refine hraw.trans ?_
    symm
    rw [← Finset.prod_coe_sort P]
    apply Fintype.prod_equiv E
    intro v
    dsimp only
    have hEv : (E v).val = v.val.val := by
      rw [← hep (E v)]
      simp [ep]
    simp only [hEv, ep, Equiv.symm_apply_apply, prime_sum_eq D hD, phase_eq U, gammaTwo]
  rw [show D.gammaTwo c * D.theta (D.generator c.val * D.generator n ^ 3) *
      comparisonPoissonFiniteCoefficient F A D c n s (U.u * D.generator r ^ 6) =
      (D.gammaTwo c * comparisonPoissonFiniteCoefficient F A D c n s (U.u * D.generator r ^ 6)) *
        D.theta (D.generator c.val * D.generator n ^ 3) by ring,
    hrawP, theta_split D hD c.val n P (fun p hp => (hsupport p hp).1)
      (fun p hp => (hsupport p hp).2.1), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  unfold localCoefficient
  dsimp only [Frequency.j]
  rw [show (idealPrimeExponent p.val.asIdeal s.val : ℤ) -
      (idealPrimeExponent p.val.asIdeal c.val.val + 3 * idealPrimeExponent p.val.asIdeal n.val : ℕ) =
      (idealPrimeExponent p.val.asIdeal s.val : ℤ) -
        (idealPrimeExponent p.val.asIdeal c.val.val : ℤ) -
        3 * (idealPrimeExponent p.val.asIdeal n.val : ℤ) by push_cast; ring]
  ring

theorem norm_weights_factorization
    (c : ExteriorSquarefreeIdeal A.cS) (n s r : A.Exterior)
    (P : Finset (ExteriorPrime A))
    (hsupport : ∀ p : ExteriorPrime A, p ∉ P →
      idealPrimeExponent p.val.asIdeal c.val.val = 0 ∧
      idealPrimeExponent p.val.asIdeal n.val = 0 ∧
      idealPrimeExponent p.val.asIdeal s.val = 0 ∧
      idealPrimeExponent p.val.asIdeal r.val = 0)
    (ξ w z : ℂ) :
    comparisonRealPower (A.exteriorNorm c.val) (-1 / 2 - ξ) *
      comparisonRealPower (A.exteriorNorm n) (-1 - 3 * ξ) *
      comparisonRealPower (A.exteriorNorm s) (-w) *
      comparisonRealPower (A.exteriorNorm r) (-6 * z) =
        ∏ p ∈ P, qPower p
          (-(idealPrimeExponent p.val.asIdeal c.val.val : ℂ) * (1 / 2 + ξ) -
            (idealPrimeExponent p.val.asIdeal n.val : ℂ) * (1 + 3 * ξ) -
            (idealPrimeExponent p.val.asIdeal s.val : ℂ) * w -
            6 * (idealPrimeExponent p.val.asIdeal r.val : ℂ) * z) := by
  have fc := WeightedFiniteCoefficient.Proof.support_factor A c.val P
    (fun p hp => (hsupport p hp).1)
  have fn := WeightedFiniteCoefficient.Proof.support_factor A n P
    (fun p hp => (hsupport p hp).2.1)
  have fs := WeightedFiniteCoefficient.Proof.support_factor A s P
    (fun p hp => (hsupport p hp).2.2.1)
  have fr := WeightedFiniteCoefficient.Proof.support_factor A r P
    (fun p hp => (hsupport p hp).2.2.2)
  rw [WeightedFiniteCoefficient.Proof.power_factor A c.val P fc (-1 / 2 - ξ),
    WeightedFiniteCoefficient.Proof.power_factor A n P fn (-1 - 3 * ξ),
    WeightedFiniteCoefficient.Proof.power_factor A s P fs (-w),
    WeightedFiniteCoefficient.Proof.power_factor A r P fr (-6 * z)]
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  simp only [qPower, LocalFiniteSums.Q, comparisonRealPower, LocalFiniteSums.primeIdeal,
    WeightedFiniteCoefficient.primeIdeal]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

theorem weighted_summand_factorization (U : Frequency C)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (c : ExteriorSquarefreeIdeal A.cS) (n s r : A.Exterior)
    (P : Finset (ExteriorPrime A))
    (hsupport : ∀ p : ExteriorPrime A, p ∉ P →
      idealPrimeExponent p.val.asIdeal c.val.val = 0 ∧
      idealPrimeExponent p.val.asIdeal n.val = 0 ∧
      idealPrimeExponent p.val.asIdeal s.val = 0 ∧
      idealPrimeExponent p.val.asIdeal r.val = 0 ∧
      idealPrimeExponent p.val.asIdeal U.ideal.val = 0)
    (ξ w z : ℂ) :
    comparisonEulerPoissonSummand F A D U.u ξ w z c n s r =
      ∏ p ∈ P, localCoefficient C U p
        (idealPrimeExponent p.val.asIdeal c.val.val)
        (idealPrimeExponent p.val.asIdeal n.val)
        (idealPrimeExponent p.val.asIdeal s.val)
        (idealPrimeExponent p.val.asIdeal r.val) *
        qPower p
          (-(idealPrimeExponent p.val.asIdeal c.val.val : ℂ) * (1 / 2 + ξ) -
            (idealPrimeExponent p.val.asIdeal n.val : ℂ) * (1 + 3 * ξ) -
            (idealPrimeExponent p.val.asIdeal s.val : ℂ) * w -
            6 * (idealPrimeExponent p.val.asIdeal r.val : ℂ) * z) := by
  have hnorm := norm_weights_factorization c n s r P
    (fun p hp => ⟨(hsupport p hp).1, (hsupport p hp).2.1,
      (hsupport p hp).2.2.1, (hsupport p hp).2.2.2.1⟩) ξ w z
  unfold comparisonEulerPoissonSummand
  rw [finite_coefficient_factorization U D hD c n s r P hsupport]
  simpa only [← Finset.prod_mul_distrib, mul_assoc] using
    congrArg (fun v : ℂ => (∏ p ∈ P, localCoefficient C U p
      (idealPrimeExponent p.val.asIdeal c.val.val)
      (idealPrimeExponent p.val.asIdeal n.val)
      (idealPrimeExponent p.val.asIdeal s.val)
      (idealPrimeExponent p.val.asIdeal r.val)) * v) hnorm

theorem series_summable (U : Frequency C)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (ξ w z : ℂ) (hξ : 4 < ξ.re) (hw : 4 < w.re) (hz : 2 < z.re) :
    Summable (fun i : CRTAbsoluteSeries.ExteriorIndex A =>
      ‖comparisonEulerPoissonSummand F A D U.u ξ w z
        i.1 i.2.1 i.2.2.1 i.2.2.2‖) := by
  exact CRTAbsoluteSeries.weightedSummand_summable A D C.classGroup_trivial σ η hS
    C.correction hD U.ideal U.u U.generates U.allowed
    (fun p => by have h := U.sixthFree p; omega) ξ w z hξ hw hz

namespace EulerIndex
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
def primeEquiv : LocalFiniteSums.ExteriorPrime A ≃ ExteriorEulerPrimeIndex.exteriorPrimeRawIndex A.cS where
  toFun p := ⟨⟨p.val.asIdeal, p.val.ne_bot, p.property⟩, p.val.prime⟩
  invFun p := ⟨⟨p.val.val, Ideal.isPrime_of_prime p.property, p.property.ne_zero⟩, p.val.property.2⟩
  left_inv p := rfl
  right_inv p := rfl

def idealEquiv : A.Exterior ≃ (LocalFiniteSums.ExteriorPrime A →₀ ℕ) :=
  (ExteriorEulerPrimeIndex.exponentEquiv A.cS).trans (Finsupp.domCongr (primeEquiv A).symm).toEquiv
theorem idealEquiv_apply (I : A.Exterior) (p : LocalFiniteSums.ExteriorPrime A) :
    idealEquiv A I p = idealPrimeExponent p.val.asIdeal I.val := by
  rfl

theorem squarefree_iff (I : A.Exterior) :
    Squarefree I.val ↔ ∀ p : LocalFiniteSums.ExteriorPrime A, idealEquiv A I p ≤ 1 := by
  rw [UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors I.property.1,
    Multiset.nodup_iff_count_le_one]
  constructor
  · intro h p
    exact h p.val.asIdeal
  · intro h q
    by_cases hq : q ∈ UniqueFactorizationMonoid.normalizedFactors I.val
    · have hp := UniqueFactorizationMonoid.prime_of_normalized_factor q hq
      have hc : q ⊔ A.cS = ⊤ := by
        apply top_unique
        rw [← I.property.2]
        exact sup_le_sup_right (Ideal.dvd_iff_le.mp
          (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq)) _
      exact h ⟨⟨q, Ideal.isPrime_of_prime hp, hp.ne_zero⟩, hc⟩
    · simp [Multiset.count_eq_zero_of_notMem hq]

variable {P : Type} [DecidableEq P]
def zipEquiv : (P →₀ ℕ) × (P →₀ ℕ) × (P →₀ ℕ) × (P →₀ ℕ) ≃
    (P →₀ FinsuppEulerProduct.Digit) where
  toFun v := Finsupp.onFinset (v.1.support ∪ v.2.1.support ∪ v.2.2.1.support ∪ v.2.2.2.support)
    (fun p => (v.1 p, v.2.1 p, v.2.2.1 p, v.2.2.2 p)) (by
      intro p hp
      contrapose! hp
      simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or] at hp
      simp only [not_not] at hp
      simp [hp.1.1.1, hp.1.1.2, hp.1.2, hp.2])
  invFun d := (d.mapRange Prod.fst rfl, d.mapRange (fun δ => δ.2.1) rfl,
    d.mapRange (fun δ => δ.2.2.1) rfl, d.mapRange (fun δ => δ.2.2.2) rfl)
  left_inv v := by
    rcases v with ⟨c,n,s,r⟩
    simp only [Prod.mk.injEq]
    repeat' constructor
    all_goals ext p; rfl
  right_inv d := by ext p <;> rfl

def allIndexEquiv : (A.Exterior × A.Exterior × A.Exterior × A.Exterior) ≃
    (LocalFiniteSums.ExteriorPrime A →₀ FinsuppEulerProduct.Digit) :=
  (Equiv.prodCongr (idealEquiv A)
    (Equiv.prodCongr (idealEquiv A) (Equiv.prodCongr (idealEquiv A) (idealEquiv A)))).trans zipEquiv

def indexEquiv : CRTAbsoluteSeries.ExteriorIndex A ≃
    {d : LocalFiniteSums.ExteriorPrime A →₀ FinsuppEulerProduct.Digit // ∀ p, (d p).1 ≤ 1} :=
  Equiv.prodSubtypeFstEquivSubtypeProd.symm.trans
    ((allIndexEquiv A).subtypeEquiv (fun i => squarefree_iff A i.1))

theorem indexEquiv_apply (i : CRTAbsoluteSeries.ExteriorIndex A)
    (p : LocalFiniteSums.ExteriorPrime A) :
    (indexEquiv A i).val p = (idealPrimeExponent p.val.asIdeal i.1.val.val,
      idealPrimeExponent p.val.asIdeal i.2.1.val,
      idealPrimeExponent p.val.asIdeal i.2.2.1.val,
      idealPrimeExponent p.val.asIdeal i.2.2.2.val) := by rfl

variable {A} {σ : F →+* ℂ} {η : RayClassCharacter F A.modulus}
  {hS : A.ContainsTraceBadPlaces} {C : A.GeneralArithmeticContext σ η hS}

def digit (U : CorrectionFactors.Frequency C) (ξ w z : ℂ)
    (p : LocalFiniteSums.ExteriorPrime A) (d : FinsuppEulerProduct.Digit) : ℂ :=
  if d.1 ≤ 1 then localCoefficient C U p d.1 d.2.1 d.2.2.1 d.2.2.2 *
    LocalFiniteSums.qPower p (-(d.1 : ℂ) * (1 / 2 + ξ) - (d.2.1 : ℂ) * (1 + 3 * ξ) -
      (d.2.2.1 : ℂ) * w - 6 * (d.2.2.2 : ℂ) * z) else 0

theorem digit_zero (U : CorrectionFactors.Frequency C) (ξ w z : ℂ)
    (p : LocalFiniteSums.ExteriorPrime A) : digit U ξ w z p 0 = 1 := by
  simp [digit, localCoefficient, LocalFiniteSums.Ctk_zero_zero, LocalFiniteSums.qPower]

theorem coefficient_index (U : CorrectionFactors.Frequency C)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (ξ w z : ℂ) (i : CRTAbsoluteSeries.ExteriorIndex A) :
    FinsuppEulerProduct.coefficient (digit U ξ w z) (indexEquiv A i).val =
      comparisonEulerPoissonSummand F A D U.u ξ w z i.1 i.2.1 i.2.2.1 i.2.2.2 := by
  let d := (indexEquiv A i).val
  let P := d.support ∪ (idealEquiv A U.ideal).support
  have hs : ∀ p : LocalFiniteSums.ExteriorPrime A, p ∉ P →
      idealPrimeExponent p.val.asIdeal i.1.val.val = 0 ∧
      idealPrimeExponent p.val.asIdeal i.2.1.val = 0 ∧
      idealPrimeExponent p.val.asIdeal i.2.2.1.val = 0 ∧
      idealPrimeExponent p.val.asIdeal i.2.2.2.val = 0 ∧
      idealPrimeExponent p.val.asIdeal U.ideal.val = 0 := by
    intro p hp
    have h := Finset.notMem_union.mp hp
    have hd := Finsupp.notMem_support_iff.mp h.1
    rw [show d p = _ from indexEquiv_apply A i p] at hd
    have hz := Finsupp.notMem_support_iff.mp h.2
    rw [idealEquiv_apply] at hz
    change (_, _, _, _) = (0, 0, 0, 0) at hd
    rcases Prod.mk.inj hd with ⟨h1, hrest⟩
    rcases Prod.mk.inj hrest with ⟨h2, hrest⟩
    rcases Prod.mk.inj hrest with ⟨h3, h4⟩
    exact ⟨h1, h2, h3, h4, hz⟩
  rw [weighted_summand_factorization U D hD i.1 i.2.1 i.2.2.1 i.2.2.2 P hs]
  have he : ∀ p, digit U ξ w z p (d p) = localCoefficient C U p
      (idealPrimeExponent p.val.asIdeal i.1.val.val)
      (idealPrimeExponent p.val.asIdeal i.2.1.val)
      (idealPrimeExponent p.val.asIdeal i.2.2.1.val)
      (idealPrimeExponent p.val.asIdeal i.2.2.2.val) *
      LocalFiniteSums.qPower p
        (-(idealPrimeExponent p.val.asIdeal i.1.val.val : ℂ) * (1 / 2 + ξ) -
          (idealPrimeExponent p.val.asIdeal i.2.1.val : ℂ) * (1 + 3 * ξ) -
          (idealPrimeExponent p.val.asIdeal i.2.2.1.val : ℂ) * w -
          6 * (idealPrimeExponent p.val.asIdeal i.2.2.2.val : ℂ) * z) := by
    intro p
    unfold digit
    rw [if_pos ((indexEquiv A i).property p)]
    rw [show d p = _ from indexEquiv_apply A i p]
  change (∏ p ∈ d.support, digit U ξ w z p (d p)) = _
  rw [Finset.prod_subset (Finset.subset_union_left : d.support ⊆ P) (fun p hp hpd => ?_)]
  · exact Finset.prod_congr rfl (fun p hp => he p)
  · rw [Finsupp.notMem_support_iff.mp hpd, digit_zero]

theorem coefficient_invalid (U : CorrectionFactors.Frequency C) (ξ w z : ℂ)
    (d : LocalFiniteSums.ExteriorPrime A →₀ FinsuppEulerProduct.Digit)
    (hd : ¬ ∀ p, (d p).1 ≤ 1) :
    FinsuppEulerProduct.coefficient (digit U ξ w z) d = 0 := by
  push Not at hd
  obtain ⟨p, hp⟩ := hd
  have hps : p ∈ d.support := by
    rw [Finsupp.mem_support_iff]
    intro h
    simp [h] at hp
  exact Finset.prod_eq_zero hps (by simp [digit, not_le.mpr hp])

theorem coefficient_summable (U : CorrectionFactors.Frequency C)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (ξ w z : ℂ) (hξ : 4 < ξ.re) (hw : 4 < w.re) (hz : 2 < z.re) :
    Summable (fun d : LocalFiniteSums.ExteriorPrime A →₀ FinsuppEulerProduct.Digit =>
      ‖FinsuppEulerProduct.coefficient (digit U ξ w z) d‖) := by
  have hsub : Summable (fun d : {d : LocalFiniteSums.ExteriorPrime A →₀ FinsuppEulerProduct.Digit //
      ∀ p, (d p).1 ≤ 1} => ‖FinsuppEulerProduct.coefficient (digit U ξ w z) d.val‖) := by
    apply (indexEquiv A).summable_iff.mp
    simpa only [Function.comp_def, coefficient_index U D hD ξ w z] using
      series_summable U D hD ξ w z hξ hw hz
  exact (Subtype.val_injective.summable_iff (fun d hd => by
    have hn : ¬ ∀ p, (d p).1 ≤ 1 := by
      intro h
      exact hd ⟨⟨d, h⟩, rfl⟩
    rw [coefficient_invalid U ξ w z d hn, norm_zero])).mp hsub

theorem coefficient_tsum (U : CorrectionFactors.Frequency C)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (ξ w z : ℂ) :
    (∑' d : LocalFiniteSums.ExteriorPrime A →₀ FinsuppEulerProduct.Digit,
      FinsuppEulerProduct.coefficient (digit U ξ w z) d) =
      NormalizedProbe.separatedMellinSeries A D U.u ξ w z := by
  rw [NormalizedProbe.separatedMellinSeries_eq_tsum]
  rw [← tsum_subtype_eq_of_support_subset (s := {d : LocalFiniteSums.ExteriorPrime A →₀
      FinsuppEulerProduct.Digit | ∀ p, (d p).1 ≤ 1}) (by
    intro d hd
    by_contra hn
    exact hd (coefficient_invalid U ξ w z d hn))]
  calc
    _ = ∑' i : CRTAbsoluteSeries.ExteriorIndex A,
        FinsuppEulerProduct.coefficient (digit U ξ w z) (indexEquiv A i).val :=
      ((indexEquiv A).tsum_eq (fun d => FinsuppEulerProduct.coefficient
        (digit U ξ w z) d.val)).symm
    _ = _ := tsum_congr (coefficient_index U D hD ξ w z)

def localIndexEquiv : (Fin 2 × ℕ × ℕ × ℕ) ≃
    {d : FinsuppEulerProduct.Digit // d.1 ≤ 1} where
  toFun i := ⟨(i.1.val, i.2), by have h := i.1.isLt; omega⟩
  invFun d := (⟨d.val.1, by have h := d.property; omega⟩, d.val.2)
  left_inv i := rfl
  right_inv d := rfl

theorem local_tsum (U : CorrectionFactors.Frequency C) (ξ w z : ℂ)
    (p : LocalFiniteSums.ExteriorPrime A) :
    (∑' d : FinsuppEulerProduct.Digit, digit U ξ w z p d) =
      LocalFiniteSums.f C p (U.j p) (U.theta p) ξ w z := by
  rw [← tsum_subtype_eq_of_support_subset (s := {d : FinsuppEulerProduct.Digit | d.1 ≤ 1})
    (by
      intro d hd
      by_contra hn
      change ¬ d.1 ≤ 1 at hn
      exact hd (by simp [digit, hn]))]
  calc
    _ = ∑' i : Fin 2 × ℕ × ℕ × ℕ, digit U ξ w z p (localIndexEquiv i).val :=
      (localIndexEquiv.tsum_eq (fun d => digit U ξ w z p d.val)).symm
    _ = LocalFiniteSums.f C p (U.j p) (U.theta p) ξ w z := by
      apply tsum_congr
      intro i
      unfold digit
      rw [if_pos (localIndexEquiv i).property]
      rfl

end EulerIndex

theorem hasProd_local_series (U : Frequency C)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (ξ w z : ℂ) (hξ : 4 < ξ.re) (hw : 4 < w.re) (hz : 2 < z.re) :
    HasProd (fun p : ExteriorPrime A => f C p (U.j p) (U.theta p) ξ w z)
      (NormalizedProbe.separatedMellinSeries A D U.u ξ w z) := by
  have h := FinsuppEulerProduct.hasProd (EulerIndex.digit U ξ w z)
    (EulerIndex.digit_zero U ξ w z) (EulerIndex.coefficient_summable U D hD ξ w z hξ hw hz)
  simpa only [EulerIndex.local_tsum, EulerIndex.coefficient_tsum U D hD ξ w z] using h

end DedekindZetaZeroFree.CRTEulerSeparation

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.PrimeFactorSeparation
section






open scoped NumberField Classical

noncomputable section
namespace DedekindZetaZeroFree.CorrectionFactors
set_option autoImplicit false

open LocalFiniteSums

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private lemma separation_good_data (C : A.GeneralArithmeticContext σ η hS)
    (U : Frequency C) (p : ExteriorPrime A) (hp : (U.j p).val = 0) :
    U.u = U.unitPart p ∧
      IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) ∧
      (U.theta p).val = chi (σ := σ) p
        (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) := by
  have hu : U.u = U.unitPart p := by
    simpa [hp] using (U.unitPart_spec p).1
  refine ⟨hu, ?_, ?_⟩
  · rw [hu]
    exact (U.unitPart_spec p).2
  · simp only [Frequency.theta, hu]

private lemma separation_qPower_norm_lt_one (p : ExteriorPrime A) (s : ℂ)
    (hs : s.re < 0) : ‖qPower p s‖ < 1 := by
  have hQ : 1 < Q p := by
    change 1 < (Ideal.absNorm p.val.asIdeal : ℝ)
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p.val
  have hn : ‖qPower p s‖ = Real.exp (s.re * Real.log (Q p)) := by
    simp [qPower, Complex.norm_exp]
  rw [hn, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos hs (Real.log_pos hQ)

private lemma separation_sub_ne_zero {a : ℂ} (ha : ‖a‖ < 1) : 1 - a ≠ 0 := by
  intro h
  have he : a = 1 := (sub_eq_zero.mp h).symm
  simpa [he] using ha

private lemma separation_D_ne_zero (C : A.GeneralArithmeticContext σ η hS)
    (U : Frequency C) (p : ExteriorPrime A) (ξ : ℂ) (hξ : 4 < ξ.re) :
    1 - D (σ := σ) (η := η) p U.u ξ ≠ 0 := by
  by_cases hp : (U.j p).val = 0
  · have hθ := (separation_good_data C U p hp).2.2
    have hn : ‖chi (σ := σ) p
        (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u)‖ = 1 := by
      rw [← hθ]
      exact (U.theta p).property
    apply separation_sub_ne_zero
    have he := RayUnitary.ray_character_norm_le_one F A.modulus A.modulus_ne_zero η
      p.val.asIdeal
    have hq := separation_qPower_norm_lt_one p (-ξ) (by simp; linarith)
    simp only [D, norm_mul, norm_star, hn, mul_one]
    calc
      ‖η p.val.asIdeal‖ * ‖qPower p (-ξ)‖ ≤ 1 * ‖qPower p (-ξ)‖ :=
        mul_le_mul_of_nonneg_right he (norm_nonneg _)
      _ < 1 := by simpa using hq
  · rw [(primitive_variables_zero C U p hp ξ 0).2]
    norm_num

theorem prime_factor_separation (C : A.GeneralArithmeticContext σ η hS)
    (U : Frequency C) (p : ExteriorPrime A)
    (ξ w z : ℂ) (hξ : 4 < ξ.re) (hw : 4 < w.re) (hz : 2 < z.re) :
    (1 - V p z) * (1 - W (σ := σ) p U.u w) *
        f C p (U.j p) (U.theta p) ξ w z =
      (1 - D (σ := σ) (η := η) p U.u ξ) * localFactor C U p ξ w z := by
  by_cases hp : (U.j p).val = 0
  · obtain ⟨_, hu, hθ⟩ := separation_good_data C U p hp
    have hformula := (good_euler_series C p U.u hu (U.theta p) hθ ξ w z hξ hw hz).2
    have hj : U.j p = 0 := Fin.ext hp
    have hf : f C p (U.j p) (U.theta p) ξ w z = goodRational C p U.u ξ w z := by
      rw [hj]
      simpa [goodRational, V, W, D, E, hθ] using hformula
    rw [hf]
    simp only [localFactor, hp, ↓reduceIte, goodFactor]
    exact (mul_div_cancel₀ _ (separation_D_ne_zero C U p ξ hξ)).symm
  · obtain ⟨hW, hD⟩ := primitive_variables_zero C U p hp ξ w
    simp [localFactor, hp, badFactor, hW, hD]

theorem prime_factor_separation_denominators_nonzero
    (C : A.GeneralArithmeticContext σ η hS)
    (U : Frequency C) (p : ExteriorPrime A)
    (ξ w z : ℂ) (hξ : 4 < ξ.re) (hw : 4 < w.re) (hz : 2 < z.re) :
    1 - V p z ≠ 0 ∧ 1 - W (σ := σ) p U.u w ≠ 0 := by
  constructor
  · apply separation_sub_ne_zero
    exact separation_qPower_norm_lt_one p (-6 * z) (by simp; linarith)
  · by_cases hp : (U.j p).val = 0
    · have hθ := (separation_good_data C U p hp).2.2
      apply separation_sub_ne_zero
      simp only [W, norm_mul, ← hθ, (U.theta p).property, one_mul]
      exact separation_qPower_norm_lt_one p (-w) (by simp; linarith)
    · rw [(primitive_variables_zero C U p hp ξ w).1]
      norm_num

end DedekindZetaZeroFree.CorrectionFactors

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Comparison.OrdinaryDyadContourEstimate
section






namespace DedekindZetaZeroFree
noncomputable section

open Complex

lemma comparisonRealPower_norm (Z : ℝ) (hZ : 0 < Z) (s : ℂ) :
    ‖comparisonRealPower Z s‖ = Z ^ s.re := by
  rw [comparisonRealPower, Complex.norm_exp, Complex.mul_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.ofReal_re, Real.rpow_def_of_pos hZ, mul_comm]

set_option maxHeartbeats 800000

namespace OrdinaryDyadProof
open MeasureTheory Complex Set

structure Input {ι : Type*} (principal : ι) (q : ι → ℝ) (M W : ℂ → ℂ)
    (E : ι → ℂ → ℂ → ℂ → ℂ) where
  Ω : Set (ℂ × ℂ × ℂ)
  open_Ω : IsOpen Ω
  box : ∀ ξ w z : ℂ, ξ ∈ comparisonClosedStrip comparisonSigma₁ 4 →
    w ∈ comparisonClosedStrip (3/1000) 4 → z ∈ comparisonClosedStrip (2/5) 2 →
    (ξ,w,z) ∈ Ω
  holE : ∀ u, u ≠ principal →
    DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ => E u p.1 p.2.1 p.2.2) Ω
  holM : DifferentiableOn ℂ M {z : ℂ | 2/5-1/100000 < z.re}
  holW : DifferentiableOn ℂ W {w : ℂ | 3/1000-1/100000 < w.re}
  decayM : comparisonRapidStripDecay M (2/5) 2
  decayW : comparisonRapidStripDecay W (3/1000) 4
  d : ℝ
  nonneg_d : 0 ≤ d
  boundE : ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧ ∀ u, u ≠ principal →
    1 ≤ q u → ∀ ξ w z : ℂ,
    ξ ∈ comparisonClosedStrip comparisonSigma₁ 4 →
    w ∈ comparisonClosedStrip (3/1000) 4 → z ∈ comparisonClosedStrip (2/5) 2 →
    ‖E u ξ w z‖ ≤ A * (q u)^(1/2+δ) * (2+|w.im|)^d

namespace Input

variable {ι : Type*} {principal : ι} {q : ι → ℝ} {M W : ℂ → ℂ}
  {E : ι → ℂ → ℂ → ℂ → ℂ} (h : Input principal q M W E)
include h

def domain : Set (ℂ × ℂ × ℂ) :=
  h.Ω ∩ {p | 2/5-1/100000 < p.2.2.re} ∩ {p | 3/1000-1/100000 < p.2.1.re}

lemma open_domain : IsOpen h.domain := by
  apply IsOpen.inter
  · exact h.open_Ω.inter (isOpen_lt continuous_const (by fun_prop))
  · exact isOpen_lt continuous_const (by fun_prop)

lemma box_domain (ξ w z : ℂ)
    (hξ : ξ ∈ comparisonClosedStrip comparisonSigma₁ 4)
    (hw : w ∈ comparisonClosedStrip (3/1000) 4)
    (hz : z ∈ comparisonClosedStrip (2/5) 2) : (ξ,w,z) ∈ h.domain := by
  refine ⟨⟨h.box ξ w z hξ hw hz, ?_⟩, ?_⟩
  · dsimp; have := hz.1; linarith
  · dsimp; have := hw.1; linarith

lemma hol_kernel (Z : ℝ) (u : ι) (hu : u ≠ principal) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ =>
      comparisonFrequencyKernel q M W E Z u p.1 p.2.1 p.2.2) h.domain := by
  have hM : DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ => M p.2.2) h.domain :=
    h.holM.comp (by fun_prop) (fun p hp => hp.1.2)
  have hW : DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ => W p.2.1) h.domain :=
    h.holW.comp (by fun_prop) (fun p hp => hp.2)
  have hE := (h.holE u hu).mono (show h.domain ⊆ h.Ω from fun p hp => hp.1.1)
  have hx : Differentiable ℂ (fun p : ℂ × ℂ × ℂ => Complex.exp
      (((comparisonA : ℂ)/2+p.1-1+(comparisonH₀ : ℂ)*p.2.2+
        (comparisonB : ℂ)*(p.2.1-1))*(Real.log Z : ℂ))) :=
    Complex.differentiable_exp.comp (by fun_prop)
  have hg : Differentiable ℂ (fun p : ℂ × ℂ × ℂ => Complex.exp ((p.1+p.2.2-1)^2)) :=
    Complex.differentiable_exp.comp (by fun_prop)
  have hq : Differentiable ℂ (fun p : ℂ × ℂ × ℂ => Complex.exp (-p.2.2*(Real.log (q u) : ℂ))) :=
    Complex.differentiable_exp.comp (by fun_prop)
  exact ((((hx.differentiableOn.mul hg.differentiableOn).mul hM).mul hW).mul
    hq.differentiableOn).mul hE

omit h in
lemma power_re (ξ w z : ℂ) :
    ((comparisonA : ℂ)/2 + ξ - 1 + (comparisonH₀ : ℂ)*z +
      (comparisonB : ℂ)*(w-1)).re = comparisonE ξ.re w.re z.re := by
  simp [comparisonE, Complex.div_re, Complex.mul_re]

lemma box_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ Z u ξ w z, 1 ≤ Z → u ≠ principal → 1 ≤ q u →
    ξ ∈ comparisonClosedStrip comparisonSigma₁ 4 →
    w ∈ comparisonClosedStrip (3/1000) 4 → z ∈ comparisonClosedStrip (2/5) 2 →
    ‖comparisonFrequencyKernel q M W E Z u ξ w z‖ ≤
      K * Z ^ comparisonE ξ.re w.re z.re * (q u)^(-z.re+1/2+δ) *
        comparisonHeightEnvelope 2 ξ.im w.im z.im := by
  obtain ⟨G, hG, hg⟩ := comparisonGaussianMellinWeight_polynomial_bound M W
    comparisonSigma₁ 4 (3/1000) 4 (2/5) 2 2 h.d 0
    (by norm_num [comparisonSigma₁, comparisonDelta]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h.nonneg_d (by norm_num) h.decayM h.decayW
  obtain ⟨A, hA, ha⟩ := h.boundE δ hδ
  refine ⟨G*A, by positivity, ?_⟩
  intro Z u ξ w z hZ hu hq hξ hw hz
  have hZp : 0 < Z := by linarith
  have hqp : 0 < q u := by linarith
  have hg' : ‖comparisonGaussianMellinWeight M W ξ w z‖ * (2+|w.im|)^h.d ≤
      G * comparisonHeightEnvelope 2 ξ.im w.im z.im := by
    simpa using hg ξ w z hξ hw hz
  have hb := mul_le_mul_of_nonneg_left (ha u hu hq ξ w z hξ hw hz)
    (norm_nonneg (comparisonGaussianMellinWeight M W ξ w z))
  have hb' : ‖comparisonGaussianMellinWeight M W ξ w z‖ * ‖E u ξ w z‖ ≤
      (A * (q u)^(1/2+δ)) * (G * comparisonHeightEnvelope 2 ξ.im w.im z.im) := by
    calc
      _ ≤ (A * (q u)^(1/2+δ)) *
          (‖comparisonGaussianMellinWeight M W ξ w z‖ * (2+|w.im|)^h.d) := by
        convert hb using 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg' (by positivity)
  have heq : comparisonFrequencyKernel q M W E Z u ξ w z =
      comparisonRealPower Z ((comparisonA : ℂ)/2 + ξ - 1 +
        (comparisonH₀ : ℂ)*z + (comparisonB : ℂ)*(w-1)) *
      comparisonRealPower (q u) (-z) * (comparisonGaussianMellinWeight M W ξ w z * E u ξ w z) := by
    unfold comparisonFrequencyKernel comparisonGaussianMellinWeight; ring
  rw [heq, norm_mul, norm_mul, comparisonRealPower_norm Z hZp,
    comparisonRealPower_norm (q u) hqp, power_re, Complex.neg_re, norm_mul]
  calc
    _ ≤ (Z ^ comparisonE ξ.re w.re z.re * (q u)^(-z.re)) *
        ((A * (q u)^(1/2+δ)) * (G * comparisonHeightEnvelope 2 ξ.im w.im z.im)) :=
      mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = _ := by
      rw [show -z.re+1/2+δ = -z.re+(1/2+δ) by ring, Real.rpow_add hqp (-z.re) (1/2+δ)]
      ring

lemma uniform_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ Z u ξ w z, 1 ≤ Z → u ≠ principal → 1 ≤ q u →
    ξ ∈ comparisonClosedStrip comparisonSigma₁ 4 →
    w ∈ comparisonClosedStrip (3/1000) 4 → z ∈ comparisonClosedStrip (2/5) 2 →
    ‖comparisonFrequencyKernel q M W E Z u ξ w z‖ ≤
      K * Z ^ comparisonE 4 4 2 * (q u)^(1/10+δ) *
        comparisonHeightEnvelope 2 ξ.im w.im z.im := by
  obtain ⟨K,hK,hk⟩ := h.box_bound δ hδ
  refine ⟨K,hK,?_⟩
  intro Z u ξ w z hZ hu hq hξ hw hz
  apply (hk Z u ξ w z hZ hu hq hξ hw hz).trans
  have h1 : Z ^ comparisonE ξ.re w.re z.re ≤ Z ^ comparisonE 4 4 2 :=
    Real.rpow_le_rpow_of_exponent_le hZ (by
      dsimp [comparisonE, comparisonH₀, comparisonB]; linarith [hξ.2,hw.2,hz.2])
  have h2 : (q u)^(-z.re+1/2+δ) ≤ (q u)^(1/10+δ) :=
    Real.rpow_le_rpow_of_exponent_le hq (by linarith [hz.1])
  unfold comparisonHeightEnvelope
  gcongr

omit h in
lemma line_mem (σ t a b : ℝ) (hσ : σ ∈ Icc a b) :
    (σ : ℂ)+(t : ℂ)*I ∈ comparisonClosedStrip a b := by
  simpa [comparisonClosedStrip] using hσ

lemma line_integrable (Z : ℝ) (hZ : 1 ≤ Z) (u : ι) (hu : u ≠ principal)
    (hq : 1 ≤ q u) (a b c : ℝ) (ha : a ∈ Icc comparisonSigma₁ 4)
    (hb : b ∈ Icc (3/1000) 4) (hc : c ∈ Icc (2/5) 2) :
    Integrable (fun p : ℝ × ℝ × ℝ => comparisonFrequencyKernel q M W E Z u
      ((a:ℂ)+p.1*I) ((b:ℂ)+p.2.1*I) ((c:ℂ)+p.2.2*I)) := by
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ => comparisonFrequencyKernel q M W E Z u
      ((a:ℂ)+p.1*I) ((b:ℂ)+p.2.1*I) ((c:ℂ)+p.2.2*I)) :=
    (h.hol_kernel Z u hu).continuousOn.comp_continuous
      (f := fun p : ℝ × ℝ × ℝ => (((a:ℂ)+p.1*I), ((b:ℂ)+p.2.1*I), ((c:ℂ)+p.2.2*I)))
      (by fun_prop) (fun p =>
      h.box_domain _ _ _ (line_mem a p.1 _ _ ha) (line_mem b p.2.1 _ _ hb)
        (line_mem c p.2.2 _ _ hc))
  obtain ⟨K,hK,hk⟩ := h.uniform_bound 1 (by norm_num)
  have henv : Integrable (fun p : ℝ × ℝ × ℝ => comparisonHeightEnvelope 2 p.1 p.2.1 p.2.2) :=
    by simpa using comparisonHeightEnvelope_integrable 0 (by norm_num)
  apply (henv.const_mul (K * Z ^ comparisonE 4 4 2 * (q u)^(1/10+(1:ℝ)))).mono'
    hcont.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun p => by
    simpa using hk Z u _ _ _ hZ hu hq (line_mem a p.1 _ _ ha)
      (line_mem b p.2.1 _ _ hb) (line_mem c p.2.2 _ _ hc))

lemma shift_slice (Z : ℝ) (u : ι) (hu : u ≠ principal)
    (g : ℂ → ℂ × ℂ × ℂ) (hg : Differentiable ℂ g)
    (a b D : ℝ) (hab : a < b) (hD : 0 ≤ D)
    (hmem : ∀ s ∈ comparisonClosedStrip a b, g s ∈ h.domain)
    (hbound : ∀ s ∈ comparisonClosedStrip a b,
      ‖comparisonFrequencyKernel q M W E Z u (g s).1 (g s).2.1 (g s).2.2‖ ≤
        D * (1+|s.im|)^(-2:ℝ)) :
    (∫ t : ℝ, comparisonFrequencyKernel q M W E Z u
      (g ((a:ℂ)+t*I)).1 (g ((a:ℂ)+t*I)).2.1 (g ((a:ℂ)+t*I)).2.2) =
    (∫ t : ℝ, comparisonFrequencyKernel q M W E Z u
      (g ((b:ℂ)+t*I)).1 (g ((b:ℂ)+t*I)).2.1 (g ((b:ℂ)+t*I)).2.2) := by
  apply verticalIntegral_eq_of_strip_decay a b D
    (fun s => comparisonFrequencyKernel q M W E Z u (g s).1 (g s).2.1 (g s).2.2) (g ⁻¹' h.domain) hab hD
    (h.open_domain.preimage hg.continuous) hmem
  · exact (h.hol_kernel Z u hu).comp hg.differentiableOn (fun _ hs => hs)
  · exact hbound

omit h in
lemma gauss_shift (t v : ℝ) : Real.exp (-(t+v)^2) ≤
    (Real.exp 2 * (1+|v|)^2) * (1+|t|)^(-2:ℝ) := by
  have hp : 1+|t| ≤ (1+|t+v|)*(1+|v|) := by
    have ht : |t| ≤ |t+v|+|v| := by simpa using abs_sub (t+v) v
    nlinarith [abs_nonneg (t+v), abs_nonneg v]
  have hg : Real.exp (-(t+v)^2) * (1+|t+v|)^2 ≤ Real.exp 2 := by
    rw [← Real.rpow_two (1+|t+v|), Real.rpow_def_of_pos (by positivity : 0 < 1+|t+v|), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+|t+v|)
    nlinarith [sq_abs (t+v), sq_nonneg (|t+v|-1)]
  have hh : Real.exp (-(t+v)^2) * (1+|t|)^2 ≤ Real.exp 2*(1+|v|)^2 := by
    calc
      _ ≤ Real.exp (-(t+v)^2) * ((1+|t+v|)*(1+|v|))^2 := by gcongr
      _ = (Real.exp (-(t+v)^2)*(1+|t+v|)^2)*(1+|v|)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hg (by positivity)
  rw [Real.rpow_neg (by positivity : 0 ≤ 1+|t|), Real.rpow_two]
  exact (le_mul_inv_iff₀ (by positivity : 0 < (1+|t|)^2)).mpr hh

omit h in
lemma envelope_xi (t w z : ℝ) : comparisonHeightEnvelope 2 t w z ≤
    (Real.exp 2 * (1+|z|)^2) * (1+|t|)^(-2:ℝ) := by
  have h1 : (1+|z|)^(-2:ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg z]) (by norm_num)
  have h2 : (1+|w|)^(-2:ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg w]) (by norm_num)
  unfold comparisonHeightEnvelope
  calc
    _ ≤ Real.exp (-(t+z)^2)*1*1 := by gcongr
    _ ≤ _ := by simpa using gauss_shift t z

omit h in
lemma envelope_w (t w z : ℝ) : comparisonHeightEnvelope 2 t w z ≤ (1+|w|)^(-2:ℝ) := by
  have h1 : (1+|z|)^(-2:ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg z]) (by norm_num)
  have h2 : Real.exp (-(t+z)^2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (t+z)])
  unfold comparisonHeightEnvelope
  calc
    _ ≤ 1*1*(1+|w|)^(-2:ℝ) := by gcongr
    _ = _ := by ring

omit h in
lemma envelope_z (t w z : ℝ) : comparisonHeightEnvelope 2 t w z ≤ (1+|z|)^(-2:ℝ) := by
  have h1 : (1+|w|)^(-2:ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg w]) (by norm_num)
  have h2 : Real.exp (-(t+z)^2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (t+z)])
  unfold comparisonHeightEnvelope
  calc
    _ ≤ 1*(1+|z|)^(-2:ℝ)*1 := by gcongr
    _ = _ := by ring

lemma xi_shift (Z : ℝ) (hZ : 1 ≤ Z) (u : ι) (hu : u ≠ principal) (hq : 1 ≤ q u)
    (w z : ℂ) (hw : w ∈ comparisonClosedStrip (3/1000) 4)
    (hz : z ∈ comparisonClosedStrip (2/5) 2) :
    (∫ t : ℝ, comparisonFrequencyKernel q M W E Z u ((comparisonSigma₁:ℂ)+t*I) w z) =
    (∫ t : ℝ, comparisonFrequencyKernel q M W E Z u ((4:ℂ)+t*I) w z) := by
  obtain ⟨K,hK,hk⟩ := h.uniform_bound 1 (by norm_num)
  apply h.shift_slice Z u hu (fun s => (s,w,z)) (by fun_prop)
    comparisonSigma₁ 4 (K * Z ^ comparisonE 4 4 2 * (q u)^(1/10+(1:ℝ)) *
      (Real.exp 2*(1+|z.im|)^2)) (by norm_num [comparisonSigma₁, comparisonDelta]) (by positivity)
    (fun s hs => h.box_domain s w z hs hw hz)
  intro s hs
  apply (hk Z u s w z hZ hu hq hs hw hz).trans
  have hh := mul_le_mul_of_nonneg_left (envelope_xi s.im w.im z.im)
    (show 0 ≤ K * Z ^ comparisonE 4 4 2 * (q u)^(1/10+(1:ℝ)) by positivity)
  simpa only [mul_assoc] using hh

lemma z_shift (Z : ℝ) (hZ : 1 ≤ Z) (u : ι) (hu : u ≠ principal) (hq : 1 ≤ q u)
    (ξ w : ℂ) (hξ : ξ ∈ comparisonClosedStrip comparisonSigma₁ 4)
    (hw : w ∈ comparisonClosedStrip (3/1000) 4) :
    (∫ t : ℝ, comparisonFrequencyKernel q M W E Z u ξ w (((2/5:ℝ):ℂ)+t*I)) =
    (∫ t : ℝ, comparisonFrequencyKernel q M W E Z u ξ w ((2:ℂ)+t*I)) := by
  obtain ⟨K,hK,hk⟩ := h.uniform_bound 1 (by norm_num)
  apply h.shift_slice Z u hu (fun s => (ξ,w,s)) (by fun_prop)
    (2/5) 2 (K * Z ^ comparisonE 4 4 2 * (q u)^(1/10+(1:ℝ))) (by norm_num) (by positivity)
    (fun s hs => h.box_domain ξ w s hξ hw hs)
  intro s hs
  exact (hk Z u ξ w s hZ hu hq hξ hw hs).trans
    (mul_le_mul_of_nonneg_left (envelope_z ξ.im w.im s.im) (by positivity))

lemma w_shift (Z : ℝ) (hZ : 1 ≤ Z) (u : ι) (hu : u ≠ principal) (hq : 1 ≤ q u)
    (ξ z : ℂ) (hξ : ξ ∈ comparisonClosedStrip comparisonSigma₁ 4)
    (hz : z ∈ comparisonClosedStrip (2/5) 2) :
    (∫ t : ℝ, comparisonFrequencyKernel q M W E Z u ξ (((3/1000:ℝ):ℂ)+t*I) z) =
    (∫ t : ℝ, comparisonFrequencyKernel q M W E Z u ξ ((4:ℂ)+t*I) z) := by
  obtain ⟨K,hK,hk⟩ := h.uniform_bound 1 (by norm_num)
  apply h.shift_slice Z u hu (fun s => (ξ,s,z)) (by fun_prop)
    (3/1000) 4 (K * Z ^ comparisonE 4 4 2 * (q u)^(1/10+(1:ℝ))) (by norm_num) (by positivity)
    (fun s hs => h.box_domain ξ s z hξ hs hz)
  intro s hs
  exact (hk Z u ξ s z hZ hu hq hξ hs hz).trans
    (mul_le_mul_of_nonneg_left (envelope_w ξ.im s.im z.im) (by positivity))

lemma triple_shift (Z : ℝ) (hZ : 1 ≤ Z) (u : ι) (hu : u ≠ principal) (hq : 1 ≤ q u) :
    comparisonTripleVerticalIntegral 4 4 2 (comparisonFrequencyKernel q M W E Z u) =
    comparisonTripleVerticalIntegral comparisonSigma₁ (3/1000) (2/5)
      (comparisonFrequencyKernel q M W E Z u) := by
  let f := fun (a b c : ℝ) (p : ℝ × ℝ × ℝ) => comparisonFrequencyKernel q M W E Z u
    ((a:ℂ)+p.1*I) ((b:ℂ)+p.2.1*I) ((c:ℂ)+p.2.2*I)
  have hi := h.line_integrable Z hZ u hu hq
  have h4 : (4:ℝ) ∈ Icc comparisonSigma₁ 4 := by norm_num [comparisonSigma₁,comparisonDelta]
  have hs : comparisonSigma₁ ∈ Icc comparisonSigma₁ 4 := by norm_num [comparisonSigma₁,comparisonDelta]
  have h4w : (4:ℝ) ∈ Icc (3/1000) 4 := by norm_num
  have hsw : (3/1000:ℝ) ∈ Icc (3/1000) 4 := by norm_num
  have h2 : (2:ℝ) ∈ Icc (2/5) 2 := by norm_num
  have hsz : (2/5:ℝ) ∈ Icc (2/5) 2 := by norm_num
  have hi₀ : Integrable (f 4 4 2) := hi 4 4 2 h4 h4w h2
  have hi₁ : Integrable (f comparisonSigma₁ 4 2) := hi comparisonSigma₁ 4 2 hs h4w h2
  have hi₂ : Integrable (f comparisonSigma₁ 4 (2/5)) := hi comparisonSigma₁ 4 (2/5) hs h4w hsz
  have hi₃ : Integrable (f comparisonSigma₁ (3/1000) (2/5)) := hi comparisonSigma₁ (3/1000) (2/5) hs hsw hsz
  unfold comparisonTripleVerticalIntegral
  congr 1
  change (∫ p, f 4 4 2 p) = ∫ p, f comparisonSigma₁ (3/1000) (2/5) p
  calc
    _ = ∫ p, f comparisonSigma₁ 4 2 p := by
      rw [Measure.volume_eq_prod] at hi₀ hi₁ ⊢
      rw [integral_prod_symm _ hi₀, integral_prod_symm _ hi₁]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun p => (h.xi_shift Z hZ u hu hq _ _
        (line_mem 4 p.1 _ _ h4w) (line_mem 2 p.2 _ _ h2)).symm)
    _ = ∫ p, f comparisonSigma₁ 4 (2/5) p := by
      rw [Measure.volume_eq_prod] at hi₁ hi₂ ⊢
      rw [integral_prod _ hi₁, integral_prod _ hi₂]
      apply integral_congr_ae
      filter_upwards [hi₁.prod_right_ae, hi₂.prod_right_ae] with t ht₁ ht₂
      rw [Measure.volume_eq_prod] at ht₁ ht₂ ⊢
      rw [integral_prod _ ht₁, integral_prod _ ht₂]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun tw => (h.z_shift Z hZ u hu hq _ _
        (line_mem comparisonSigma₁ t _ _ hs) (line_mem 4 tw _ _ h4w)).symm)
    _ = _ := by
      rw [Measure.volume_eq_prod] at hi₂ hi₃ ⊢
      rw [integral_prod _ hi₂, integral_prod _ hi₃]
      apply integral_congr_ae
      filter_upwards [hi₂.prod_right_ae, hi₃.prod_right_ae] with t ht₂ ht₃
      rw [Measure.volume_eq_prod] at ht₂ ht₃ ⊢
      rw [integral_prod_symm _ ht₂, integral_prod_symm _ ht₃]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun tz => (h.w_shift Z hZ u hu hq _ _
        (line_mem comparisonSigma₁ t _ _ hs) (line_mem (2/5) tz _ _ hsz)).symm)

lemma finite_shift (Z : ℝ) (hZ : 1 ≤ Z) (C : Finset ι)
    (hC : ∀ u ∈ C, u ≠ principal ∧ 1 ≤ q u) :
    comparisonFrequencyIntegral q M W E C Z 4 4 2 =
    comparisonFrequencyIntegral q M W E C Z comparisonSigma₁ (3/1000) (2/5) := by
  classical
  unfold comparisonFrequencyIntegral comparisonTripleVerticalIntegral
  rw [integral_finsetSum, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro u hu
    have hh := h.triple_shift Z hZ u (hC u hu).1 (hC u hu).2
    unfold comparisonTripleVerticalIntegral at hh
    exact mul_left_cancel₀ (by simp [Real.pi_ne_zero]) hh
  · intro u hu
    exact h.line_integrable Z hZ u (hC u hu).1 (hC u hu).2 _ _ _
      (by norm_num [comparisonSigma₁,comparisonDelta]) (by norm_num) (by norm_num)
  · intro u hu
    exact h.line_integrable Z hZ u (hC u hu).1 (hC u hu).2 _ _ _
      (by norm_num [comparisonSigma₁,comparisonDelta]) (by norm_num) (by norm_num)

lemma dyad_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ Z U u (p : ℝ × ℝ × ℝ),
      1 ≤ Z → 1 ≤ U → u ≠ principal → U ≤ q u → q u < 2*U →
      ‖comparisonFrequencyKernel q M W E Z u
        ((comparisonSigma₁:ℂ)+p.1*I) (((3/1000:ℝ):ℂ)+p.2.1*I)
        (((2/5:ℝ):ℂ)+p.2.2*I)‖ ≤
      K * Z ^ comparisonE comparisonSigma₁ (3/1000) (2/5) * U^(1/10+ε) *
        comparisonHeightEnvelope 2 p.1 p.2.1 p.2.2 := by
  obtain ⟨K,hK,hk⟩ := h.box_bound ε hε
  refine ⟨K * (2:ℝ)^(1/10+ε), by positivity, ?_⟩
  intro Z U u p hZ hU hu hqu hqu2
  have hq := hU.trans hqu
  have hUp : 0 < U := by linarith
  have hb := hk Z u ((comparisonSigma₁:ℂ)+p.1*I) (((3/1000:ℝ):ℂ)+p.2.1*I)
    (((2/5:ℝ):ℂ)+p.2.2*I) hZ hu hq
    (line_mem comparisonSigma₁ p.1 _ _ (by norm_num [comparisonSigma₁,comparisonDelta]))
    (line_mem (3/1000) p.2.1 _ _ (by norm_num))
    (line_mem (2/5) p.2.2 _ _ (by norm_num))
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_I_re, Complex.mul_I_im, sub_zero, zero_add, add_zero, neg_zero] at hb
  have hex : -(2/5:ℝ)+1/2+ε = 1/10+ε := by ring
  rw [hex] at hb
  have hpow : (q u)^(1/10+ε) ≤ (2:ℝ)^(1/10+ε)*U^(1/10+ε) := by
    rw [← Real.mul_rpow (by norm_num) hUp.le]
    exact Real.rpow_le_rpow (by linarith) hqu2.le (by linarith)
  apply hb.trans
  have hh := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ K * Z ^ comparisonE comparisonSigma₁ (3/1000) (2/5) *
      comparisonHeightEnvelope 2 p.1 p.2.1 p.2.2 by unfold comparisonHeightEnvelope; positivity)
  convert hh using 1 <;> ring

lemma estimate (α B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ Z U : ℝ, 1 ≤ Z → 1 ≤ U → ∀ C : Finset ι,
      (∀ u ∈ C, u ≠ principal ∧ U ≤ q u ∧ q u < 2*U) →
      (C.card : ℝ) ≤ B * U^α →
      comparisonFrequencyIntegral q M W E C Z 4 4 2 =
        comparisonFrequencyIntegral q M W E C Z comparisonSigma₁ (3/1000) (2/5) ∧
      ‖comparisonFrequencyIntegral q M W E C Z 4 4 2‖ ≤
        A * Z ^ comparisonE comparisonSigma₁ (3/1000) (2/5) * U^(α+1/2-2/5+ε) := by
  obtain ⟨K,hK,hk⟩ := h.dyad_bound ε hε
  let H := fun p : ℝ × ℝ × ℝ => comparisonHeightEnvelope 2 p.1 p.2.1 p.2.2
  have hH : Integrable H := by simpa [H] using comparisonHeightEnvelope_integrable 0 (by norm_num)
  let L : ℝ := ‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖
  let T : ℝ := 1 + |∫ p : ℝ × ℝ × ℝ, H p|
  have hL : 0 < L := by
    dsimp [L]
    apply norm_pos_iff.mpr
    exact pow_ne_zero _ (inv_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨L * K * B * T, by positivity, ?_⟩
  intro Z U hZ hU C hC hcard
  have hqu : ∀ u ∈ C, u ≠ principal ∧ 1 ≤ q u := by
    intro u hu
    exact ⟨(hC u hu).1, hU.trans (hC u hu).2.1⟩
  have heq := h.finite_shift Z hZ C hqu
  refine ⟨heq, ?_⟩
  rw [heq]
  classical
  have hsum (p : ℝ × ℝ × ℝ) :
      ‖∑ u ∈ C, comparisonFrequencyKernel q M W E Z u
        ((comparisonSigma₁:ℂ)+p.1*I) (((3/1000:ℝ):ℂ)+p.2.1*I)
        (((2/5:ℝ):ℂ)+p.2.2*I)‖ ≤
      (C.card:ℝ) * (K * Z ^ comparisonE comparisonSigma₁ (3/1000) (2/5) * U^(1/10+ε) * H p) := by
    calc
      _ ≤ ∑ u ∈ C, ‖comparisonFrequencyKernel q M W E Z u
        ((comparisonSigma₁:ℂ)+p.1*I) (((3/1000:ℝ):ℂ)+p.2.1*I)
        (((2/5:ℝ):ℂ)+p.2.2*I)‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ C, K * Z ^ comparisonE comparisonSigma₁ (3/1000) (2/5) * U^(1/10+ε) * H p :=
        Finset.sum_le_sum (fun u hu => hk Z U u p hZ hU (hC u hu).1 (hC u hu).2.1 (hC u hu).2.2)
      _ = _ := by simp
  have hmaj := norm_integral_le_of_norm_le
    (hH.const_mul ((C.card:ℝ) * (K * Z ^ comparisonE comparisonSigma₁ (3/1000) (2/5) * U^(1/10+ε))))
    (Filter.Eventually.of_forall (fun p => by simpa only [mul_assoc] using hsum p))
  rw [integral_const_mul] at hmaj
  have hi : (∫ p, H p) ≤ T := by dsimp [T]; linarith [le_abs_self (∫ p, H p)]
  unfold comparisonFrequencyIntegral comparisonTripleVerticalIntegral
  rw [norm_mul]
  change L * ‖∫ p : ℝ × ℝ × ℝ, _‖ ≤ _
  calc
    _ ≤ L * ((C.card:ℝ) * (K * Z ^ comparisonE comparisonSigma₁ (3/1000) (2/5) * U^(1/10+ε)) * ∫ p, H p) :=
      mul_le_mul_of_nonneg_left hmaj hL.le
    _ ≤ L * ((C.card:ℝ) * (K * Z ^ comparisonE comparisonSigma₁ (3/1000) (2/5) * U^(1/10+ε)) * T) := by gcongr
    _ ≤ L * ((B*U^α) * (K * Z ^ comparisonE comparisonSigma₁ (3/1000) (2/5) * U^(1/10+ε)) * T) := by
      gcongr
    _ = _ := by
      have hUp : 0 < U := by linarith
      rw [show α+1/2-2/5+ε = α+(1/10+ε) by ring, Real.rpow_add hUp α (1/10+ε)]
      ring

end Input
end OrdinaryDyadProof

theorem comparison_ordinary_dyad_analytic
    {ι : Type*} (principal : ι) (q : ι → ℝ) (M W : ℂ → ℂ)
    (E : ι → ℂ → ℂ → ℂ → ℂ)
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
      ∃ A : ℝ, 0 < A ∧ ∀ u : ι, u ≠ principal → 1 ≤ q u →
        ∀ ξ w z : ℂ,
          ξ ∈ comparisonClosedStrip comparisonSigma₁ 4 →
          w ∈ comparisonClosedStrip (3 / 1000) 4 →
          z ∈ comparisonClosedStrip (2 / 5) 2 →
          ‖E u ξ w z‖ ≤ A * (q u) ^ (1 / 2 + δ) * (2 + |w.im|) ^ d)
    (α B ε : ℝ) (hα : 0 ≤ α) (hB : 0 < B) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ Z U : ℝ, 1 ≤ Z → 1 ≤ U →
      ∀ C : Finset ι,
        (∀ u ∈ C, u ≠ principal ∧ U ≤ q u ∧ q u < 2 * U) →
        (C.card : ℝ) ≤ B * U ^ α →
        comparisonFrequencyIntegral q M W E C Z 4 4 2 =
          comparisonFrequencyIntegral q M W E C Z comparisonSigma₁ (3 / 1000) (2 / 5) ∧
        ‖comparisonFrequencyIntegral q M W E C Z 4 4 2‖ ≤
          A * Z ^ (comparisonE comparisonSigma₁ (3 / 1000) (2 / 5)) *
            U ^ (α + 1 / 2 - 2 / 5 + ε) := by
  obtain ⟨d, hd, hb⟩ := hEBound
  let h : OrdinaryDyadProof.Input principal q M W E :=
    ⟨Ω, hΩ, hbox, hE, hM, hW, hMdecay, hWdecay, d, hd, hb⟩
  exact h.estimate α B ε hB hε

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.SexticFrequencyCharacters
section








section

open scoped NumberField Classical
open IsDedekindDomain

noncomputable section
namespace DedekindZetaZeroFree.FrequencyCharacterMasks.KummerConductors
set_option autoImplicit false

theorem kummer_norm_conductor_prime_absent {F : Type} [Field F] [NumberField F]
    (n : ℕ+) (hn : (n : F) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) F).Nonempty) (u : Fˣ)
    (v : HeightOneSpectrum (𝓞 F))
    (hu : v.valuation F (u : F) = 1) (hv : v.valuation F (n : F) = 1) :
    let E := KummerTheory.chosenSimpleKummerExtension F n hn u
    letI := KummerTheory.chosenSimpleKummerExtension_finiteDimensional F n hn u
    letI := KummerTheory.chosenSimpleKummerExtension_isAbelianGalois F n hn hmu u
    letI := NumberField.of_module_finite F E
    v ∉ (ClassFieldTheory.GlobalClassFieldComparison.normConductorRayClassModulus F E).finitePart.support := by
  let E := KummerTheory.chosenSimpleKummerExtension F n hn u
  letI := KummerTheory.chosenSimpleKummerExtension_finiteDimensional F n hn u
  letI := KummerTheory.chosenSimpleKummerExtension_isAbelianGalois F n hn hmu u
  letI := NumberField.of_module_finite F E
  dsimp only
  intro h
  exact GlobalClassFieldTheory.GlobalClassFields.mem_ideleClassNorm_narrowFiniteConductor_support_imp_chosenFinitePlace_ramified v h
    (KummerTheory.chosenSimpleKummerExtension_chosenFinitePlaceIsUnramified_of_valuation_eq_one n hn hmu u v hu hv)

theorem sextic_norm_conductor_support {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (I : A.Exterior) (u : A.R) (hu : A.Generates I u) :
    let hn : (6 : F) ≠ 0 := by norm_num
    let a := Units.mk0 (u : F) (by exact_mod_cast hu.1)
    let E := KummerTheory.chosenSimpleKummerExtension F (6 : ℕ+) hn a
    letI := KummerTheory.chosenSimpleKummerExtension_finiteDimensional F (6 : ℕ+) hn a
    letI := KummerTheory.chosenSimpleKummerExtension_isAbelianGalois F (6 : ℕ+) hn
      A.primitive_sixth_root a
    letI := NumberField.of_module_finite F E
    ↑(ClassFieldTheory.GlobalClassFieldComparison.normConductorRayClassModulus F E).finitePart.support ⊆
      ((A.Sf : Set (HeightOneSpectrum (𝓞 F))) ∪ {v | I.val ≤ v.asIdeal}) := by
  let hn : (6 : F) ≠ 0 := by norm_num
  let a := Units.mk0 (u : F) (by exact_mod_cast hu.1)
  let E := KummerTheory.chosenSimpleKummerExtension F (6 : ℕ+) hn a
  letI := KummerTheory.chosenSimpleKummerExtension_finiteDimensional F (6 : ℕ+) hn a
  letI := KummerTheory.chosenSimpleKummerExtension_isAbelianGalois F (6 : ℕ+) hn A.primitive_sixth_root a
  letI := NumberField.of_module_finite F E
  dsimp only
  intro v hv
  by_cases hvS : v ∈ A.Sf
  · exact Or.inl hvS
  · right
    by_contra hI
    have hval := ArithmeticContext.actual_generator_valuation_unit A I u a hu rfl v hvS hI
    have hsix : v.valuation F (6 : F) = 1 := by
      convert (v.valuation_eq_one_iff_notMem (K := F) (r := (6 : 𝓞 F))).2
        (fun h => hvS (A.above_six v h)) using 1 <;> norm_cast
    exact kummer_norm_conductor_prime_absent (6 : ℕ+) hn A.primitive_sixth_root a v hval hsix hv

private theorem kummer_conductor_support {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (σ : F →+* ℂ) (I : A.Exterior)
    (u : A.R) (hu : A.Generates I u)
    (χ : Detector.PrimitiveFrequencyCharacter F)
    (hχ : Detector.IsKummerFrequencyCharacter F A.zeta12 σ
      (A.Sf : Set (HeightOneSpectrum (𝓞 F)))
      (Units.mk0 (u : F) (by exact_mod_cast hu.1)) χ) :
    Detector.conductorSupportedOn F
      ((A.Sf : Set (HeightOneSpectrum (𝓞 F))) ∪ {v | I.val ≤ v.asIdeal}) χ := by
  intro v hv
  by_cases hvS : v ∈ A.Sf
  · exact Or.inl hvS
  · right
    by_contra hnot
    have hvu := ArithmeticContext.actual_generator_valuation_unit A I u
      (Units.mk0 (u : F) (by exact_mod_cast hu.1)) hu rfl v hvS hnot
    have hcop := (hχ v hvS hvu).1
    have : v.asIdeal = ⊤ := by simpa [sup_eq_left.mpr hv] using hcop
    exact v.isPrime.ne_top this

theorem kummer_inducer_exists {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (σ : F →+* ℂ) (I : A.Exterior)
    (u : A.R) (hu : A.Generates I u) :
    ∃ χ : Detector.PrimitiveFrequencyCharacter F,
      Detector.IsKummerFrequencyCharacter F A.zeta12 σ
        (A.Sf : Set (HeightOneSpectrum (𝓞 F)))
        (Units.mk0 (u : F) (by exact_mod_cast hu.1)) χ ∧
      Detector.conductorSupportedOn F
        ((A.Sf : Set (HeightOneSpectrum (𝓞 F))) ∪ {v | I.val ≤ v.asIdeal}) χ ∧
      (∀ J : Ideal (𝓞 F), J ≠ ⊥ → J ⊔ χ.conductor = ⊤ →
        χ.character J ^ (6 : ℕ) = 1) := by
  obtain ⟨χ, hχ⟩ : ∃ χ : Detector.PrimitiveFrequencyCharacter F,
      Detector.IsKummerFrequencyCharacter F A.zeta12 σ
        (A.Sf : Set (HeightOneSpectrum (𝓞 F)))
        (Units.mk0 (u : F) (by exact_mod_cast hu.1)) χ := by
    let a := Units.mk0 (u : F) (by exact_mod_cast hu.1)
    let hc := primitive12_totallyComplex F A.zeta12 A.primitive_zeta12
    obtain ⟨m, hm, ρ, χ, hp, _, _, hχ, _⟩ := PrimitiveRay.primitiveRay_exists hc
      (PrimitiveRay.arithmeticSexticArtinCharacter A.zeta12 A.primitive_zeta12 σ a)
      ⟨6, by norm_num, PrimitiveRay.arithmeticSexticArtinCharacter_pow_six A.zeta12 A.primitive_zeta12 σ a⟩
    refine ⟨⟨m, hm, χ, hp⟩, ?_⟩
    intro v hv hu
    have hSix : (Ideal.absNorm v.asIdeal).Coprime 6 := by
      have hmod := A.exterior_norm_mod_twelve v hv
      have hmod6 : Ideal.absNorm v.asIdeal % 6 = 1 := by omega
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod6]
      norm_num
    have hn := PrimitiveRay.arithmeticSextic_primitiveRay_support A.zeta12 A.primitive_zeta12 σ a hc m hm χ hp hχ v hSix hu
    have hcop : v.asIdeal ⊔ m = ⊤ := by
      exact v.isMaximal.out.2 _
        (lt_of_le_of_ne le_sup_left (fun h => hn (h ▸ le_sup_right)))
    refine ⟨hcop, ?_⟩
    obtain ⟨j, hj, heq⟩ := PrimitiveRay.arithmeticSexticArtinCharacter_prime A.zeta12 A.primitive_zeta12 σ a v hSix hu
    refine ⟨j, hj, ?_⟩
    have hv' : v ∉ (RayClassBridge.narrowIdealModulus F m hm).finitePart.support := by
      simpa only [← Finset.mem_coe, RayClassBridge.narrowIdealModulus_support, Set.mem_setOf_eq] using hn
    rw [← RayClassBridge.ideleClassCharacter_finitePrimeIdele F hc m hm χ v hv', hχ]
    exact heq
  exact ⟨χ, hχ, kummer_conductor_support A σ I u hu χ hχ,
    Detector.Conductor.global_kummer_sixth_power F A.zeta12
      A.primitive_zeta12 σ (A.Sf : Set _) A.Sf.finite_toSet
      (Units.mk0 (u : F) (by exact_mod_cast hu.1)) χ hχ⟩

end DedekindZetaZeroFree.FrequencyCharacterMasks.KummerConductors

end

end

section

open scoped NumberField Classical
open IsDedekindDomain

noncomputable section
namespace DedekindZetaZeroFree.FrequencyCharacterMasks.KummerConductors
set_option autoImplicit false

theorem finite_order_ray {F : Type} [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (η : RayClassCharacter F m) :
    ∃ e : ℕ, 0 < e ∧ ∀ J : Ideal (𝓞 F), J ≠ ⊥ → J ⊔ m = ⊤ → η J ^ e = 1 := by
  let M := RayClassBridge.narrowIdealModulus F m hm
  letI : Finite (ClassFieldTheory.RayClassGroup M) :=
    ClassFieldTheory.rayClassGroup_finite F M
  refine ⟨Nat.card (ClassFieldTheory.RayClassGroup M), Nat.card_pos, ?_⟩
  intro J hJ hcJ
  obtain ⟨_, a, ha, ham, hpos, hspan⟩ :=
    RayUnitary.integral_ideal_pow_card_rayClassGroup_generator F m hm J hJ hcJ
  have hp : ∀ k : ℕ, η (J ^ k) = η J ^ k := by
    intro k
    induction k with
    | zero => simp [η.map_top']
    | succ k ih => rw [pow_succ, η.map_mul', ih, pow_succ]
  rw [← hp, hspan]
  exact η.map_span' a ha ham hpos

 def rawTwist {F : Type} [Field F] [NumberField F]
    (m f : Ideal (𝓞 F)) (η : RayClassCharacter F m) (χ : RayClassCharacter F f) :
    RayClassCharacter F (m * f) where
  toFun J := η J * star (χ J)
  map_mul' I J := by
    rw [η.map_mul', χ.map_mul', star_mul]
    ring
  map_top' := by simp [η.map_top', χ.map_top']
  eq_zero_iff' J := by
    have hc : J ⊔ (m * f) = ⊤ ↔ J ⊔ m = ⊤ ∧ J ⊔ f = ⊤ := by
      simp only [← Ideal.isCoprime_iff_sup_eq, IsCoprime.mul_right_iff]
    simp only [mul_eq_zero, star_eq_zero, η.eq_zero_iff', χ.eq_zero_iff']
    tauto
  map_span' a ha hm hpos := by
    rw [η.map_span' a ha (Ideal.mul_le_left hm) hpos,
      χ.map_span' a ha (Ideal.mul_le_right hm) hpos, star_one, mul_one]

private theorem product_support {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (D : Set (HeightOneSpectrum (𝓞 F)))
    (hD : (A.Sf : Set _) ⊆ D) (χ : Detector.PrimitiveFrequencyCharacter F)
    (hχD : Detector.conductorSupportedOn F D χ)
    (f : Ideal (𝓞 F)) (hf : A.modulus * χ.conductor ≤ f) :
    ∀ v : HeightOneSpectrum (𝓞 F), f ≤ v.asIdeal → v ∈ D := by
  intro v hv
  have hp : A.modulus * χ.conductor ≤ v.asIdeal := hf.trans hv
  rcases v.isPrime.mul_le.mp hp with h | h
  · exact hD (A.modulus_support v h)
  · exact hχD v h

theorem finite_order_twist_inducer_exists {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (η : RayClassCharacter F A.modulus)
    (D : Set (HeightOneSpectrum (𝓞 F))) (hD : (A.Sf : Set _) ⊆ D)
    (χ : Detector.PrimitiveFrequencyCharacter F)
    (hχD : Detector.conductorSupportedOn F D χ)
    (n : ℕ) (hn : 0 < n)
    (hχn : ∀ J : Ideal (𝓞 F), J ≠ ⊥ → J ⊔ χ.conductor = ⊤ →
      χ.character J ^ n = 1) :
    ∃ ψ : Detector.PrimitiveFrequencyCharacter F,
      (∀ J : Ideal (𝓞 F), J ≠ ⊥ →
        J ⊔ (A.modulus * χ.conductor * ψ.conductor) = ⊤ →
        ψ.character J = η J * star (χ.character J)) ∧
      Detector.conductorSupportedOn F D ψ ∧
      (∃ e : ℕ, 0 < e ∧
        ∀ J : Ideal (𝓞 F), J ≠ ⊥ → J ⊔ ψ.conductor = ⊤ →
          ψ.character J ^ e = 1) := by
  let m := A.modulus * χ.conductor
  have hm : m ≠ ⊥ := mul_ne_zero A.modulus_ne_zero χ.conductor_ne_zero
  let τ := rawTwist A.modulus χ.conductor η χ.character
  let hc := primitive12_totallyComplex F A.zeta12 A.primitive_zeta12
  let Φ : IdeleClassGroup F →ₜ* ℂˣ :=
    ⟨RayClassBridge.ideleClassCharacter F hc m hm τ,
      RayClassBridge.ideleClassCharacter_continuous F hc m hm τ⟩
  obtain ⟨f, hf, ρ, ω, hω, _, _, hωΦ, _⟩ :=
    PrimitiveRay.primitiveRay_exists hc Φ
      ⟨Nat.card (ClassFieldTheory.RayClassGroup
        (RayClassBridge.narrowIdealModulus F m hm)),
        RayClassBridge.ideleClassCharacter_exponent_pos F m hm,
        RayClassBridge.ideleClassCharacter_pow_card F hc m hm τ⟩
  let ψ : Detector.PrimitiveFrequencyCharacter F := ⟨f, hf, ω, hω⟩
  refine ⟨ψ, ?_, ?_, finite_order_ray f hf ω⟩
  · intro J hJ hcJ
    have hcm : J ⊔ m = ⊤ :=
      top_unique (hcJ ▸ sup_le_sup_left (Ideal.mul_le_left : m * f ≤ m) J)
    have hcf : J ⊔ f = ⊤ :=
      top_unique (hcJ ▸ sup_le_sup_left (Ideal.mul_le_right : m * f ≤ f) J)
    have hid := congrArg (fun z : ℂˣ => (z : ℂ))
      (hωΦ (QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
        (RayClassBridge.idealIdele F J hJ)))
    change (RayClassBridge.ideleClassCharacter F hc f hf ω
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
        (RayClassBridge.idealIdele F J hJ)) : ℂ) =
      (RayClassBridge.ideleClassCharacter F hc m hm τ
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
        (RayClassBridge.idealIdele F J hJ)) : ℂ) at hid
    change ω J = τ J
    simpa only [RayClassBridge.ideleClassCharacter_idealIdele F hc f hf ω J hJ hcf,
      RayClassBridge.ideleClassCharacter_idealIdele F hc m hm τ J hJ hcm] using hid
  · intro v hv
    by_contra hvD
    have hnot : ¬ m ≤ v.asIdeal := by
      intro h
      exact hvD (product_support A D hD χ hχD m le_rfl v h)
    exact PrimitiveRay.primitiveRay_support hc Φ f hf ω hω hωΦ v
      (fun t ht => RayClassBridge.ideleClassCharacter_finitePlaceIdeleClass_unit_of_not_dvd
        F hc m hm τ v hnot t ht) hv

end DedekindZetaZeroFree.FrequencyCharacterMasks.KummerConductors

end

end

section

open scoped NumberField Classical
open IsDedekindDomain

noncomputable section
namespace DedekindZetaZeroFree.FrequencyCharacterMasks.KummerConductors
set_option autoImplicit false

open LocalFiniteSums CorrectionFactors

theorem exterior_prime_identification {F : Type} [Field F] [NumberField F]
    {A : SArithmeticData F} {σ : F →+* ℂ}
    {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}
    {C : A.GeneralArithmeticContext σ η hS}
    (U : Frequency C) (χ ψ : Detector.PrimitiveFrequencyCharacter F)
    (hχ : Detector.IsKummerFrequencyCharacter F A.zeta12 σ
      (A.Sf : Set (HeightOneSpectrum (𝓞 F)))
      (Units.mk0 (U.u : F) (by exact_mod_cast U.generates.1)) χ)
    (hψ : Detector.conductorSupportedOn F
      ((A.Sf : Set (HeightOneSpectrum (𝓞 F))) ∪ {v | U.ideal.val ≤ v.asIdeal}) ψ)
    (htwist : ∀ J : Ideal (𝓞 F), J ≠ ⊥ →
      J ⊔ (A.modulus * χ.conductor * ψ.conductor) = ⊤ →
      ψ.character J = η J * star (χ.character J)) :
    ∀ p : ExteriorPrime A, (U.j p).val = 0 →
      (p.val.asIdeal ⊔ χ.conductor = ⊤ ∧ p.val.asIdeal ⊔ ψ.conductor = ⊤) ∧
      (chi (σ := σ) p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) =
        χ.character p.val.asIdeal ∧
      η p.val.asIdeal * star (chi (σ := σ) p
        (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u)) =
        ψ.character p.val.asIdeal) := by
  classical
  intro p hj
  have hv : p.val ∉ A.Sf :=
    ArithmeticContext.actual_exterior_prime_outside A (primeIdeal p) p.val rfl
  have he : idealPrimeExponent p.val.asIdeal U.ideal.val = 0 := hj
  have hnot : ¬ U.ideal.val ≤ p.val.asIdeal := by
    intro hle
    have hm := (UniqueFactorizationMonoid.mem_normalizedFactors_iff U.ideal.property.1).mpr
      ⟨p.val.prime, Ideal.dvd_iff_le.mpr hle⟩
    exact (Multiset.count_eq_zero.mp he) hm
  have huval : p.val.valuation F (U.u : F) = 1 := by
    exact ArithmeticContext.actual_generator_valuation_unit A U.ideal U.u
      (Units.mk0 (U.u : F) (by exact_mod_cast U.generates.1)) U.generates rfl p.val hv hnot
  obtain ⟨hpc, j, hjval, hjchar⟩ := hχ p.val hv huval
  have hpp : p.val.asIdeal ⊔ ψ.conductor = ⊤ := by
    apply (codisjoint_iff.mp ((Ideal.isMaximal_def.mp p.val.isMaximal).not_le_iff_codisjoint.mp ?_))
    intro hle
    rcases hψ p.val hle with h | h
    · exact hv h
    · exact hnot h
  have hpm : p.val.asIdeal ⊔ A.modulus = ⊤ := by
    apply (codisjoint_iff.mp ((Ideal.isMaximal_def.mp p.val.isMaximal).not_le_iff_codisjoint.mp ?_))
    intro hle
    exact hv (A.modulus_support p.val hle)
  have htw := htwist p.val.asIdeal p.val.ne_bot (by
    rw [Ideal.sup_mul_eq_of_coprime_right hpp,
      Ideal.sup_mul_eq_of_coprime_right hpc, hpm])
  have hunit : IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) := by
    have hs := U.unitPart_spec p
    rw [hj, pow_zero, one_mul] at hs
    rw [hs.1]
    exact hs.2
  let q := Ideal.Quotient.mk (A.extendIdeal (primeIdeal p))
  let z : A.R := algebraMap (𝓞 F) A.R A.primitive_zeta12.toInteger
  have hz : (z : F) = A.zeta12 := A.primitive_zeta12.coe_toInteger
  have hred : q (z ^ (2 * j.val)) = q U.u ^ ((Ideal.absNorm p.val.asIdeal - 1) / 6) := by
    have hlt : p.val.valuation F
        ((U.u ^ ((Ideal.absNorm p.val.asIdeal - 1) / 6) - z ^ (2 * j.val) : A.R) : F) < 1 := by
      simpa only [Units.val_mk0, Subalgebra.coe_sub, Subalgebra.coe_pow, hz, pow_mul] using hjval
    have hzero : q (U.u ^ ((Ideal.absNorm p.val.asIdeal - 1) / 6) - z ^ (2 * j.val)) = 0 := by
      apply (A.exteriorLocalResidueEquiv (primeIdeal p) p.val rfl).injective
      rw [map_zero]
      change (A.exteriorLocalResidueEquiv (primeIdeal p) p.val rfl)
        (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) _) = 0
      rw [A.exteriorLocalResidueEquiv_apply (primeIdeal p) p.val rfl]
      apply (IsLocalRing.residue_eq_zero_iff _).mpr
      apply (Valuation.mem_maximalIdeal_iff (p.val.adicCompletion F) Valued.v).mpr
      change Valued.v ((WithVal.toVal (p.val.valuation F)
        ((U.u ^ ((Ideal.absNorm p.val.asIdeal - 1) / 6) - z ^ (2 * j.val) : A.R) : F) :
        WithVal (p.val.valuation F)) : p.val.adicCompletion F) < 1
      rwa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    rw [map_sub, map_pow] at hzero
    exact (sub_eq_zero.mp hzero).symm
  obtain ⟨u, hu⟩ := hunit
  obtain ⟨k, hk, hkchar, hkred⟩ :=
    A.sexticResidueFamily_normalized.2.1 (primeIdeal p) p.val rfl u
  rw [A.exteriorResidue_card, hu] at hkred
  have hkj : k = j.val :=
    (A.exterior_sextic_primitive (primeIdeal p) p.val.isPrime.ne_top).pow_inj hk j.isLt (by
      have hh := hkred.trans hred.symm
      simpa only [z, ← map_pow, pow_mul] using hh)
  have hchi : chi (σ := σ) p (q U.u) = χ.character p.val.asIdeal := by
    rw [← hu]
    simp only [chi, SArithmeticData.sexticResiduePowerChar, SArithmeticData.sexticExponent,
      show (1 : ℤ) % 6 = 1 from rfl, Int.toNat_one, pow_one, MulChar.ofUnitHom_coe,
      MonoidHom.comp_apply, Units.coe_map, hkchar, hkj, hjchar, pow_mul]
    rfl
  exact ⟨⟨hpc, hpp⟩, hchi, by rw [hchi]; exact htw.symm⟩

end DedekindZetaZeroFree.FrequencyCharacterMasks.KummerConductors

end

end

section

open scoped NumberField Classical
open IsDedekindDomain

noncomputable section
namespace DedekindZetaZeroFree.FrequencyCharacterMasks.KummerConductors
set_option autoImplicit false

open LocalFiniteSums CorrectionFactors

theorem multiplicative_mask_identification {F : Type} [Field F] [NumberField F]
    {A : SArithmeticData F} {σ : F →+* ℂ}
    {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}
    {C : A.GeneralArithmeticContext σ η hS}
    (U : Frequency C) (χ : Detector.PrimitiveFrequencyCharacter F)
    (f : Ideal (𝓞 F) → ℂ) (hone : f ⊤ = 1)
    (hmul : ∀ I J : Ideal (𝓞 F), f (I * J) = f I * f J)
    (houtside : ∀ I : Ideal (𝓞 F), ¬ (I ≠ ⊥ ∧ I ⊔ A.cS = ⊤) → f I = 0)
    (hprime : ∀ p : ExteriorPrime A,
      f p.val.asIdeal = if (U.j p).val = 0 then χ.character p.val.asIdeal else 0) :
    ∀ I : Ideal (𝓞 F), f I = Detector.deletedPrimitiveIdealCoefficient F χ
      ((A.Sf : Set (HeightOneSpectrum (𝓞 F))) ∪ {v | U.ideal.val ≤ v.asIdeal}) I := by
  classical
  let D : Set (HeightOneSpectrum (𝓞 F)) :=
    (A.Sf : Set (HeightOneSpectrum (𝓞 F))) ∪ {v | U.ideal.val ≤ v.asIdeal}
  let g : Ideal (𝓞 F) → ℂ := Detector.deletedPrimitiveIdealCoefficient F χ D
  have hdelete (v : HeightOneSpectrum (𝓞 F)) :
      (∃ w ∈ D, v.asIdeal ≤ w.asIdeal) ↔ v ∈ D := by
    constructor
    · rintro ⟨w, hw, hvw⟩
      have he : v = w := HeightOneSpectrum.ext
        (v.isMaximal.eq_of_le w.isPrime.ne_top hvw)
      simpa [he] using hw
    · intro hv
      exact ⟨v, hv, le_rfl⟩
  have hgprime (v : HeightOneSpectrum (𝓞 F)) :
      g v.asIdeal = if v ∈ D then 0 else χ.character v.asIdeal := by
    simp only [g, Detector.deletedPrimitiveIdealCoefficient, hdelete]
  have hexterior (v : HeightOneSpectrum (𝓞 F)) :
      v.asIdeal ⊔ A.cS = ⊤ ↔ v ∉ A.Sf := by
    constructor
    · intro h hv
      have hc : A.cS ≤ v.asIdeal :=
        v.isPrime.prod_le.mpr ⟨v, hv, le_rfl⟩
      exact v.isPrime.ne_top (top_le_iff.mp (h ▸ sup_le le_rfl hc))
    · intro hv
      by_contra hn
      have he : v.asIdeal = v.asIdeal ⊔ A.cS :=
        v.isMaximal.eq_of_le hn le_sup_left
      have hc : A.cS ≤ v.asIdeal := le_sup_right.trans_eq he.symm
      obtain ⟨w, hw, hwv⟩ := v.isPrime.prod_le.mp hc
      exact hv ((HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top hwv)) ▸ hw)
  have hprimes (v : HeightOneSpectrum (𝓞 F)) : f v.asIdeal = g v.asIdeal := by
    by_cases hv : v ∈ A.Sf
    · rw [houtside v.asIdeal (by simpa [v.ne_bot] using (hexterior v).not.mpr (by simpa using hv)),
        hgprime]
      simp [D, hv]
    · let p : ExteriorPrime A := ⟨v, (hexterior v).mpr hv⟩
      have hj : (U.j p).val = 0 ↔ ¬ U.ideal.val ≤ v.asIdeal := by
        change idealPrimeExponent v.asIdeal U.ideal.val = 0 ↔ _
        rw [idealPrimeExponent, Multiset.count_eq_zero,
          Ideal.mem_normalizedFactors_iff U.ideal.property.1]
        simp [v.isPrime]
      rw [hprime p, hgprime]
      by_cases hd : U.ideal.val ≤ v.asIdeal
      · simp [D, hv, hd, hj.not.mpr (by simpa using hd)]
      · simp [D, hv, hd, hj.mpr hd, p]
  have hgmul (I J : Ideal (𝓞 F)) : g (I * J) = g I * g J := by
    have hd : (∃ v ∈ D, I * J ≤ v.asIdeal) ↔
        (∃ v ∈ D, I ≤ v.asIdeal) ∨ (∃ v ∈ D, J ≤ v.asIdeal) := by
      constructor
      · rintro ⟨v, hv, hIJ⟩
        exact (v.isPrime.mul_le.mp hIJ).elim
          (fun h => Or.inl ⟨v, hv, h⟩) (fun h => Or.inr ⟨v, hv, h⟩)
      · rintro (⟨v, hv, hI⟩ | ⟨v, hv, hJ⟩)
        · exact ⟨v, hv, Ideal.mul_le_left.trans hI⟩
        · exact ⟨v, hv, Ideal.mul_le_right.trans hJ⟩
    simp only [g, Detector.deletedPrimitiveIdealCoefficient, hd]
    split_ifs <;> simp_all [RayClassCharacter.map_mul']
  intro I
  change f I = g I
  refine WfDvdMonoid.induction_on_irreducible (motive := fun I => f I = g I) I ?_ ?_ ?_
  · have hf0 : f ⊥ = 0 := houtside ⊥ (by simp)
    change f ⊥ = g ⊥
    rw [hf0]
    simp [g, Detector.deletedPrimitiveIdealCoefficient,
      (χ.character.eq_zero_iff' ⊥).mpr (Or.inl rfl)]
  · intro I hI
    have he : I = ⊤ := Ideal.isUnit_iff.mp hI
    subst I
    rw [hone]
    have hd : ¬ ∃ v ∈ D, (⊤ : Ideal (𝓞 F)) ≤ v.asIdeal := by
      rintro ⟨v, _, hv⟩
      exact v.isPrime.ne_top (top_le_iff.mp hv)
    simp only [g, Detector.deletedPrimitiveIdealCoefficient, if_neg hd,
      RayClassCharacter.map_top']
  · intro J p hJ hp hInd
    let v : HeightOneSpectrum (𝓞 F) :=
      ⟨p, Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp),
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp).ne_zero⟩
    change f (p * J) = g (p * J)
    rw [hmul, hgmul, hInd, hprimes v]

end DedekindZetaZeroFree.FrequencyCharacterMasks.KummerConductors

end

end

section

open scoped NumberField Classical
open IsDedekindDomain

noncomputable section
namespace DedekindZetaZeroFree.FrequencyCharacterMasks
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open LocalFiniteSums CorrectionFactors

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}
variable {C : A.GeneralArithmeticContext σ η hS}

def plusExteriorCoefficient (U : Frequency C) (I : A.Exterior) : ℂ :=
  A.sexticResiduePowerChar σ I 1 (Ideal.Quotient.mk (A.extendIdeal I) U.u)

def minusExteriorCoefficient (U : Frequency C) (I : A.Exterior) : ℂ :=
  η I.val * star (plusExteriorCoefficient U I)

def plusCoefficient (U : Frequency C) (I : Ideal (𝓞 F)) : ℂ :=
  if hI : I ≠ ⊥ ∧ I ⊔ A.cS = ⊤ then
    plusExteriorCoefficient U ⟨I, hI⟩ else 0

def minusCoefficient (U : Frequency C) (I : Ideal (𝓞 F)) : ℂ :=
  η I * star (plusCoefficient U I)

def frequencyMask (U : Frequency C) : Set (HeightOneSpectrum (𝓞 F)) :=
  (A.Sf : Set (HeightOneSpectrum (𝓞 F))) ∪ {v | U.ideal.val ≤ v.asIdeal}

 def valuationIdeal (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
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
private lemma support_iff (U : Frequency C) (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∉ A.Sf) : U.ideal.val ≤ v.asIdeal ↔ v.valuation F (U.u : F) < 1 := by
  constructor
  · intro h
    have hm : A.extendIdeal U.ideal ≤ valuationIdeal A v hv := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      change v.valuation F (algebraMap (𝓞 F) F a) < 1
      exact (v.valuation_lt_one_iff_mem (K := F) a).mpr (h ha)
    apply hm
    rw [← U.generates.2]
    exact Ideal.mem_span_singleton_self _
  · intro h a ha
    have ham : algebraMap (𝓞 F) A.R a ∈ Ideal.span ({U.u} : Set A.R) := by
      rw [U.generates.2]
      exact Ideal.mem_map_of_mem _ ha
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp ham
    apply (v.valuation_lt_one_iff_mem (K := F) a).mp
    have he := congrArg (fun r : A.R => (r : F)) hy
    change (a : F) = (U.u : F) * (y : F) at he
    change v.valuation F (a : F) < 1
    rw [he, map_mul]
    exact (mul_le_mul_of_nonneg_left (y.property v hv) zero_le).trans_lt (by simpa using h)

theorem frequencyMask_eq_principal_support (U : Frequency C) :
    frequencyMask U = (A.Sf : Set (HeightOneSpectrum (𝓞 F))) ∪
      Detector.exteriorFrequencyPrimeSupport F
        (A.Sf : Set (HeightOneSpectrum (𝓞 F))) U.u := by
  ext v
  simp only [frequencyMask, Detector.exteriorFrequencyPrimeSupport,
    Set.mem_union, Set.mem_setOf_eq]
  by_cases hv : v ∈ A.Sf
  · simp [hv]
  · simp [hv, support_iff U v hv]

private lemma plus_base (U : Frequency C) (I : A.Exterior) :
    plusExteriorCoefficient U I = σ (A.sexticResidue I U.u) := by
  simp only [plusExteriorCoefficient, SArithmeticData.sexticResiduePowerChar,
    SArithmeticData.sexticExponent, show (1 : ℤ) % 6 = 1 from rfl,
    Int.toNat_one, pow_one]
  by_cases hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal I) U.u)
  · change _ = σ (MulChar.ofUnitHom (A.sexticResidueFamily I) _)
    rw [← hx.unit_spec, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
    rfl
  · rw [MulChar.map_nonunit _ hx]
    change 0 = σ (MulChar.ofUnitHom (A.sexticResidueFamily I) _)
    rw [MulChar.map_nonunit _ hx, map_zero]
private lemma plus_ext_mul (U : Frequency C) (I J : A.Exterior) :
    plusExteriorCoefficient U (ExteriorIdealEuler.mul I J) =
      plusExteriorCoefficient U I * plusExteriorCoefficient U J := by
  simp only [plus_base]
  rw [show A.sexticResidue (ExteriorIdealEuler.mul I J) U.u =
    A.sexticResidue I U.u * A.sexticResidue J U.u from
      A.sexticResidueFamily_normalized.2.2 I J _ rfl U.u, map_mul]
private lemma plus_ext_one (U : Frequency C) :
    plusExteriorCoefficient U (ExteriorIdealEuler.one A.cS) = 1 := by
  rw [plus_base]
  rw [show A.sexticResidue (ExteriorIdealEuler.one A.cS) U.u = 1 from
    A.residueValue_top _ _ rfl _, map_one]
private lemma plus_ext_norm (U : Frequency C) (I : A.Exterior) :
    ‖plusExteriorCoefficient U I‖ ≤ 1 := by
  rw [plus_base]
  by_cases hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal I) U.u)
  · change ‖σ (MulChar.ofUnitHom (A.sexticResidueFamily I) _)‖ ≤ 1
    rw [← hx.unit_spec, MulChar.ofUnitHom_coe]
    have hp := A.sexticResidueFamily_normalized.1 I hx.unit
    have hp' : σ ((A.sexticResidueFamily I hx.unit : Fˣ) : F) ^ 6 = 1 := by
      rw [← map_pow]
      simpa using congrArg (fun u : Fˣ => σ (u : F)) hp
    exact (Complex.norm_eq_one_of_pow_eq_one hp' (by decide)).le
  · change ‖σ (MulChar.ofUnitHom (A.sexticResidueFamily I) _)‖ ≤ 1
    rw [MulChar.map_nonunit _ hx, map_zero, norm_zero]
    exact zero_le_one
private lemma plus_ext_pow (U : Frequency C) (I : A.Exterior) (k : ℕ) :
    plusExteriorCoefficient U (ExteriorIdealEuler.pow I k) =
      plusExteriorCoefficient U I ^ k := by
  induction k with
  | zero => simpa [ExteriorIdealEuler.pow, ExteriorIdealEuler.one] using plus_ext_one U
  | succ k ih =>
    have he : ExteriorIdealEuler.pow I (k+1) =
        ExteriorIdealEuler.mul (ExteriorIdealEuler.pow I k) I := by
      apply Subtype.ext; simp [ExteriorIdealEuler.pow, ExteriorIdealEuler.mul, pow_succ]
    rw [he, plus_ext_mul, ih, pow_succ]
private lemma plus_mul (U : Frequency C) (I J : Ideal (𝓞 F)) :
    plusCoefficient U (I * J) = plusCoefficient U I * plusCoefficient U J := by
  have he : (I * J ≠ ⊥ ∧ I * J ⊔ A.cS = ⊤) ↔
      (I ≠ ⊥ ∧ I ⊔ A.cS = ⊤) ∧ (J ≠ ⊥ ∧ J ⊔ A.cS = ⊤) := by
    constructor
    · intro h
      have hI : I ⊔ A.cS = ⊤ := top_unique (by
        rw [← h.2]; exact sup_le_sup_right Ideal.mul_le_left _)
      have hJ : J ⊔ A.cS = ⊤ := top_unique (by
        rw [← h.2]; exact sup_le_sup_right Ideal.mul_le_right _)
      exact ⟨⟨left_ne_zero_of_mul h.1, hI⟩, right_ne_zero_of_mul h.1, hJ⟩
    · rintro ⟨hI,hJ⟩
      refine ⟨mul_ne_zero hI.1 hJ.1, ?_⟩
      rw [Ideal.mul_sup_eq_of_coprime_left hI.2]
      exact hJ.2
  unfold plusCoefficient
  by_cases hI : I ≠ ⊥ ∧ I ⊔ A.cS = ⊤
  · by_cases hJ : J ≠ ⊥ ∧ J ⊔ A.cS = ⊤
    · rw [dif_pos (he.mpr ⟨hI,hJ⟩), dif_pos hI, dif_pos hJ]
      exact plus_ext_mul U ⟨I,hI⟩ ⟨J,hJ⟩
    · rw [dif_neg (fun h => hJ (he.mp h).2), dif_pos hI, dif_neg hJ, mul_zero]
  · rw [dif_neg (fun h => hI (he.mp h).1), dif_neg hI, zero_mul]
private lemma minus_mul (U : Frequency C) (I J : Ideal (𝓞 F)) :
    minusCoefficient U (I * J) = minusCoefficient U I * minusCoefficient U J := by
  simp only [minusCoefficient, RayClassCharacter.map_mul', plus_mul, star_mul]
  ring

theorem actual_coefficients_multiplicative (U : Frequency C) :
    ExteriorIdealEuler.IsCoefficient (plusExteriorCoefficient U) ∧
      ExteriorIdealEuler.IsCoefficient (minusExteriorCoefficient U) ∧
      (∀ I J : Ideal (𝓞 F),
        plusCoefficient U (I * J) = plusCoefficient U I * plusCoefficient U J) ∧
      (∀ I J : Ideal (𝓞 F),
        minusCoefficient U (I * J) = minusCoefficient U I * minusCoefficient U J) := by
  refine ⟨⟨plus_ext_one U, fun I J _ => plus_ext_mul U I J,
    plus_ext_norm U, fun p k => plus_ext_pow U p.val k⟩, ?_, plus_mul U, minus_mul U⟩
  constructor
  · rw [minusExteriorCoefficient, plus_ext_one]
    simp [ExteriorIdealEuler.one, RayClassCharacter.map_top']
  · intro I J h
    rw [minusExteriorCoefficient, plus_ext_mul]
    simp only [minusExteriorCoefficient, ExteriorIdealEuler.mul, RayClassCharacter.map_mul',
      star_mul]
    ring
  · intro I
    rw [minusExteriorCoefficient, norm_mul, norm_star]
    exact mul_le_one₀ (RayUnitary.ray_character_norm_le_one F A.modulus A.modulus_ne_zero η I.val)
      (norm_nonneg _) (plus_ext_norm U I)
  · intro p k
    have hη : η (p.val.val ^ k) = η p.val.val ^ k := by
      induction k with
      | zero => simp [RayClassCharacter.map_top']
      | succ k ih => rw [pow_succ, RayClassCharacter.map_mul', ih, pow_succ]
    rw [minusExteriorCoefficient, plus_ext_pow]
    simp only [minusExteriorCoefficient, ExteriorIdealEuler.pow, hη,
      star_pow, mul_pow]

theorem actual_coefficients_zero_at_frequency_primes
    (U : Frequency C) (p : ExteriorPrime A) (hp : (U.j p).val ≠ 0) :
    chi (σ := σ) p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) = 0 ∧
      η p.val.asIdeal *
        star (chi (σ := σ) p
          (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u)) = 0 ∧
      plusCoefficient U p.val.asIdeal = 0 ∧
      minusCoefficient U p.val.asIdeal = 0 := by
  letI : Nontrivial (A.R ⧸ A.extendIdeal (primeIdeal p)) :=
    Ideal.Quotient.nontrivial_iff.mpr
      (A.residue_extendIdeal_ne_top (primeIdeal p) p.val.isPrime.ne_top)
  have hg : Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) (generator C p) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← (generator_generates C p).2]
    exact Ideal.mem_span_singleton_self _
  have hu : Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u = 0 := by
    rw [(U.unitPart_spec p).1, map_mul, map_pow, hg, zero_pow hp, zero_mul]
  have hchi : chi (σ := σ) p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) = 0 := by
    rw [hu, MulChar.map_zero]

  have htwist : η p.val.asIdeal * star (chi (σ := σ) p
          (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u)) = 0 := by
    simp [hchi]
  have hplus : plusCoefficient U p.val.asIdeal = 0 := by
    unfold plusCoefficient
    rw [dif_pos ⟨p.val.ne_bot, p.property⟩]
    exact hchi
  refine ⟨hchi, htwist, hplus, ?_⟩
  simp [minusCoefficient, hplus]

structure PrimitiveInducers (U : Frequency C) where
  plus : Detector.PrimitiveFrequencyCharacter F
  minus : Detector.PrimitiveFrequencyCharacter F
  kummer : Detector.IsKummerFrequencyCharacter F A.zeta12 σ
    (A.Sf : Set (HeightOneSpectrum (𝓞 F)))
    (Units.mk0 (U.u : F) (by exact_mod_cast U.generates.1)) plus
  twist : ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
    I ⊔ (A.modulus * plus.conductor * minus.conductor) = ⊤ →
      minus.character I = η I * star (plus.character I)
  plus_support : Detector.conductorSupportedOn F (frequencyMask U) plus
  minus_support : Detector.conductorSupportedOn F (frequencyMask U) minus
  plus_order : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ plus.conductor = ⊤ →
    plus.character I ^ (6 : ℕ) = 1
  minus_order : ∃ e : ℕ, 0 < e ∧
    ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ minus.conductor = ⊤ →
      minus.character I ^ e = 1
  exterior_unramified : ∀ p : ExteriorPrime A, (U.j p).val = 0 →
    p.val.asIdeal ⊔ plus.conductor = ⊤ ∧ p.val.asIdeal ⊔ minus.conductor = ⊤
  exterior_values : ∀ p : ExteriorPrime A, (U.j p).val = 0 →
    chi (σ := σ) p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) =
      plus.character p.val.asIdeal ∧
    η p.val.asIdeal * star (chi (σ := σ) p
      (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u)) =
      minus.character p.val.asIdeal
  plus_mask : ∀ I : Ideal (𝓞 F), plusCoefficient U I =
    Detector.deletedPrimitiveIdealCoefficient F plus (frequencyMask U) I
  minus_mask : ∀ I : Ideal (𝓞 F), minusCoefficient U I =
    Detector.deletedPrimitiveIdealCoefficient F minus (frequencyMask U) I

theorem primitiveInducers_exists (U : Frequency C) :
    Nonempty (PrimitiveInducers U) := by
  obtain ⟨χ, hχ, hχS, hχorder⟩ :=
    KummerConductors.kummer_inducer_exists A σ U.ideal U.u U.generates
  obtain ⟨ψ, htwist, hψS, hψorder⟩ :=
    KummerConductors.finite_order_twist_inducer_exists A η (frequencyMask U)
      Set.subset_union_left χ hχS 6 (by decide) hχorder
  have hprimes := KummerConductors.exterior_prime_identification U χ ψ hχ hψS htwist
  have hplusone : plusCoefficient U ⊤ = 1 := by
    unfold plusCoefficient
    rw [dif_pos ⟨top_ne_bot, by simp⟩]
    exact plus_ext_one U
  have hminusone : minusCoefficient U ⊤ = 1 := by
    simp [minusCoefficient, hplusone, RayClassCharacter.map_top']
  have hplusoutside : ∀ I : Ideal (𝓞 F),
      ¬ (I ≠ ⊥ ∧ I ⊔ A.cS = ⊤) → plusCoefficient U I = 0 := by
    intro I hI
    simp [plusCoefficient, hI]
  have hminusoutside : ∀ I : Ideal (𝓞 F),
      ¬ (I ≠ ⊥ ∧ I ⊔ A.cS = ⊤) → minusCoefficient U I = 0 := by
    intro I hI
    simp [minusCoefficient, hplusoutside I hI]
  have hplusprime : ∀ p : ExteriorPrime A, plusCoefficient U p.val.asIdeal =
      if (U.j p).val = 0 then χ.character p.val.asIdeal else 0 := by
    intro p
    by_cases hp : (U.j p).val = 0
    · rw [if_pos hp]
      unfold plusCoefficient
      rw [dif_pos ⟨p.val.ne_bot, p.property⟩]
      exact (hprimes p hp).2.1
    · rw [if_neg hp]
      exact (actual_coefficients_zero_at_frequency_primes U p hp).2.2.1
  have hminusprime : ∀ p : ExteriorPrime A, minusCoefficient U p.val.asIdeal =
      if (U.j p).val = 0 then ψ.character p.val.asIdeal else 0 := by
    intro p
    by_cases hp : (U.j p).val = 0
    · rw [if_pos hp]
      unfold minusCoefficient plusCoefficient
      rw [dif_pos ⟨p.val.ne_bot, p.property⟩]
      exact (hprimes p hp).2.2
    · rw [if_neg hp]
      exact (actual_coefficients_zero_at_frequency_primes U p hp).2.2.2
  exact ⟨{
    plus := χ
    minus := ψ
    kummer := hχ
    twist := htwist
    plus_support := hχS
    minus_support := hψS
    plus_order := hχorder
    minus_order := hψorder
    exterior_unramified := fun p hp => (hprimes p hp).1
    exterior_values := fun p hp => (hprimes p hp).2
    plus_mask := KummerConductors.multiplicative_mask_identification U χ (plusCoefficient U)
      hplusone (plus_mul U) hplusoutside hplusprime
    minus_mask := KummerConductors.multiplicative_mask_identification U ψ (minusCoefficient U)
      hminusone (minus_mul U) hminusoutside hminusprime
  }⟩

def principalCoefficient (A : SArithmeticData F) (I : Ideal (𝓞 F)) : ℂ :=
  if I ≠ ⊥ ∧ I ⊔ A.cS = ⊤ then 1 else 0

private lemma not_div_iff (A : SArithmeticData F) (I : Ideal (𝓞 F)) :
    (¬ ∃ v ∈ (A.Sf : Set (HeightOneSpectrum (𝓞 F))), I ≤ v.asIdeal) ↔ I ⊔ A.cS = ⊤ := by
  constructor
  · intro h
    apply Ideal.sup_prod_eq_top
    intro v hv
    have hn : ¬ I ≤ v.asIdeal := fun hh => h ⟨v, hv, hh⟩
    exact (Ideal.isMaximal_def.mp v.isMaximal).2 _ (lt_of_le_of_ne le_sup_right (by
      intro he
      exact hn ((le_sup_left : I ≤ I ⊔ v.asIdeal).trans_eq he.symm)))
  · intro h ⟨v, hv, hh⟩
    have hc : A.cS ≤ v.asIdeal :=
      (Ideal.prod_le_inf : A.cS ≤ A.Sf.inf (fun w => w.asIdeal)).trans (Finset.inf_le hv)
    have ht : (⊤ : Ideal (𝓞 F)) ≤ v.asIdeal := by rw [← h]; exact sup_le hh hc
    exact v.isPrime.ne_top (top_unique ht)

theorem principal_mask_exactly_S (A : SArithmeticData F) :
    (Detector.FrequencyPrincipal.principalPrimitive (F := F)).conductor = ⊤ ∧
      (∀ I : Ideal (𝓞 F), principalCoefficient A I =
        Detector.deletedPrimitiveIdealCoefficient F
          (Detector.FrequencyPrincipal.principalPrimitive (F := F))
          (A.Sf : Set (HeightOneSpectrum (𝓞 F))) I) ∧
      (∀ I : A.Exterior, principalCoefficient A I.val = 1) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro I
    unfold principalCoefficient Detector.deletedPrimitiveIdealCoefficient
    by_cases h : ∃ v ∈ (A.Sf : Set (HeightOneSpectrum (𝓞 F))), I ≤ v.asIdeal
    · have hc : I ⊔ A.cS ≠ ⊤ := mt (not_div_iff A I).mpr (not_not.mpr h)
      rw [if_neg (fun hh => hc hh.2), if_pos h]
    · have hc := (not_div_iff A I).mp h
      rw [if_neg h]
      simp only [hc, and_true]
      simp [Detector.FrequencyPrincipal.principalPrimitive,
        Detector.FrequencyPrincipal.principalRay]
  · intro I
    simp [principalCoefficient, I.property.1, I.property.2]

end DedekindZetaZeroFree.FrequencyCharacterMasks

end

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.MaskedMeromorphicContinuation
section








open scoped NumberField Classical
open IsDedekindDomain

noncomputable section
namespace DedekindZetaZeroFree.MaskedHeckeMeromorphic
set_option autoImplicit false

open LocalFiniteSums CorrectionFactors FrequencyCharacterMasks

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}
variable {C : A.GeneralArithmeticContext σ η hS}

inductive Row where
  | principal
  | plus
  | minus
  deriving DecidableEq

def primitive (U : Frequency C) (P : PrimitiveInducers U) :
    Row → Detector.PrimitiveFrequencyCharacter F
  | .principal => Detector.FrequencyPrincipal.principalPrimitive (F := F)
  | .plus => P.plus
  | .minus => P.minus

def deletionSet (U : Frequency C) : Row → Set (HeightOneSpectrum (𝓞 F))
  | .principal => (A.Sf : Set (HeightOneSpectrum (𝓞 F)))
  | .plus => frequencyMask U
  | .minus => frequencyMask U

def coefficient (U : Frequency C) : Row → Ideal (𝓞 F) → ℂ
  | .principal => principalCoefficient A
  | .plus => plusCoefficient U
  | .minus => minusCoefficient U

def incompleteL (U : Frequency C) (i : Row) (s : ℂ) : ℂ :=
  ∑' I : Ideal (𝓞 F), coefficient U i I * (Ideal.absNorm I : ℂ) ^ (-s)

def poleIndicator (ν : Detector.PrimitiveFrequencyCharacter F) : ℕ :=
  if ν.character.IsPrincipal then 1 else 0

def deletionProduct (U : Frequency C) (P : PrimitiveInducers U)
    (i : Row) (s : ℂ) : ℂ :=
  Detector.finiteEulerDeletionMask F (deletionSet U i)
    (fun p => (primitive U P i).character p.asIdeal) s

def quotientRepresentative (U : Frequency C) (P : PrimitiveInducers U)
    (i : Row) (J : ℂ → ℂ) (s : ℂ) : ℂ :=
  J s * deletionProduct U P i s / (s - 1) ^ poleIndicator (primitive U P i)

structure RowContinuation (U : Frequency C) (P : PrimitiveInducers U) (i : Row) where
  J : ℂ → ℂ
  J_holomorphic : AnalyticOnNhd ℂ J {s : ℂ | 0 < s.re}
  J_not_identically_zero : ∃ s : ℂ, 0 < s.re ∧ J s ≠ 0
  deletion_finite : (deletionSet U i).Finite
  B_holomorphic : AnalyticOnNhd ℂ (deletionProduct U P i) {s : ℂ | 0 < s.re}
  B_nowhere_zero : ∀ s : ℂ, 0 < s.re → deletionProduct U P i s ≠ 0
  series : ∀ s : ℂ, 1 < s.re →
    HasSum (fun I : Ideal (𝓞 F) =>
      coefficient U i I * (Ideal.absNorm I : ℂ) ^ (-s))
      (quotientRepresentative U P i J s)
  regular_equality : ∀ s : ℂ, 1 < s.re →
    incompleteL U i s = quotientRepresentative U P i J s
  meromorphic_germs : MeromorphicOn (quotientRepresentative U P i J)
    {s : ℂ | 0 < s.re}

theorem principal_indicator (U : Frequency C) (P : PrimitiveInducers U) :
    poleIndicator (primitive U P .principal) = 1 := by
  change (if (Detector.FrequencyPrincipal.principalPrimitive (F := F)).character.IsPrincipal
    then 1 else 0) = 1
  exact if_pos (Detector.FrequencyPrincipal.principalPrimitive_principal (F := F))

private lemma positive_open : IsOpen {s : ℂ | 0 < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma primitive_series_ne_zero (ν : Detector.PrimitiveFrequencyCharacter F)
    (s : ℂ) (hs : 1 < s.re) :
    (∑' I : Ideal (𝓞 F), ν.character I * (Ideal.absNorm I : ℂ) ^ (-s)) ≠ 0 := by
  have hcoeff := ExteriorIdealEuler.zeroMaskedRay_isCoefficient
    (cS := (⊤ : Ideal (𝓞 F))) ν.conductor ν.conductor_ne_zero ν.character ⊤
  have hn := (ExteriorIdealEuler.exterior_ideal_euler _ hcoeff s hs).2.2.1
  have hsupp : Function.support (fun I : Ideal (𝓞 F) =>
      ν.character I * (Ideal.absNorm I : ℂ) ^ (-s)) ⊆
      {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I ⊔ ⊤ = ⊤} := by
    intro I hI
    refine ⟨?_, by simp⟩
    intro hzero
    have hz : ν.character I = 0 := (ν.character.eq_zero_iff' I).mpr (Or.inl hzero)
    exact hI (by simp [hz])
  have he := tsum_subtype_eq_of_support_subset hsupp
  rw [← he]
  change (∑' I : ExteriorIdeal (⊤ : Ideal (𝓞 F)),
    ν.character I.val * (Ideal.absNorm I.val : ℂ) ^ (-s)) ≠ 0
  simpa only [ExteriorIdealEuler.summand, ExteriorIdealEuler.zeroMaskedRayCoefficient,
    sup_top_eq, if_true] using hn

private lemma primitive_regularizer
    (hF : NumberField.IsTotallyComplex F) (ν : Detector.PrimitiveFrequencyCharacter F) :
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J {s : ℂ | 0 < s.re} ∧
      (∃ s : ℂ, 0 < s.re ∧ J s ≠ 0) ∧
      ∀ s : ℂ, 1 < s.re → HasSum
        (fun I : Ideal (𝓞 F) => ν.character I * (Ideal.absNorm I : ℂ) ^ (-s))
        (J s / (s - 1) ^ poleIndicator ν) := by
  by_cases hp : ν.character.IsPrincipal
  · let H := principalRayHeckeData F hF ν.conductor ν.conductor_ne_zero
      ν.character ν.primitive hp
    have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
    have hne : (2 : ℂ) ≠ 1 := by norm_num
    have hR : H.R 2 ≠ 0 := by
      rw [H.regularized 2 (by norm_num) hne]
      exact mul_ne_zero (sub_ne_zero.mpr hne)
        (by rw [← (H.series 2 h2).tsum_eq]; exact primitive_series_ne_zero ν 2 h2)
    refine ⟨H.R, H.R_holo.analyticOnNhd positive_open, ⟨2, by norm_num, hR⟩, ?_⟩
    intro s hs
    have hs0 : 0 < s.re := lt_trans (by norm_num) hs
    have hs1 : s ≠ 1 := by intro he; subst s; norm_num at hs
    have he : H.R s / (s - 1) ^ poleIndicator ν = H.L s := by
      rw [poleIndicator, if_pos hp, pow_one, H.regularized s hs0 hs1]
      exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs1)
    rw [he]
    exact H.series s hs
  · let H := nonprincipalRayHeckeData F hF ν.conductor ν.conductor_ne_zero
      ν.character ν.primitive hp
    refine ⟨H.L, H.L_holo.analyticOnNhd positive_open, ⟨2, by norm_num, ?_⟩, ?_⟩
    · rw [← (H.series 2 (by norm_num)).tsum_eq]
      exact primitive_series_ne_zero ν 2 (by norm_num)
    · intro s hs
      simpa [poleIndicator, hp] using H.series s hs

private lemma row_deletion_finite (U : Frequency C) (i : Row) :
    (deletionSet U i).Finite := by
  have hf : (frequencyMask U).Finite := by
    rw [frequencyMask_eq_principal_support]
    exact A.Sf.finite_toSet.union
      (Detector.exterior_frequency_support_finite_norm_pos F _ A.Sf.finite_toSet
        U.u U.generates.1).1
  cases i
  · exact A.Sf.finite_toSet
  · exact hf
  · exact hf

private lemma row_coefficient_eq (U : Frequency C) (P : PrimitiveInducers U) (i : Row) :
    coefficient U i = Detector.deletedPrimitiveIdealCoefficient F
      (primitive U P i) (deletionSet U i) := by
  funext I
  cases i
  · exact (principal_mask_exactly_S A).2.1 I
  · exact P.plus_mask I
  · exact P.minus_mask I

theorem masked_hecke_meromorphic
     (U : Frequency C) :
    ∃ P : PrimitiveInducers U, ∀ i : Row, Nonempty (RowContinuation U P i) := by
  obtain ⟨P⟩ := primitiveInducers_exists U
  refine ⟨P, fun i => ?_⟩
  let ν := primitive U P i
  have hD := row_deletion_finite U i
  obtain ⟨J, hJ, hJne, hseries⟩ := primitive_regularizer
    (primitive12_totallyComplex F A.zeta12 A.primitive_zeta12) ν
  have hm : MeromorphicOn (fun s : ℂ => J s / (s - 1) ^ poleIndicator ν)
      {s : ℂ | 0 < s.re} := by
    exact hJ.meromorphicOn.div
      ((analyticOnNhd_id.sub analyticOnNhd_const).pow (poleIndicator ν)).meromorphicOn
  obtain ⟨hBdiff, hBmero, hBs⟩ := Detector.deleted_primitive_L_continuation F ν
    (deletionSet U i) hD {s : ℂ | 0 < s.re}
    (fun s : ℂ => J s / (s - 1) ^ poleIndicator ν) hm hseries
  have hB : AnalyticOnNhd ℂ (deletionProduct U P i) {s : ℂ | 0 < s.re} :=
    hBdiff.differentiableOn.analyticOnNhd positive_open
  have hregular : ∀ s : ℂ, 1 < s.re → HasSum
      (fun I : Ideal (𝓞 F) => coefficient U i I * (Ideal.absNorm I : ℂ) ^ (-s))
      (quotientRepresentative U P i J s) := by
    intro s hs
    rw [row_coefficient_eq U P i]
    simpa only [quotientRepresentative, deletionProduct, ν, div_mul_eq_mul_div]
      using hBs s hs
  refine ⟨{
    J := J
    J_holomorphic := hJ
    J_not_identically_zero := hJne
    deletion_finite := hD
    B_holomorphic := hB
    B_nowhere_zero := ?_
    series := hregular
    regular_equality := fun s hs => (hregular s hs).tsum_eq
    meromorphic_germs := ?_
  }⟩
  · intro s hs
    letI := hD.fintype
    change Detector.finiteEulerDeletionMask F (deletionSet U i)
      (fun p => ν.character p.asIdeal) s ≠ 0
    rw [Detector.finiteEulerDeletionMask, finprod_eq_prod_of_fintype]
    apply Finset.prod_ne_zero_iff.mpr
    intro p _
    exact (Detector.finite_euler_local_factor_nonzero F s.re hs p.val
      (ν.character p.val.asIdeal) s
      (RayUnitary.ray_character_norm_le_one F ν.conductor ν.conductor_ne_zero
        ν.character p.val.asIdeal) le_rfl).2.2
  · exact (hJ.meromorphicOn.mul hB.meromorphicOn).div
      ((analyticOnNhd_id.sub analyticOnNhd_const).pow (poleIndicator ν)).meromorphicOn

end DedekindZetaZeroFree.MaskedHeckeMeromorphic

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.SeparatedHeckeFactors
section









open scoped NumberField Classical

noncomputable section
namespace DedekindZetaZeroFree.InitialSeparatedEuler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CorrectionFactors FrequencyCharacterMasks

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}
variable {C : A.GeneralArithmeticContext σ η hS}

def dirichletSeries (a : A.Exterior → ℂ) (s : ℂ) : ℂ :=
  ∑' I : A.Exterior, ExteriorIdealEuler.summand a s I

def plusL (U : Frequency C) (s : ℂ) : ℂ :=
  dirichletSeries (plusExteriorCoefficient U) s

def minusL (U : Frequency C) (s : ℂ) : ℂ :=
  dirichletSeries (minusExteriorCoefficient U) s

def zetaS (A : SArithmeticData F) (s : ℂ) : ℂ :=
  ∑' I : A.Exterior, (Ideal.absNorm I.val : ℂ) ^ (-s)

theorem correction_multipliable_initial (U : Frequency C)
    (ξ w z : ℂ) (hξ : 4 < ξ.re) (hw : 4 < w.re) (hz : 2 < z.re) :
    Multipliable (fun p : LocalFiniteSums.ExteriorPrime A =>
      localFactor C U p ξ w z) := by
  apply multipliable_localFactor C U (ξ, w, z)
  apply Or.inl
  change _ ∧ _ ∧ _
  exact ⟨by linarith, by linarith, by linarith⟩

 def primeEquiv (A : SArithmeticData F) :
    LocalFiniteSums.ExteriorPrime A ≃ ExteriorIdealEuler.PrimeIndex A.cS where
  toFun p := ⟨LocalFiniteSums.primeIdeal p, p.val.prime⟩
  invFun p := ⟨⟨p.val.val, (Ideal.prime_iff_isPrime p.val.property.1).mp p.property,
    p.val.property.1⟩, p.val.property.2⟩
  left_inv p := by rfl
  right_inv p := by rfl

private lemma normPower_eq (p : LocalFiniteSums.ExteriorPrime A) (s : ℂ) :
    (Ideal.absNorm p.val.asIdeal : ℂ) ^ s = LocalFiniteSums.qPower p s := by
  have hn : (0 : ℝ) < (Ideal.absNorm p.val.asIdeal : ℝ) := by
    exact_mod_cast (lt_trans Nat.zero_lt_one
      (NumberField.HeightOneSpectrum.one_lt_absNorm p.val))
  have hne : (Ideal.absNorm p.val.asIdeal : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hn)
  rw [Complex.cpow_def_of_ne_zero hne]
  have hl : Complex.log (Ideal.absNorm p.val.asIdeal : ℂ) =
      (Real.log (Ideal.absNorm p.val.asIdeal : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log hn.le).symm
  rw [hl]
  change Complex.exp _ = Complex.exp (s * _)
  congr 1
  simp only [LocalFiniteSums.Q, SArithmeticData.exteriorNorm, idealNorm,
    LocalFiniteSums.primeIdeal]
  ring

private lemma term_plus (U : Frequency C) (p : LocalFiniteSums.ExteriorPrime A)
    (s : ℂ) :
    ExteriorIdealEuler.primeTerm (plusExteriorCoefficient U) s (primeEquiv A p) =
      W (σ := σ) p U.u s := by
  change plusExteriorCoefficient U (LocalFiniteSums.primeIdeal p) *
    (Ideal.absNorm p.val.asIdeal : ℂ) ^ (-s) = _
  rw [normPower_eq]
  rfl

private lemma term_minus (U : Frequency C) (p : LocalFiniteSums.ExteriorPrime A)
    (s : ℂ) :
    ExteriorIdealEuler.primeTerm (minusExteriorCoefficient U) s (primeEquiv A p) =
      CorrectionFactors.D (σ := σ) (η := η) p U.u s := by
  change minusExteriorCoefficient U (LocalFiniteSums.primeIdeal p) *
    (Ideal.absNorm p.val.asIdeal : ℂ) ^ (-s) = _
  rw [normPower_eq]
  rfl

private lemma term_zeta (p : LocalFiniteSums.ExteriorPrime A) (z : ℂ) :
    ExteriorIdealEuler.primeTerm (fun _ : A.Exterior => (1 : ℂ)) (6 * z)
      (primeEquiv A p) = V p z := by
  change 1 * (Ideal.absNorm p.val.asIdeal : ℂ) ^ (-(6 * z)) = _
  rw [one_mul, normPower_eq]
  unfold V
  congr 1
  ring

theorem initial_separated_euler (U : Frequency C)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (ξ w z : ℂ) (hξ : 4 < ξ.re) (hw : 4 < w.re) (hz : 2 < z.re) :
    minusL U ξ ≠ 0 ∧
      comparisonEulerPoissonSeries F A D U.u ξ w z * minusL U ξ =
        zetaS A (6 * z) * plusL U w *
          H_u C U ξ w z (correction_multipliable_initial U ξ w z hξ hw hz) := by
  have hc := actual_coefficients_multiplicative U
  have hξ1 : 1 < ξ.re := by linarith
  have hw1 : 1 < w.re := by linarith
  have hz1 : 1 < (6 * z).re := by simp; linarith
  have hm := ExteriorIdealEuler.exterior_ideal_euler _ hc.2.1 ξ hξ1
  have hp := ExteriorIdealEuler.exterior_ideal_euler _ hc.1 w hw1
  have hzeta := ExteriorIdealEuler.exterior_ideal_euler _
    (ExteriorIdealEuler.constant_one_isCoefficient A.cS) (6 * z) hz1
  have hne : minusL U ξ ≠ 0 := hm.2.2.1
  refine ⟨hne, ?_⟩
  have hDen : HasProd (fun p : LocalFiniteSums.ExteriorPrime A =>
      1 - CorrectionFactors.D (σ := σ) (η := η) p U.u ξ) (minusL U ξ)⁻¹ := by
    have h := (primeEquiv A).hasProd_iff.mpr hm.2.2.2
    simpa only [Function.comp_def, term_minus, minusL, dirichletSeries] using h
  have hW : HasProd (fun p : LocalFiniteSums.ExteriorPrime A =>
      (1 - W (σ := σ) p U.u w)⁻¹) (plusL U w) := by
    have h := (primeEquiv A).hasProd_iff.mpr hp.2.1
    simpa only [Function.comp_def, ExteriorIdealEuler.factor, term_plus, plusL, dirichletSeries] using h
  have hV : HasProd (fun p : LocalFiniteSums.ExteriorPrime A =>
      (1 - V p z)⁻¹) (zetaS A (6 * z)) := by
    have h := (primeEquiv A).hasProd_iff.mpr hzeta.2.1
    simpa only [Function.comp_def, ExteriorIdealEuler.factor, term_zeta,
      ExteriorIdealEuler.summand, one_mul, zetaS] using h
  have hH := (correction_multipliable_initial U ξ w z hξ hw hz).hasProd
  have hprod := ((hDen.mul hV).mul hW).mul hH
  have hlocal (p : LocalFiniteSums.ExteriorPrime A) :
      LocalFiniteSums.f C p (U.j p) (U.theta p) ξ w z =
      (1 - CorrectionFactors.D (σ := σ) (η := η) p U.u ξ) *
        (1 - V p z)⁻¹ * (1 - W (σ := σ) p U.u w)⁻¹ *
        localFactor C U p ξ w z := by
    obtain ⟨hv, hw'⟩ := prime_factor_separation_denominators_nonzero C U p ξ w z hξ hw hz
    have he := prime_factor_separation C U p ξ w z hξ hw hz
    apply (mul_left_cancel₀ (mul_ne_zero hv hw'))
    calc
      (1 - V p z) * (1 - W (σ := σ) p U.u w) *
          LocalFiniteSums.f C p (U.j p) (U.theta p) ξ w z =
          (1 - CorrectionFactors.D (σ := σ) (η := η) p U.u ξ) *
            localFactor C U p ξ w z := he
      _ = _ := by field_simp
  have hseries : HasProd (fun p : LocalFiniteSums.ExteriorPrime A =>
      LocalFiniteSums.f C p (U.j p) (U.theta p) ξ w z)
      (comparisonEulerPoissonSeries F A D U.u ξ w z) :=
    CRTEulerSeparation.hasProd_local_series U D hD ξ w z hξ hw hz
  have heq := hseries.unique (hprod.congr_fun hlocal)
  change comparisonEulerPoissonSeries F A D U.u ξ w z * minusL U ξ = _
  rw [heq]
  change (minusL U ξ)⁻¹ * zetaS A (6 * z) * plusL U w *
    H_u C U ξ w z (correction_multipliable_initial U ξ w z hξ hw hz) * minusL U ξ = _
  field_simp

theorem initial_separated_euler_quotient (U : Frequency C)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (ξ w z : ℂ) (hξ : 4 < ξ.re) (hw : 4 < w.re) (hz : 2 < z.re) :
    comparisonEulerPoissonSeries F A D U.u ξ w z =
      zetaS A (6 * z) * plusL U w *
        H_u C U ξ w z (correction_multipliable_initial U ξ w z hξ hw hz) /
          minusL U ξ := by
  obtain ⟨hne, heq⟩ := initial_separated_euler U D hD ξ w z hξ hw hz
  exact (eq_div_iff hne).mpr heq

end DedekindZetaZeroFree.InitialSeparatedEuler

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Corrections.MeromorphicQuotientGluing
section








open scoped NumberField Classical Topology

noncomputable section
namespace DedekindZetaZeroFree.MeromorphicSeparationGluing
set_option autoImplicit false

open LocalFiniteSums CorrectionFactors MaskedHeckeMeromorphic FrequencyCharacterMasks

def initialRegion : Set Coordinates :=
  {x | 4 < x.1.re ∧ 4 < x.2.1.re ∧ 2 < x.2.2.re}

def openPolydisc (c : Coordinates) (r : ℝ × ℝ × ℝ) : Set Coordinates :=
  {x | x.1 ∈ Metric.ball c.1 r.1 ∧
    x.2.1 ∈ Metric.ball c.2.1 r.2.1 ∧ x.2.2 ∈ Metric.ball c.2.2 r.2.2}

def SeparatelyHolomorphicOn (f : Coordinates → ℂ) (S : Set Coordinates) : Prop :=
  (∀ w z : ℂ, DifferentiableOn ℂ (fun ξ => f (ξ, w, z))
    {ξ : ℂ | (ξ, w, z) ∈ S}) ∧
  (∀ ξ z : ℂ, DifferentiableOn ℂ (fun w => f (ξ, w, z))
    {w : ℂ | (ξ, w, z) ∈ S}) ∧
  (∀ ξ w : ℂ, DifferentiableOn ℂ (fun z => f (ξ, w, z))
    {z : ℂ | (ξ, w, z) ∈ S})

def regularLocus (D : Coordinates → ℂ) : Set Coordinates :=
  {x | x ∈ Omega ∧ D x ≠ 0}

def CrossMultipliedOn (N D N' D' : Coordinates → ℂ)
    (S : Set Coordinates) : Prop :=
  ∀ x ∈ S, N x * D' x = N' x * D x

structure GlobalQuotientCertificate (N D G : Coordinates → ℂ) : Prop where
  numerator_continuous : ContinuousOn N Omega
  denominator_continuous : ContinuousOn D Omega
  numerator_separately_holomorphic : SeparatelyHolomorphicOn N Omega
  denominator_separately_holomorphic : SeparatelyHolomorphicOn D Omega
  denominator_not_identically_zero : ∀ (c : Coordinates) (r : ℝ × ℝ × ℝ),
    0 < r.1 → 0 < r.2.1 → 0 < r.2.2 →
    (openPolydisc c r).Nonempty → openPolydisc c r ⊆ Omega →
    ∃ x ∈ openPolydisc c r, D x ≠ 0
  regular_locus_open : IsOpen (regularLocus D)
  initial_cleared_identity : ∀ x ∈ Omega ∩ initialRegion, D x * G x = N x
  initial_regular_equality : ∀ x ∈ regularLocus D ∩ initialRegion, G x = N x / D x

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}
variable {C : A.GeneralArithmeticContext σ η hS}

def numerator (U : Frequency C) (P : PrimitiveInducers U)
    (R : ∀ i : Row, RowContinuation U P i) (x : Coordinates) : ℂ :=
  (∏' p : ExteriorPrime A, localFactor C U p x.1 x.2.1 x.2.2) *
    (R .principal).J (6 * x.2.2) * deletionProduct U P .principal (6 * x.2.2) *
    (R .plus).J x.2.1 * deletionProduct U P .plus x.2.1 *
    (x.1 - 1) ^ poleIndicator (primitive U P .minus)

def denominator (U : Frequency C) (P : PrimitiveInducers U)
    (R : ∀ i : Row, RowContinuation U P i) (x : Coordinates) : ℂ :=
  (6 * x.2.2 - 1) * (x.2.1 - 1) ^ poleIndicator (primitive U P .plus) *
    (R .minus).J x.1 * deletionProduct U P .minus x.1

private lemma omega_positive {x : Coordinates} (hx : x ∈ Omega) :
    0 < x.1.re ∧ 0 < x.2.1.re ∧ 0 < (6 * x.2.2).re := by
  rcases hx with hx | hx <;>
    simp only [omegaFirst, omegaSecond, Set.mem_setOf_eq] at hx <;>
    norm_num [Complex.mul_re] at * <;>
    refine ⟨?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2.1, hx.2.2]
private lemma diff_sep {f : Coordinates → ℂ} (hf : DifferentiableOn ℂ f Omega) :
    SeparatelyHolomorphicOn f Omega := by
  refine ⟨?_, ?_, ?_⟩
  · intro w z
    exact hf.comp (differentiable_id.prodMk ((differentiable_const w).prodMk
      (differentiable_const z))).differentiableOn (fun _ h => h)
  · intro ξ z
    exact hf.comp ((differentiable_const ξ).prodMk (differentiable_id.prodMk
      (differentiable_const z))).differentiableOn (fun _ h => h)
  · intro ξ w
    exact hf.comp ((differentiable_const ξ).prodMk ((differentiable_const w).prodMk
      differentiable_id)).differentiableOn (fun _ h => h)
private lemma ball_ne (c a : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ Metric.ball c r, x ≠ a := by
  by_cases h : c = a
  · subst c
    have hb : ∀ᶠ x in 𝓝[≠] a, x ∈ Metric.ball a r :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds a hr)
    have hn : ∀ᶠ x in 𝓝[≠] a, x ≠ a := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
    exact (hb.and hn).exists
  · exact ⟨c, Metric.mem_ball_self hr, h⟩
private lemma row_matches (U : Frequency C) (s : ℂ) :
    incompleteL U .principal s = InitialSeparatedEuler.zetaS A s ∧
    incompleteL U .plus s = InitialSeparatedEuler.plusL U s ∧
    incompleteL U .minus s = InitialSeparatedEuler.minusL U s := by
  have hsupport (i : Row) : Function.support (fun I : Ideal (𝓞 F) =>
      coefficient U i I * (Ideal.absNorm I : ℂ) ^ (-s)) ⊆
      {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I ⊔ A.cS = ⊤} := by
    intro I hI
    by_contra hn
    change ¬ (I ≠ ⊥ ∧ I ⊔ A.cS = ⊤) at hn
    apply hI
    cases i <;> simp [coefficient, principalCoefficient, plusCoefficient, minusCoefficient, hn]
  have he (i : Row) := (tsum_subtype_eq_of_support_subset (hsupport i)).symm
  refine ⟨?_, ?_, ?_⟩
  · change incompleteL U .principal s = _
    rw [show incompleteL U .principal s = _ from he .principal]
    unfold InitialSeparatedEuler.zetaS
    apply tsum_congr
    intro I
    simp [coefficient, principalCoefficient, I.property.1, I.property.2]
  · change incompleteL U .plus s = _
    rw [show incompleteL U .plus s = _ from he .plus]
    unfold InitialSeparatedEuler.plusL InitialSeparatedEuler.dirichletSeries
    apply tsum_congr
    intro I
    simp [coefficient, plusCoefficient, I.property.1, I.property.2, InitialSeparatedEuler.plusL,
      InitialSeparatedEuler.dirichletSeries, ExteriorIdealEuler.summand]
  · change incompleteL U .minus s = _
    rw [show incompleteL U .minus s = _ from he .minus]
    unfold InitialSeparatedEuler.minusL InitialSeparatedEuler.dirichletSeries
    apply tsum_congr
    intro I
    simp [coefficient, plusCoefficient, minusCoefficient, I.property.1, I.property.2,
      minusExteriorCoefficient, ExteriorIdealEuler.summand]
private lemma factors_regular (U : Frequency C) (P : PrimitiveInducers U)
    (R : ∀ i : Row, RowContinuation U P i) :
    DifferentiableOn ℂ (fun x : Coordinates =>
      (R .principal).J (6*x.2.2) * deletionProduct U P .principal (6*x.2.2) *
      (R .plus).J x.2.1 * deletionProduct U P .plus x.2.1 *
      (x.1-1)^poleIndicator (primitive U P .minus)) Omega ∧
    DifferentiableOn ℂ (denominator U P R) Omega := by
  have hξ : DifferentiableOn ℂ (fun x : Coordinates => x.1) Omega := differentiable_id.fst.differentiableOn
  have hw : DifferentiableOn ℂ (fun x : Coordinates => x.2.1) Omega := differentiable_id.snd.fst.differentiableOn
  have hz : DifferentiableOn ℂ (fun x : Coordinates => 6*x.2.2) Omega :=
    ((differentiable_const (6 : ℂ)).mul differentiable_id.snd.snd).differentiableOn
  have jξ := (R .minus).J_holomorphic.differentiableOn.comp hξ (fun x hx => (omega_positive hx).1)
  have bξ := (R .minus).B_holomorphic.differentiableOn.comp hξ (fun x hx => (omega_positive hx).1)
  have jw := (R .plus).J_holomorphic.differentiableOn.comp hw (fun x hx => (omega_positive hx).2.1)
  have bw := (R .plus).B_holomorphic.differentiableOn.comp hw (fun x hx => (omega_positive hx).2.1)
  have jz := (R .principal).J_holomorphic.differentiableOn.comp hz (fun x hx => (omega_positive hx).2.2)
  have bz := (R .principal).B_holomorphic.differentiableOn.comp hz (fun x hx => (omega_positive hx).2.2)
  exact ⟨((((jz.mul bz).mul jw).mul bw).mul ((hξ.sub_const 1).pow _)),
    (((hz.sub_const 1).mul ((hw.sub_const 1).pow _)).mul jξ).mul bξ⟩
private lemma denominator_nonzero (U : Frequency C) (P : PrimitiveInducers U)
    (R : ∀ i : Row, RowContinuation U P i) (c : Coordinates) (r : ℝ × ℝ × ℝ)
    (hr1 : 0 < r.1) (hr2 : 0 < r.2.1) (hr3 : 0 < r.2.2)
    (hsub : openPolydisc c r ⊆ Omega) :
    ∃ x ∈ openPolydisc c r, denominator U P R x ≠ 0 := by
  obtain ⟨w, hw, hw1⟩ := ball_ne c.2.1 1 hr2
  obtain ⟨z, hz, hz1⟩ := ball_ne c.2.2 (1/6) hr3
  have hξpos : ∀ ξ ∈ Metric.ball c.1 r.1, 0 < ξ.re := fun ξ hξ =>
    (omega_positive (hsub (show (ξ,w,z) ∈ openPolydisc c r from ⟨hξ, hw, hz⟩))).1
  have hj : ∃ ξ ∈ Metric.ball c.1 r.1, (R .minus).J ξ ≠ 0 := by
    by_contra hn
    have hzero : ∀ ξ ∈ Metric.ball c.1 r.1, (R .minus).J ξ = 0 := by
      simpa only [not_exists, not_and, not_not] using hn
    have heq := (R .minus).J_holomorphic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_re_gt 0).isPreconnected (hξpos c.1 (Metric.mem_ball_self hr1))
      (by filter_upwards [Metric.ball_mem_nhds c.1 hr1] with ξ hξ; exact hzero ξ hξ)
    obtain ⟨s, hs, hns⟩ := (R .minus).J_not_identically_zero
    exact hns (heq hs)
  obtain ⟨ξ, hξ, hjξ⟩ := hj
  refine ⟨(ξ,w,z), ⟨hξ,hw,hz⟩, ?_⟩
  unfold denominator
  have hz6 : 6*z-1 ≠ 0 := by intro he; apply hz1; linear_combination he / 6
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hz6 (pow_ne_zero _ (sub_ne_zero.mpr hw1))) hjξ)
    ((R .minus).B_nowhere_zero ξ (hξpos ξ hξ))
private lemma initial_identity (U : Frequency C) (P : PrimitiveInducers U)
    (R : ∀ i : Row, RowContinuation U P i)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (x : Coordinates) (hx : x ∈ Omega ∩ initialRegion) :
    denominator U P R x * comparisonEulerPoissonSeries F A D U.u x.1 x.2.1 x.2.2 =
      numerator U P R x := by
  obtain ⟨hξ, hw, hz⟩ := hx.2
  have hz6 : 1 < (6*x.2.2).re := by
    norm_num [Complex.mul_re] at *; linarith
  have he := (InitialSeparatedEuler.initial_separated_euler U D hD x.1 x.2.1 x.2.2 hξ hw hz).2
  rw [← (row_matches U x.1).2.2, ← (row_matches U x.2.1).2.1,
    ← (row_matches U (6*x.2.2)).1] at he
  rw [(R .minus).regular_equality _ (by linarith),
    (R .plus).regular_equality _ (by linarith), (R .principal).regular_equality _ hz6] at he
  unfold quotientRepresentative at he
  rw [principal_indicator] at he
  simp only [pow_one, H_u] at he
  have hnξ : x.1 - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re (sub_eq_zero.mp h); simp at this; linarith
  have hnw : x.2.1 - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re (sub_eq_zero.mp h); simp at this; linarith
  have hnz : 6*x.2.2 - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re (sub_eq_zero.mp h); simp at this; linarith
  field_simp [hnξ, hnw, hnz] at he
  unfold numerator denominator
  linear_combination he

theorem meromorphic_separation_gluing
     (U : Frequency C)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction) :
    ∃ (P : PrimitiveInducers U) (R : ∀ i : Row, RowContinuation U P i),
      GlobalQuotientCertificate (numerator U P R) (denominator U P R)
        (fun x => comparisonEulerPoissonSeries F A D U.u x.1 x.2.1 x.2.2) := by
  obtain ⟨P, hP⟩ := masked_hecke_meromorphic U
  let R : ∀ i : Row, RowContinuation U P i := fun i => Classical.choice (hP i)
  have hreg := factors_regular U P R
  let H : Coordinates → ℂ := fun x => ∏' p : ExteriorPrime A, localFactor C U p x.1 x.2.1 x.2.2
  have hH : ContinuousOn H Omega := by
    exact continuousOn_iff_continuous_restrict.mpr (continuous_H_u C U)
  have hHs : SeparatelyHolomorphicOn H Omega :=
    ⟨differentiableOn_H_u_xi C U, differentiableOn_H_u_w C U, differentiableOn_H_u_z C U⟩
  have hn : ContinuousOn (numerator U P R) Omega := by
    convert hH.mul hreg.1.continuousOn using 1
    ext x
    simp only [numerator, H, Pi.mul_apply]
    ring
  have hns : SeparatelyHolomorphicOn (numerator U P R) Omega := by
    have hs := diff_sep hreg.1
    refine ⟨?_, ?_, ?_⟩
    · intro w z
      convert (hHs.1 w z).mul (hs.1 w z) using 1
      ext ξ
      simp only [numerator, H, Pi.mul_apply]; ring
    · intro ξ z
      convert (hHs.2.1 ξ z).mul (hs.2.1 ξ z) using 1
      ext w
      simp only [numerator, H, Pi.mul_apply]; ring
    · intro ξ w
      convert (hHs.2.2 ξ w).mul (hs.2.2 ξ w) using 1
      ext z
      simp only [numerator, H, Pi.mul_apply]; ring
  refine ⟨P, R, ⟨hn, hreg.2.continuousOn, hns, diff_sep hreg.2, ?_, ?_, ?_, ?_⟩⟩
  · intro c r hr1 hr2 hr3 _ hsub
    exact denominator_nonzero U P R c r hr1 hr2 hr3 hsub
  · exact hreg.2.continuousOn.isOpen_inter_preimage isOpen_Omega (isOpen_compl_singleton)
  · exact initial_identity U P R D hD
  · intro x hx
    exact (eq_div_iff hx.1.2).mpr (by
      rw [mul_comm]; exact initial_identity U P R D hD x ⟨hx.1.1, hx.2⟩)

 def c₁ : ℝ := (499 / 500 : ℝ) - 1 / 100000
 def c₂ : ℝ := (3 / 1000 : ℝ) - 1 / 100000
 def c₃ : ℝ := (2 / 5 : ℝ) - 1 / 100000
 def c₂' : ℝ := (19 / 20 : ℝ) - 1 / 100000
 def c₃' : ℝ := (4 / 25 : ℝ) - 1 / 100000

private lemma c₂_lt_four : c₂ < 4 := by norm_num [c₂]
private lemma c₃_lt_two : c₃ < 2 := by norm_num [c₃]
private lemma c₁_lt_four : c₁ < 4 := by norm_num [c₁]
private lemma c₂_lt_c₂' : c₂ < c₂' := by norm_num [c₂, c₂']
private lemma c₃'_lt_c₃ : c₃' < c₃ := by norm_num [c₃, c₃']
private lemma c₃'_lt_two : c₃' < 2 := by norm_num [c₃']

private lemma mem_omegaFirst {x : Coordinates} :
    x ∈ omegaFirst ↔ c₁ < x.1.re ∧ c₂ < x.2.1.re ∧ c₃ < x.2.2.re := by
  simp [omegaFirst, c₁, c₂, c₃]

private lemma mem_omegaSecond {x : Coordinates} :
    x ∈ omegaSecond ↔ c₁ < x.1.re ∧ c₂' < x.2.1.re ∧ c₃' < x.2.2.re := by
  simp [omegaSecond, c₁, c₂', c₃']

private lemma mem_Omega_iff {x : Coordinates} :
    x ∈ Omega ↔ (c₁ < x.1.re ∧ c₂ < x.2.1.re ∧ c₃ < x.2.2.re) ∨
      (c₁ < x.1.re ∧ c₂' < x.2.1.re ∧ c₃' < x.2.2.re) := by
  rw [Omega, Set.mem_union, mem_omegaFirst, mem_omegaSecond]

private lemma slice_fst {w z : ℂ} (hw : 4 < w.re) (hz : 2 < z.re) :
    {ξ : ℂ | ((ξ, w, z) : Coordinates) ∈ Omega} = {ξ : ℂ | c₁ < ξ.re} := by
  ext ξ
  change ((ξ, w, z) : Coordinates) ∈ Omega ↔ c₁ < ξ.re
  rw [mem_Omega_iff]
  constructor
  · intro h
    rcases h with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · exact h1
    · exact h1
  · intro h
    exact Or.inl ⟨h, lt_trans c₂_lt_four hw, lt_trans c₃_lt_two hz⟩

private lemma slice_snd {ξ z : ℂ} (hξ : c₁ < ξ.re) (hz : 2 < z.re) :
    {w : ℂ | ((ξ, w, z) : Coordinates) ∈ Omega} = {w : ℂ | c₂ < w.re} := by
  ext w
  change ((ξ, w, z) : Coordinates) ∈ Omega ↔ c₂ < w.re
  rw [mem_Omega_iff]
  constructor
  · intro h
    rcases h with ⟨_, h1, _⟩ | ⟨_, h1, _⟩
    · exact h1
    · exact lt_trans c₂_lt_c₂' h1
  · intro h
    exact Or.inl ⟨hξ, h, lt_trans c₃_lt_two hz⟩

private lemma slice_trd_first {ξ w : ℂ} (hξ : c₁ < ξ.re) (hw : c₂ < w.re)
    (hw' : ¬ c₂' < w.re) :
    {z : ℂ | ((ξ, w, z) : Coordinates) ∈ Omega} = {z : ℂ | c₃ < z.re} := by
  ext z
  change ((ξ, w, z) : Coordinates) ∈ Omega ↔ c₃ < z.re
  rw [mem_Omega_iff]
  constructor
  · intro h
    rcases h with ⟨_, _, h1⟩ | ⟨_, h2, _⟩
    · exact h1
    · exact absurd h2 hw'
  · intro h
    exact Or.inl ⟨hξ, hw, h⟩

private lemma slice_trd_second {ξ w : ℂ} (hξ : c₁ < ξ.re) (hw' : c₂' < w.re) :
    {z : ℂ | ((ξ, w, z) : Coordinates) ∈ Omega} = {z : ℂ | c₃' < z.re} := by
  ext z
  change ((ξ, w, z) : Coordinates) ∈ Omega ↔ c₃' < z.re
  rw [mem_Omega_iff]
  constructor
  · intro h
    rcases h with ⟨_, _, h1⟩ | ⟨_, _, h1⟩
    · exact lt_trans c₃'_lt_c₃ h1
    · exact h1
  · intro h
    exact Or.inr ⟨hξ, hw', h⟩

private lemma eq_zero_on_halfSpace (f : ℂ → ℂ) {c d : ℝ} (hcd : c < d)
    (hdiff : DifferentiableOn ℂ f {s : ℂ | c < s.re})
    (hzero : ∀ s : ℂ, d < s.re → f s = 0) :
    ∀ s : ℂ, c < s.re → f s = 0 := by
  have hT : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hU : IsPreconnected {s : ℂ | c < s.re} := (convex_halfSpace_re_gt c).isPreconnected
  have hmem : ∀ s : ℂ, c < s.re → s ∈ {s : ℂ | c < s.re} := fun s hs => hs
  have hzero' : ∀ s : ℂ, d < s.re → s ∈ {s : ℂ | c < s.re} → f s = 0 :=
    fun s hs _ => hzero s hs
  have hball : {s : ℂ | d < s.re} ∈ 𝓝 (((d + 1 : ℝ)) : ℂ) :=
    IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re) (by
      simp only [Set.mem_setOf_eq, Complex.ofReal_re]; linarith)
  intro s hs
  exact (hdiff.analyticOnNhd hT).eqOn_zero_of_preconnected_of_eventuallyEq_zero hU
    (z₀ := (((d + 1 : ℝ)) : ℂ)) (by
      simp only [Set.mem_setOf_eq, Complex.ofReal_re]; linarith)
    (by filter_upwards [hball] with y hy; exact hzero y hy) hs

theorem cross_multiplication_unique (N D N' D' G : Coordinates → ℂ)
    (h : GlobalQuotientCertificate N D G)
    (h' : GlobalQuotientCertificate N' D' G) :
    CrossMultipliedOn N D N' D' Omega := by
  let E : Coordinates → ℂ := fun y => N y * D' y - N' y * D y
  have hEsep : SeparatelyHolomorphicOn E Omega := by
    refine ⟨?_, ?_, ?_⟩
    · intro w z
      show DifferentiableOn ℂ (fun ξ : ℂ =>
        N (ξ, w, z) * D' (ξ, w, z) - N' (ξ, w, z) * D (ξ, w, z)) _
      exact ((h.numerator_separately_holomorphic.1 w z).mul
        (h'.denominator_separately_holomorphic.1 w z)).sub
        ((h'.numerator_separately_holomorphic.1 w z).mul
          (h.denominator_separately_holomorphic.1 w z))
    · intro ξ z
      show DifferentiableOn ℂ (fun w : ℂ =>
        N (ξ, w, z) * D' (ξ, w, z) - N' (ξ, w, z) * D (ξ, w, z)) _
      exact ((h.numerator_separately_holomorphic.2.1 ξ z).mul
        (h'.denominator_separately_holomorphic.2.1 ξ z)).sub
        ((h'.numerator_separately_holomorphic.2.1 ξ z).mul
          (h.denominator_separately_holomorphic.2.1 ξ z))
    · intro ξ w
      show DifferentiableOn ℂ (fun z : ℂ =>
        N (ξ, w, z) * D' (ξ, w, z) - N' (ξ, w, z) * D (ξ, w, z)) _
      exact ((h.numerator_separately_holomorphic.2.2 ξ w).mul
        (h'.denominator_separately_holomorphic.2.2 ξ w)).sub
        ((h'.numerator_separately_holomorphic.2.2 ξ w).mul
          (h.denominator_separately_holomorphic.2.2 ξ w))
  have hE0 : ∀ y ∈ Omega ∩ initialRegion, E y = 0 := by
    intro y hy
    obtain ⟨hyO, hyI⟩ := hy
    have h1 := h.initial_cleared_identity y ⟨hyO, hyI⟩
    have h2 := h'.initial_cleared_identity y ⟨hyO, hyI⟩
    have hgoal : N y * D' y - N' y * D y = 0 := by
      rw [← h1, ← h2]
      ring
    exact hgoal

  have step1 : ∀ ξ w z : ℂ, 4 < w.re → 2 < z.re → c₁ < ξ.re → E (ξ, w, z) = 0 := by
    intro ξ w z hw hz hξ
    refine eq_zero_on_halfSpace (fun s : ℂ => E (s, w, z)) c₁_lt_four ?_ ?_ ξ hξ
    · have hd := hEsep.1 w z
      rw [slice_fst hw hz] at hd
      exact hd
    · intro s hs4
      refine hE0 (s, w, z) ⟨?_, ?_⟩
      · rw [mem_Omega_iff]
        exact Or.inl ⟨lt_trans c₁_lt_four hs4, lt_trans c₂_lt_four hw,
          lt_trans c₃_lt_two hz⟩
      · exact ⟨hs4, hw, hz⟩

  have step2 : ∀ ξ w z : ℂ, c₁ < ξ.re → 2 < z.re → c₂ < w.re → E (ξ, w, z) = 0 := by
    intro ξ w z hξ hz hw
    refine eq_zero_on_halfSpace (fun s : ℂ => E (ξ, s, z)) c₂_lt_four ?_ ?_ w hw
    · have hd := hEsep.2.1 ξ z
      rw [slice_snd hξ hz] at hd
      exact hd
    · intro s hs4
      exact step1 ξ s z hs4 hz hξ

  have step3 : ∀ ξ w z : ℂ, c₁ < ξ.re → c₂ < w.re →
      ((ξ, w, z) : Coordinates) ∈ Omega → E (ξ, w, z) = 0 := by
    intro ξ w z hξ hw hxO
    have hzero : ∀ s : ℂ, 2 < s.re → E (ξ, w, s) = 0 := fun s hs => step2 ξ w s hξ hs hw
    by_cases hw' : c₂' < w.re
    · have hd := hEsep.2.2 ξ w
      rw [slice_trd_second hξ hw'] at hd
      have hz : c₃' < z.re := by
        rcases mem_Omega_iff.mp hxO with ⟨_, _, h3⟩ | ⟨_, _, h3⟩
        · exact lt_trans c₃'_lt_c₃ h3
        · exact h3
      exact eq_zero_on_halfSpace (fun s : ℂ => E (ξ, w, s)) c₃'_lt_two hd hzero z hz
    · have hd := hEsep.2.2 ξ w
      rw [slice_trd_first hξ hw hw'] at hd
      have hz : c₃ < z.re := by
        rcases mem_Omega_iff.mp hxO with ⟨_, _, h3⟩ | ⟨_, h2, _⟩
        · exact h3
        · exact absurd h2 hw'
      exact eq_zero_on_halfSpace (fun s : ℂ => E (ξ, w, s)) c₃_lt_two hd hzero z hz
  rintro ⟨ξ, w, z⟩ hxO
  show N (ξ, w, z) * D' (ξ, w, z) = N' (ξ, w, z) * D (ξ, w, z)
  have hzero : E (ξ, w, z) = 0 := by
    rcases mem_Omega_iff.mp hxO with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact step3 ξ w z h1 h2 hxO
    · exact step3 ξ w z h1 (lt_trans c₂_lt_c₂' h2) hxO
  exact sub_eq_zero.mp hzero

end DedekindZetaZeroFree.MeromorphicSeparationGluing

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.LocalEuler.UnitCovariance
section







noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.AllRowEuler.UnitCovariance

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

def residueCoefficient (σ : F →+* ℂ) (I : A.Exterior) (u : A.R) : ℂ :=
  A.sexticResiduePowerChar σ I 1 (Ideal.Quotient.mk (A.extendIdeal I) u)

theorem residueCoefficient_eq (I : A.Exterior) (u : A.R) :
    residueCoefficient σ I u = σ (A.sexticResidue I u) := by
  simp only [residueCoefficient, SArithmeticData.sexticResiduePowerChar,
    SArithmeticData.sexticExponent, show (1 : ℤ) % 6 = 1 from rfl,
    Int.toNat_one, pow_one]
  by_cases hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal I) u)
  · change _ = σ (MulChar.ofUnitHom (A.sexticResidueFamily I) _)
    rw [← hx.unit_spec, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
    rfl
  · rw [MulChar.map_nonunit _ hx]
    change 0 = σ (MulChar.ofUnitHom (A.sexticResidueFamily I) _)
    rw [MulChar.map_nonunit _ hx, map_zero]

theorem residueCoefficient_norm_of_isUnit (I : A.Exterior) (u : A.R)
    (hu : IsUnit (Ideal.Quotient.mk (A.extendIdeal I) u)) :
    ‖residueCoefficient σ I u‖ = 1 := by
  rw [residueCoefficient_eq]
  change ‖σ (MulChar.ofUnitHom (A.sexticResidueFamily I) _)‖ = 1
  rw [← hu.unit_spec, MulChar.ofUnitHom_coe]
  have hp := A.sexticResidueFamily_normalized.1 I hu.unit
  have hp' : σ ((A.sexticResidueFamily I hu.unit : Fˣ) : F) ^ 6 = 1 := by
    rw [← map_pow]
    simpa using congrArg (fun u : Fˣ => σ (u : F)) hp
  exact Complex.norm_eq_one_of_pow_eq_one hp' (by decide)

end DedekindZetaZeroFree.AllRowEuler.UnitCovariance

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Corrections.ThreeVariableProductAndContinuation
section







open scoped NumberField Classical

noncomputable section
namespace DedekindZetaZeroFree.ThreeVariableProduct
set_option autoImplicit false

open LocalFiniteSums CorrectionFactors InitialSeparatedEuler
open FrequencyCharacterMasks MaskedHeckeMeromorphic MeromorphicSeparationGluing

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

theorem three_variable_product (C : A.GeneralArithmeticContext σ η hS) :
    (∀ U : Frequency C,
      (∀ (K : Set Coordinates), IsCompact K → K ⊆ Omega →
        HasProdUniformlyOn
          (fun (p : ExteriorPrime A) (x : Coordinates) =>
            localFactor C U p x.1 x.2.1 x.2.2)
          (fun x : Coordinates =>
            ∏' p : ExteriorPrime A, localFactor C U p x.1 x.2.1 x.2.2) K) ∧
      HasProdLocallyUniformlyOn
        (fun (p : ExteriorPrime A) (x : Coordinates) =>
          localFactor C U p x.1 x.2.1 x.2.2)
        (fun x : Coordinates =>
          ∏' p : ExteriorPrime A, localFactor C U p x.1 x.2.1 x.2.2) Omega ∧
      Continuous (fun x : Omega =>
        H_u C U x.val.1 x.val.2.1 x.val.2.2
          (multipliable_localFactor C U x.val x.property)) ∧
      SeparatelyHolomorphicOn
        (fun x : Coordinates =>
          ∏' p : ExteriorPrime A, localFactor C U p x.1 x.2.1 x.2.2) Omega) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ Cε : ℝ, 0 < Cε ∧
        ∀ (U : Frequency C) (x : Coordinates) (hx : x ∈ Omega),
          ‖H_u C U x.1 x.2.1 x.2.2 (multipliable_localFactor C U x hx)‖ ≤
            Cε * (A.exteriorNorm U.ideal) ^ ε) ∧
    (∀ (U : Frequency C) (D : ComparisonPoissonCoefficientData F A),
      WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction →
      ∀ (ξ w z : ℂ) (hξ : 4 < ξ.re) (hw : 4 < w.re) (hz : 2 < z.re),
        minusL U ξ ≠ 0 ∧
        comparisonEulerPoissonSeries F A D U.u ξ w z =
          zetaS A (6 * z) * plusL U w *
            H_u C U ξ w z (correction_multipliable_initial U ξ w z hξ hw hz) /
              minusL U ξ) ∧
    (
      ∀ (U : Frequency C) (D : ComparisonPoissonCoefficientData F A),
        WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction →
        ∃ (P : PrimitiveInducers U) (R : ∀ i : Row, RowContinuation U P i),
          GlobalQuotientCertificate (numerator U P R) (denominator U P R)
            (fun x => comparisonEulerPoissonSeries F A D U.u x.1 x.2.1 x.2.2) ∧
          ∀ N' D' : Coordinates → ℂ,
            GlobalQuotientCertificate N' D'
              (fun x => comparisonEulerPoissonSeries F A D U.u x.1 x.2.1 x.2.2) →
            CrossMultipliedOn (numerator U P R) (denominator U P R) N' D' Omega) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U
    exact ⟨fun K hK hKO => hasProdUniformlyOn_localFactor C U K hK hKO,
      hasProdLocallyUniformlyOn_localFactor C U,
      continuous_H_u C U,
      ⟨differentiableOn_H_u_xi C U, differentiableOn_H_u_w C U,
        differentiableOn_H_u_z C U⟩⟩
  · intro ε hε
    exact H_u_uniform_subpower_bound C ε hε
  · intro U D hD ξ w z hξ hw hz
    exact ⟨(initial_separated_euler U D hD ξ w z hξ hw hz).1,
      initial_separated_euler_quotient U D hD ξ w z hξ hw hz⟩
  · intro U D hD
    obtain ⟨P, R, hcert⟩ := meromorphic_separation_gluing U D hD
    exact ⟨P, R, hcert, fun N' D' h' => cross_multiplication_unique _ _ _ _ _ hcert h'⟩

end DedekindZetaZeroFree.ThreeVariableProduct

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.DyadicRowUnitClasses
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField ThetaExpansion.SignedExpansion
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

lemma allowed_unit_mem_gamma (e : R.A.U)
    (he : ThetaReflectionData.rationalClass R.A e.val ∈ R.probe.allowed.B) :
    e.val ∈ ThetaReflectionData.rationalGamma R.A := by
  have hE : ThetaReflectionData.rationalClass R.A e.val ∈ R.A.E :=
    ⟨R.A.diagonal e.val, ⟨e.val, e.property, rfl⟩, rfl⟩
  have hker : e.val ∈ (ThetaReflectionData.rationalClass R.A).ker := by
    apply MonoidHom.mem_ker.mpr
    apply Subgroup.mem_bot.mp
    rw [← R.probe.allowed.complement.disjoint.eq_bot]
    exact ⟨hE, he⟩
  rw [← R.probe.allowed.unit_kernel]
  exact ⟨e.property, hker⟩

theorem dyadicRow_companion (u : R.A.Rˣ) (h d : R.A.Exterior)
    (D : ThetaBranch.RowFactorization R.A R.probe.allowed
      (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d)) :
    QuotientGroup.mk D.epsilon = rowClass R u := by
  let e : R.A.U := D.epsilon / R.A.unitEquiv.symm u
  have heq : e.val = R.probe.allowed.generator h * R.probe.allowed.generator d /
      R.probe.allowed.generator D.rowIdeal := by
    apply Units.ext
    have hr := congrArg Units.val D.row_eq
    change (((u : R.A.R) * R.probe.coefficients.generator h *
      R.probe.coefficients.generator d : R.A.R) : F) =
      (D.epsilon.val : F) * (R.probe.allowed.generator D.rowIdeal : F) at hr
    have hrF := hr
    have hu : ((R.A.unitEquiv.symm u).val : F) = ((u : R.A.R) : F) := by
      simp [SArithmeticData.unitEquiv, Set.unitEquivUnitsInteger]
    change ((D.epsilon.val / (R.A.unitEquiv.symm u).val : Fˣ) : F) = _
    simp only [Units.val_div_eq_div_val, Units.val_mul]
    rw [hu, R.probe.sameGenerator h, R.probe.sameGenerator d,
      R.probe.sameGenerator D.rowIdeal]
    have hu0 : ((u : R.A.R) : F) ≠ 0 := by exact_mod_cast u.ne_zero
    have ha0 := (R.probe.allowed.generator D.rowIdeal).ne_zero
    push_cast at hrF
    rw [R.probe.sameGenerator D.rowIdeal] at hrF
    have hg0 : ((R.probe.coefficients.generator D.rowIdeal : R.A.R) : F) ≠ 0 := by
      rw [← R.probe.sameGenerator]; exact ha0
    field_simp
    linear_combination -hrF
  have heB : ThetaReflectionData.rationalClass R.A e.val ∈ R.probe.allowed.B := by
    rw [heq, map_div, map_mul]
    exact R.probe.allowed.B.div_mem
      (R.probe.allowed.B.mul_mem (R.probe.allowed.allowed h) (R.probe.allowed.allowed d))
      (R.probe.allowed.allowed D.rowIdeal)
  have heΓ := allowed_unit_mem_gamma R e heB
  obtain ⟨a, ha, hae⟩ := Subgroup.mem_map.mp heΓ
  have heU : e ∈ R.A.unitSixthPowers := by
    exact ⟨⟨a, ha⟩, Subtype.ext hae⟩
  have hclass : (QuotientGroup.mk e : R.A.UnitQuotient) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr heU
  change (QuotientGroup.mk D.epsilon : R.A.UnitQuotient) =
    QuotientGroup.mk (R.A.unitEquiv.symm u)
  change QuotientGroup.mk' _ (D.epsilon / R.A.unitEquiv.symm u) = 1 at hclass
  rw [map_div] at hclass
  exact div_eq_one.mp hclass

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.SexticRowReciprocity
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open ThetaExpansion.SignedExpansion
open scoped NumberField Classical
open _root_.DedekindZetaZeroFree.ThetaBranch renaming ord_mul → ThetaBranch.ord_mul
open _root_.DedekindZetaZeroFree.ThetaBranch renaming ord_zpow → ThetaBranch.ord_zpow
open _root_.DedekindZetaZeroFree.ThetaBranch renaming char_order → ThetaBranch.char_order
open _root_.DedekindZetaZeroFree.ThetaBranch renaming char_pow_six → ThetaBranch.char_pow_six
open _root_.DedekindZetaZeroFree.ThetaBranch.CanonicalCoordinateProof renaming ratio_mem_sunit → ThetaBranch.CanonicalCoordinateProof.ratio_mem_sunit
open _root_.DedekindZetaZeroFree.ThetaBranch.CanonicalCoordinateProof renaming idealEquiv → ThetaBranch.CanonicalCoordinateProof.idealEquiv
open _root_.DedekindZetaZeroFree.ThetaBranch.CanonicalCoordinateProof renaming squarefree_of_exponents_le_one → ThetaBranch.CanonicalCoordinateProof.squarefree_of_exponents_le_one
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def forwardIdeal (c : ExteriorSquarefreeIdeal R.A.cS) (n : R.A.Exterior) : R.A.Exterior :=
  ⟨c.val.val * n.val ^ 3, mul_ne_zero c.val.property.1 (pow_ne_zero 3 n.property.1), by
    rw [Ideal.mul_sup_eq_of_coprime_left c.val.property.2]
    exact Ideal.pow_sup_eq_top n.property.2⟩

def forwardGenerator (c : ExteriorSquarefreeIdeal R.A.cS) (n : R.A.Exterior) : Fˣ :=
  R.probe.allowed.generator c.val * R.probe.allowed.generator n ^ 3

lemma forwardGenerator_val (c : ExteriorSquarefreeIdeal R.A.cS) (n : R.A.Exterior) :
    (forwardGenerator R c n : F) =
      (ThetaReflectionData.forwardModulus R.A R.probe.coefficients c n : F) := by
  simp only [forwardGenerator, ThetaReflectionData.forwardModulus, Units.val_mul,
    Units.val_pow_eq_pow_val, R.probe.sameGenerator]
  rfl

lemma forwardGenerator_allowed (c : ExteriorSquarefreeIdeal R.A.cS) (n : R.A.Exterior) :
    ThetaReflectionData.rationalClass R.A (forwardGenerator R c n) ∈ R.probe.correction.B := by
  rw [forwardGenerator, map_mul, map_pow, ← R.probe.sameComplement]
  exact R.probe.allowed.B.mul_mem (R.probe.allowed.allowed c.val)
    (R.probe.allowed.B.pow_mem (R.probe.allowed.allowed n) 3)

lemma forwardGenerator_integral (c : ExteriorSquarefreeIdeal R.A.cS) (n : R.A.Exterior) :
    (forwardGenerator R c n : F) ∈ R.A.R := by
  rw [forwardGenerator_val]
  exact (ThetaReflectionData.forwardModulus R.A R.probe.coefficients c n).property

lemma allowed_frequency_eq (a b : Fˣ)
    (ha : ThetaReflectionData.rationalClass R.A a ∈ R.probe.allowed.B)
    (hb : ThetaReflectionData.rationalClass R.A b ∈ R.probe.allowed.B)
    (ho : ∀ p : ThetaBranch.ExteriorPrime R.A, ThetaBranch.order p.val a = ThetaBranch.order p.val b) :
    (QuotientGroup.mk a : ThetaReflectionData.Frequency R.A) = QuotientGroup.mk b := by
  let e : R.A.U := ⟨a / b, ThetaBranch.CanonicalCoordinateProof.ratio_mem_sunit R.A a b ho⟩
  have he : ThetaReflectionData.rationalClass R.A e.val ∈ R.probe.allowed.B := by
    change ThetaReflectionData.rationalClass R.A (a / b) ∈ _
    rw [map_div]
    exact R.probe.allowed.B.div_mem ha hb
  have hg := allowed_unit_mem_gamma R e he
  exact QuotientGroup.eq_iff_div_mem.mpr hg

lemma forwardGenerator_order (c : ExteriorSquarefreeIdeal R.A.cS) (n : R.A.Exterior)
    (p : ThetaBranch.ExteriorPrime R.A) :
    ThetaBranch.order p.val (forwardGenerator R c n) =
      (idealPrimeExponent p.val.asIdeal c.val.val : ℤ) +
        3 * (idealPrimeExponent p.val.asIdeal n.val : ℤ) := by
  rw [forwardGenerator, ThetaBranch.ord_mul, ← zpow_natCast, ThetaBranch.ord_zpow, ThetaBranch.generator_order,
    ThetaBranch.generator_order]
  norm_num

lemma row_primes_eq_support (m : ThetaReflectionData.Row R.A)
    (D : ThetaBranch.RowFactorization R.A R.probe.allowed m) :
    ThetaDigitAverage.rowPrimes R.A m.val m.property = ThetaBranch.support D.rowIdeal.val := by
  ext p
  have hs : p ∈ ThetaBranch.support D.rowIdeal.val ↔ idealPrimeExponent p.asIdeal D.rowIdeal.val ≠ 0 := by
    simp only [ThetaBranch.support, Finset.mem_preimage, idealPrimeSupport,
      idealPrimeExponent, Multiset.mem_toFinset, Multiset.count_ne_zero]
  rw [hs]
  by_cases hp : p ∈ R.A.Sf
  · have hz : idealPrimeExponent p.asIdeal D.rowIdeal.val = 0 := by
      by_contra hn
      exact ThetaBranch.support_outside R.A D.rowIdeal p (hs.mpr hn) hp
    simp [ThetaDigitAverage.rowPrimes, ThetaDigitAverage.RowPrimes, hp, hz]
  · have hv : p.valuation F (m.val : F) = WithZero.exp (-(idealPrimeExponent p.asIdeal D.rowIdeal.val : ℤ)) :=
      SIntegerLocalization.generator_valuation R.A.Sf D.rowIdeal.val D.rowIdeal.property.1
        m.val D.row_generates.1 D.row_generates.2 p hp
    simp only [ThetaDigitAverage.rowPrimes, Set.Finite.mem_toFinset,
      ThetaDigitAverage.RowPrimes, Set.mem_setOf_eq, hp, not_false_eq_true, true_and, hv]
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega

lemma forwardMask_eq_rowIdeal_character (m : ThetaReflectionData.Row R.A)
    (D : ThetaBranch.RowFactorization R.A R.probe.allowed m) (a : Fˣ) (r : R.A.R)
    (hr : (a : F) = (r : F))
    (ha : ∀ p ∈ ThetaDigitAverage.rowPrimes R.A m.val m.property, ThetaBranch.order p a = 0) :
    forwardMask R m a = NormalizedProbe.exteriorSexticRowCharacter R.A R.σ D.rowIdeal r := by
  have hr0 : r ≠ 0 := by
    intro h
    exact a.ne_zero (hr.trans (congrArg (fun t : R.A.R => (t : F)) h))
  have hs := row_primes_eq_support R m D
  unfold forwardMask NormalizedProbe.exteriorSexticRowCharacter
  rw [dif_neg hr0]
  apply Finset.prod_bij (fun p _ =>
    (⟨p.val, hs ▸ p.property⟩ : {p // p ∈ ThetaBranch.support D.rowIdeal.val}))
  · intro p hp
    exact Finset.mem_attach _ _
  · intro p hp q hq he
    exact Subtype.ext (congrArg (fun q : {p // p ∈ ThetaBranch.support D.rowIdeal.val} => q.val) he)
  · intro q hq
    exact ⟨⟨q.val, hs.symm ▸ q.property⟩, Finset.mem_univ _, rfl⟩
  intro p hp
  have hn := ThetaBranch.unitResidue_ne_zero p.val a (ha p.val p.property)
  rw [sexticUnitPower, if_pos (isUnit_iff_ne_zero.mpr hn)]
  have hv : p.val.valuation F (m.val : F) = WithZero.exp (-(idealPrimeExponent p.val.asIdeal D.rowIdeal.val : ℤ)) :=
    SIntegerLocalization.generator_valuation R.A.Sf _ D.rowIdeal.property.1 m.val
      D.row_generates.1 D.row_generates.2 p.val
      ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1
  have hj : (ThetaDigitAverage.rowExponent R.A m.val p.val).val =
      idealPrimeExponent p.val.asIdeal D.rowIdeal.val % 6 := by
    simp only [ThetaDigitAverage.rowExponent, hv, WithZero.log_exp, neg_neg,
      Int.toNat_natCast]
  rw [hj]
  have hp' : p.val ∉ R.A.Sf :=
    ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1
  have hpow := pow_eq_pow_mod (idealPrimeExponent p.val.asIdeal D.rowIdeal.val)
    (ThetaBranch.char_pow_six _ (ThetaBranch.char_order R.A R.σ ⟨p.val, hp'⟩) _ hn)
  refine hpow.symm.trans ?_
  have he : a = ThetaReflectionData.rowUnit R.A ⟨r, hr0⟩ := Units.ext hr
  rw [he]
  rfl

lemma exteriorCharacter_eq_sextic (I : R.A.Exterior) (r : R.A.R) :
    NormalizedProbe.exteriorSexticRowCharacter R.A R.σ I r = R.σ (R.A.sexticResidue I r) := by
  rw [NormalizedProbe.exteriorSexticRowCharacter_eq_sexticResiduePowerChar]
  simp only [SArithmeticData.sexticResiduePowerChar,
    show SArithmeticData.sexticExponent (1 : ℤ) = 1 from rfl, pow_one]
  let q := Ideal.Quotient.mk (R.A.extendIdeal I) r
  change MulChar.ofUnitHom _ q = R.σ (MulChar.ofUnitHom (R.A.sexticResidueFamily I) q)
  by_cases hq : IsUnit q
  · rw [← hq.unit_spec, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
    rfl
  · rw [MulChar.map_nonunit _ hq, MulChar.map_nonunit _ hq, map_zero]

lemma forwardMask_eq_sextic (m : ThetaReflectionData.Row R.A)
    (D : ThetaBranch.RowFactorization R.A R.probe.allowed m) (a : Fˣ) (r : R.A.R)
    (hr : (a : F) = (r : F)) :
    forwardMask R m a = R.σ (R.A.sexticResidue D.rowIdeal r) := by
  by_cases ha : ∀ p ∈ ThetaDigitAverage.rowPrimes R.A m.val m.property, ThetaBranch.order p a = 0
  · rw [forwardMask_eq_rowIdeal_character R m D a r hr ha, exteriorCharacter_eq_sextic]
  · push Not at ha
    obtain ⟨p, hp, ha⟩ := ha
    have hm : forwardMask R m a = 0 := by
      unfold forwardMask
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨p, hp⟩ : ThetaDigitAverage.rowPrimes R.A m.val m.property))
      simp only [ThetaBranch.unitResidue, dif_neg ha, sexticUnitPower,
        isUnit_iff_ne_zero, ne_eq, not_true_eq_false, ↓reduceIte]
    have hr0 : r ≠ 0 := by
      intro h
      exact a.ne_zero (hr.trans (congrArg (fun t : R.A.R => (t : F)) h))
    have hp' : p ∈ ThetaBranch.support D.rowIdeal.val := row_primes_eq_support R m D ▸ hp
    have he : 0 < idealPrimeExponent p.asIdeal D.rowIdeal.val := by
      apply Multiset.count_pos.mpr
      simpa only [ThetaBranch.support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset] using hp'
    have hc : NormalizedProbe.exteriorSexticRowCharacter R.A R.σ D.rowIdeal r = 0 := by
      unfold NormalizedProbe.exteriorSexticRowCharacter
      rw [dif_neg hr0]
      apply Finset.prod_eq_zero (Finset.mem_attach _ (⟨p, hp'⟩ : {p // p ∈ ThetaBranch.support D.rowIdeal.val}))
      have har : a = ThetaReflectionData.rowUnit R.A ⟨r, hr0⟩ := Units.ext hr
      change ThetaBranch.symbol R.A R.σ ⟨p, _⟩ (ThetaReflectionData.rowUnit R.A ⟨r, hr0⟩) ^ _ = 0
      rw [← har]
      simp only [ThetaBranch.symbol, ThetaBranch.unitResidue, dif_neg ha, MulChar.map_zero,
        zero_pow he.ne']
    rw [hm, ← exteriorCharacter_eq_sextic, hc]

lemma forwardMask_mul_L (m : ThetaReflectionData.Row R.A)
    (D : ThetaBranch.RowFactorization R.A R.probe.allowed m)
    (I : R.A.Exterior) (r : R.A.R) (a : Fˣ) (hr : R.A.Generates I r)
    (har : (a : F) = (r : F))
    (ha : ThetaReflectionData.rationalClass R.A a ∈ R.probe.correction.B) :
    forwardMask R m a * Characters.L R (QuotientGroup.mk D.epsilon) a =
      (R.A.correctionLS R.probe.correction.Λ R.probe.correction.G R.probe.correction.η_id
        (R.A.diagonal a) : ℂ) * R.σ (R.A.sexticResidue I m.val) := by
  have hrec := ArithmeticContext.actual_hilbert_sextic_reciprocity R.A
    R.probe.correction.H R.probe.correction.B R.probe.correction.H_actual
    R.probe.correction.B_complement
  let r₀ := R.probe.coefficients.generator D.rowIdeal
  let a₀ := R.probe.allowed.generator D.rowIdeal
  have hba₀ : R.A.IsAllowed R.probe.correction.B a₀ := by
    change ThetaReflectionData.rationalClass R.A a₀ ∈ _
    rw [← R.probe.sameComplement]
    exact R.probe.allowed.allowed D.rowIdeal
  have hm : m.val = (R.A.unitEquiv D.epsilon : R.A.R) * r₀ := by
    apply Subtype.ext
    have he := congrArg (fun u : Fˣ => (u : F)) D.row_eq
    change (m.val : F) = (D.epsilon.val : F) * (a₀ : F) at he
    change (m.val : F) = (D.epsilon.val : F) * (r₀ : F)
    rwa [R.probe.sameGenerator] at he
  have ht := hrec.2.2.1 I D.rowIdeal r r₀ a a₀ D.epsilon hr
    (R.probe.coefficients.generates D.rowIdeal) har (R.probe.sameGenerator D.rowIdeal) ha hba₀
  rw [← hm] at ht
  have hu := hrec.2.1 I r a D.epsilon hr har ha
  have hu' : R.A.sexticResidue I (R.A.unitEquiv D.epsilon : R.A.R) =
      ((R.A.H_S (R.A.diagonal D.epsilon.val) (R.A.diagonal a) : Fˣ) : F) := by
    rw [hu]
    exact congrArg (fun z : Fˣ => (z : F)) (R.probe.correction.H_actual _ _)
  rw [forwardMask_eq_sextic R m D a r har, Characters.compatible R |>.2 D.epsilon a,
    ht, map_mul, hu']
  ring

end DedekindZetaZeroFree.OrbitExpansion

end

end
