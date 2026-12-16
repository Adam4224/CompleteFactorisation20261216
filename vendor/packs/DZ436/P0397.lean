-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0409
public import DZ436.P0394
public import DZ436.P0383
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import DZ436.P0379
public import DZ436.P0302

@[expose] public section

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.LogarithmicContinuation
section







/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped Classical ContDiff
open MeasureTheory Filter Topology

namespace DedekindZetaZeroFree.LargeSieve.Vendor

def logMellinRemainder (f : ℝ → ℂ) (P : Polynomial ℂ) (x : ℝ) : ℂ :=
  f x - truncatedLogPolynomial P x

def logMellinHolomorphicPart (f : ℝ → ℂ) (P : Polynomial ℂ) (s : ℂ) : ℂ :=
  mellin (logMellinRemainder f P) s

def logMellinContinuation (f : ℝ → ℂ) (P : Polynomial ℂ) (s : ℂ) : ℂ :=
  logMellinHolomorphicPart f P s + logPrincipalPart P s

section Helpers

private lemma continuousOn_eval_log_polynomial (P : Polynomial ℂ) :
    ContinuousOn (fun x : ℝ => Polynomial.eval (Real.log x : ℂ) P) (Set.Ioi 0) := by
  have hlog : ContinuousOn (fun x : ℝ => (Real.log x : ℂ)) (Set.Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun x hx => ne_of_gt hx)
  exact (Polynomial.continuous P).comp_continuousOn hlog

private lemma locallyIntegrableOn_truncatedLogPolynomial (P : Polynomial ℂ) :
    LocallyIntegrableOn (truncatedLogPolynomial P) (Set.Ioi 0) := by
  have heq : truncatedLogPolynomial P = Set.indicator (Set.Ioo (0 : ℝ) 1)
      (fun x : ℝ => Polynomial.eval (Real.log x : ℂ) P) := by
    funext x
    simp only [truncatedLogPolynomial, Set.indicator, Set.mem_Ioo]
  rw [heq, locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro k hk hkcomp
  have hint : IntegrableOn (fun x : ℝ => Polynomial.eval (Real.log x : ℂ) P) k :=
    ((continuousOn_eval_log_polynomial P).mono hk).integrableOn_compact hkcomp
  exact hint.indicator measurableSet_Ioo

private lemma locallyIntegrableOn_logMellinRemainder {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ}
    (h : LogMellinPhysical f δ P) :
    LocallyIntegrableOn (logMellinRemainder f P) (Set.Ioi 0) := by
  have hf : LocallyIntegrableOn f (Set.Ioi 0) :=
    h.contDiffOn.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have ht := locallyIntegrableOn_truncatedLogPolynomial P
  change LocallyIntegrableOn (f - truncatedLogPolynomial P) (Set.Ioi 0)
  exact hf.sub ht

private lemma logMellinRemainder_isBigO_origin {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ}
    (h : LogMellinPhysical f δ P) :
    logMellinRemainder f P =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ δ) := by
  obtain ⟨C, hC0, hC⟩ := h.origin_remainder 0
  refine Asymptotics.IsBigO.of_bound C ?_
  have hlt : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [self_mem_nhdsWithin, hlt] with x hx0 hx1
  have hx : logMellinRemainder f P x = f x - Polynomial.eval (Real.log x : ℂ) P := by
    simp only [logMellinRemainder, truncatedLogPolynomial, Set.mem_Ioo]
    rw [if_pos ⟨hx0, hx1⟩]
  rw [hx, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le δ)]
  exact hC x hx0 hx1.le

private lemma logMellinRemainder_isBigO_top {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ}
    (h : LogMellinPhysical f δ P) (a : ℝ) :
    logMellinRemainder f P =O[atTop] (fun x : ℝ => x ^ (-a)) := by
  obtain ⟨C, hC0, hC⟩ := h.rapid_decay 0 (Nat.ceil a + 1)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hzero : truncatedLogPolynomial P x = 0 := by
    simp only [truncatedLogPolynomial, Set.mem_Ioo]
    rw [if_neg (by push Not; intro h1; linarith)]
  rw [logMellinRemainder, hzero, sub_zero,
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) _)]
  refine le_trans (hC x hx) (mul_le_mul_of_nonneg_left ?_ hC0)
  refine Real.rpow_le_rpow_of_exponent_le hx ?_
  push_cast
  have := Nat.le_ceil a
  linarith

private lemma punctured_halfPlane_preconnected {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected {s : ℂ | -δ < s.re ∧ s ≠ 0} := by
  let A : Set ℂ := {s | 0 < s.re}
  let B : Set ℂ := {s | -δ < s.re ∧ 0 < s.im}
  let C : Set ℂ := {s | -δ < s.re ∧ s.im < 0}
  let D : Set ℂ := {s | -δ < s.re ∧ s.re < 0}
  have hA : IsPreconnected A := (convex_halfSpace_re_gt 0).isPreconnected
  have hB : IsPreconnected B :=
    ((convex_halfSpace_re_gt (-δ)).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hC : IsPreconnected C :=
    ((convex_halfSpace_re_gt (-δ)).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hD : IsPreconnected D :=
    ((convex_halfSpace_re_gt (-δ)).inter (convex_halfSpace_re_lt 0)).isPreconnected
  have hAB := hA.union (1 + Complex.I) (by simp [A]) (by simp [B]; linarith) hB
  have hABC := hAB.union (1 - Complex.I) (by simp [A, B]) (by simp [C]; linarith) hC
  have hall := hABC.union ((-δ / 2 : ℝ) + Complex.I)
    (by simp [A, B, C]; left; right; linarith)
    (by simp [D]; constructor <;> linarith) hD
  convert hall using 1
  ext z
  simp only [A, B, C, D, Set.mem_setOf_eq, Set.mem_union]
  have hz : z ≠ 0 ↔ z.re ≠ 0 ∨ z.im ≠ 0 := by
    simp only [ne_eq, Complex.ext_iff, Complex.zero_re, Complex.zero_im, not_and_or]
  rw [hz]
  constructor
  · rintro ⟨hr, hne⟩
    rcases lt_trichotomy z.re 0 with hl | he | hg
    · exact Or.inr ⟨hr, hl⟩
    · rcases hne with hn | hn
      · exact (hn he).elim
      · rcases lt_or_gt_of_ne hn with hi | hi
        · exact Or.inl (Or.inr ⟨hr, hi⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hr, hi⟩))
    · exact Or.inl (Or.inl (Or.inl hg))
  · rintro (((hr | ⟨hr, hi⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩)
    · exact ⟨by linarith, Or.inl (ne_of_gt hr)⟩
    · exact ⟨hr, Or.inr (ne_of_gt hi)⟩
    · exact ⟨hr, Or.inr (ne_of_lt hi)⟩
    · exact ⟨hr, Or.inl (ne_of_lt hi)⟩

private lemma halfPlane_identity {δ : ℝ} (hδ : 0 < δ) {F G : ℂ → ℂ}
    (hF : ∀ z, -δ < z.re → z ≠ 0 → DifferentiableAt ℂ F z)
    (hG : ∀ z, -δ < z.re → z ≠ 0 → DifferentiableAt ℂ G z)
    (heq : ∀ z, 0 < z.re → F z = G z)
    (s : ℂ) (hs : -δ < s.re) (hs0 : s ≠ 0) : F s = G s := by
  let U : Set ℂ := {z | -δ < z.re ∧ z ≠ 0}
  have hU : IsOpen U := (Complex.isOpen_re_gt (-δ)).inter isOpen_compl_singleton
  have hFa : AnalyticOnNhd ℂ F U :=
    (show DifferentiableOn ℂ F U from fun z hz =>
      (hF z hz.1 hz.2).differentiableWithinAt).analyticOnNhd hU
  have hGa : AnalyticOnNhd ℂ G U :=
    (show DifferentiableOn ℂ G U from fun z hz =>
      (hG z hz.1 hz.2).differentiableWithinAt).analyticOnNhd hU
  have hevent : F =ᶠ[𝓝 (1 : ℂ)] G := by
    filter_upwards [(Complex.isOpen_re_gt 0).mem_nhds (show 0 < (1 : ℂ).re by norm_num)]
      with z hz
    exact heq z hz
  exact hFa.eqOn_of_preconnected_of_eventuallyEq hGa
    (punctured_halfPlane_preconnected hδ)
    (show (1 : ℂ) ∈ U by simp [U]; linarith) hevent ⟨hs, hs0⟩

private lemma contDiffOn_eulerIter {a : ℝ → ℂ} (ha : ContDiffOn ℝ ∞ a (Set.Ioi 0))
    (j : ℕ) : ContDiffOn ℝ ∞ (EulerIter j a) (Set.Ioi 0) := by
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    have hderiv : ContDiffOn ℝ ∞ (deriv (EulerIter j a)) (Set.Ioi 0) :=
      ih.deriv_of_isOpen isOpen_Ioi (by simp)
    have hmul : ContDiffOn ℝ ∞
        (fun x : ℝ => (x : ℂ) * deriv (EulerIter j a) x) (Set.Ioi 0) :=
      (Complex.ofRealCLM.contDiff.contDiffOn).mul hderiv
    refine hmul.congr ?_
    intro x hx
    exact EulerIter_succ_of_pos j a x hx

private lemma eulerIter_add_of_pos {a b : ℝ → ℂ}
    (ha : ContDiffOn ℝ ∞ a (Set.Ioi 0)) (hb : ContDiffOn ℝ ∞ b (Set.Ioi 0)) (j : ℕ) :
    ∀ x : ℝ, 0 < x →
      EulerIter j (fun y => a y + b y) x = EulerIter j a x + EulerIter j b x := by
  induction j with
  | zero => intro x hx; simp
  | succ j ih =>
    intro x hx
    have hda : DifferentiableAt ℝ (EulerIter j a) x :=
      ((contDiffOn_eulerIter ha j).differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds hx)
    have hdb : DifferentiableAt ℝ (EulerIter j b) x :=
      ((contDiffOn_eulerIter hb j).differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds hx)
    have hcongr : EulerIter j (fun y => a y + b y) =ᶠ[𝓝 x]
        (fun y => EulerIter j a y + EulerIter j b y) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact ih y hy
    rw [EulerIter_succ_of_pos _ _ _ hx, EulerIter_succ_of_pos _ _ _ hx,
      EulerIter_succ_of_pos _ _ _ hx, hcongr.deriv_eq,
      show deriv (fun y => EulerIter j a y + EulerIter j b y) x =
          deriv (EulerIter j a) x + deriv (EulerIter j b) x from deriv_add hda hdb]
    ring

private lemma contDiffOn_eval_log (P : Polynomial ℂ) :
    ContDiffOn ℝ ∞ (fun y : ℝ => P.eval (Real.log y : ℂ)) (Set.Ioi 0) := by
  have h1 : ContDiff ℝ ∞ (fun z : ℂ => P.eval z) := by
    have h : ContDiff ℂ ∞ (fun z : ℂ => P.aeval z) := Polynomial.contDiff_aeval P ∞
    have h' : ContDiff ℝ ∞ (fun z : ℂ => P.aeval z) := h.restrict_scalars ℝ
    simpa only [Polynomial.coe_aeval_eq_eval] using h'
  have h2 : ContDiffOn ℝ ∞ (fun y : ℝ => (Real.log y : ℂ)) (Set.Ioi 0) := by
    have hlog : ContDiffOn ℝ ∞ Real.log (Set.Ioi 0) :=
      Real.contDiffOn_log.mono (fun x hx => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact ne_of_gt hx)
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn hlog
  exact h1.comp_contDiffOn h2

private lemma eulerIter_sub_originPolynomial_eq {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} (h : LogMellinPhysical f δ P) (j : ℕ) :
    ∀ x : ℝ, 0 < x →
      EulerIter j f x =
        EulerIter j (fun y => f y - P.eval (Real.log y : ℂ)) x +
          Polynomial.eval (Real.log x : ℂ) ((Polynomial.derivative^[j]) P) := by
  intro x hx
  have hf' : ContDiffOn ℝ ∞ (fun y : ℝ => f y - P.eval (Real.log y : ℂ)) (Set.Ioi 0) :=
    h.contDiffOn.sub (contDiffOn_eval_log P)
  have hp' : ContDiffOn ℝ ∞ (fun y : ℝ => P.eval (Real.log y : ℂ)) (Set.Ioi 0) :=
    contDiffOn_eval_log P
  have hsplit := eulerIter_add_of_pos hf' hp' j x hx
  have hfun : (fun y : ℝ => (f y - P.eval (Real.log y : ℂ)) + P.eval (Real.log y : ℂ)) = f := by
    funext y; ring
  rw [hfun] at hsplit
  rw [hsplit, EulerIter_eval_log_polynomial P j x hx]

private lemma eulerIter_eq_remainder_of_degree_lt {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} (h : LogMellinPhysical f δ P) (j : ℕ)
    (hj : P.natDegree < j) :
    ∀ x : ℝ, 0 < x →
      EulerIter j f x = EulerIter j (fun y => f y - P.eval (Real.log y : ℂ)) x := by
  intro x hx
  rw [eulerIter_sub_originPolynomial_eq h j x hx, Polynomial.iterate_derivative_eq_zero hj]
  simp

private lemma high_euler_mellin_differentiableAt {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ}
    (h : LogMellinPhysical f δ P) (n : ℕ) (hn : P.natDegree < n)
    (s : ℂ) (hs : -δ < s.re) : DifferentiableAt ℂ (mellin (EulerIter n f)) s := by
  obtain ⟨N, hN⟩ := exists_nat_gt s.re
  obtain ⟨C₂, hC₂, hbound₂⟩ := h.rapid_decay n N
  obtain ⟨C₁, hC₁, hbound₁⟩ := h.origin_remainder n
  apply mellin_differentiableAt_of_isBigO_rpow (a := (N : ℝ)) (b := -δ)
    ((contDiffOn_eulerIter h.contDiffOn n).continuousOn.locallyIntegrableOn measurableSet_Ioi)
  · refine Asymptotics.IsBigO.of_bound C₂ ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) _)]
    exact hbound₂ x hx
  · exact hN
  · refine Asymptotics.IsBigO.of_bound C₁ ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with x hx
    rw [neg_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1.le _),
      eulerIter_eq_remainder_of_degree_lt h n hn x hx.1]
    exact hbound₁ x hx.1 hx.2
  · exact hs

end Helpers

theorem logMellinHolomorphicPart_differentiableAt {f : ℝ → ℂ} {δ : ℝ}
    {P : Polynomial ℂ} (h : LogMellinPhysical f δ P) (s : ℂ) (hs : -δ < s.re) :
    DifferentiableAt ℂ (logMellinHolomorphicPart f P) s :=
  mellin_differentiableAt_of_isBigO_rpow (locallyIntegrableOn_logMellinRemainder h)
    (logMellinRemainder_isBigO_top h (s.re + 1)) (by linarith)
    (by simpa using logMellinRemainder_isBigO_origin h) hs

theorem logMellinContinuation_eq_mellin {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ}
    (h : LogMellinPhysical f δ P) (s : ℂ) (hs : 0 < s.re) :
    logMellinContinuation f P s = mellin f s := by
  have hfconv : MellinConvergent f s := h.euler_mellinConvergent 0 s hs
  have htconv : MellinConvergent (truncatedLogPolynomial P) s :=
    truncatedLogPolynomial_mellinConvergent P s hs
  have hsub : mellin (logMellinRemainder f P) s =
      mellin f s - mellin (truncatedLogPolynomial P) s :=
    (hasMellin_sub hfconv htconv).2
  simp only [logMellinContinuation, logMellinHolomorphicPart, hsub,
    mellin_truncatedLogPolynomial P s hs]
  ring

theorem logMellinContinuation_eq_euler {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ}
    (h : LogMellinPhysical f δ P) (n : ℕ) (hn : P.natDegree < n)
    (s : ℂ) (hs : -δ < s.re) (hs0 : s ≠ 0) :
    logMellinContinuation f P s =
      (-s) ^ (-(n : ℤ)) * mellin (EulerIter n f) s := by
  refine halfPlane_identity h.delta_pos (F := logMellinContinuation f P)
    (G := fun z => (-z) ^ (-(n : ℤ)) * mellin (EulerIter n f) z) ?_ ?_ ?_ s hs hs0
  · intro z hz hz0
    exact (logMellinHolomorphicPart_differentiableAt h z hz).add
      (logPrincipalPart_differentiableAt P z hz0)
  · intro z hz hz0
    exact ((differentiableAt_id.neg).zpow (Or.inl (neg_ne_zero.mpr hz0))).mul
      (high_euler_mellin_differentiableAt h n hn z hz)
  · intro z hz
    have hz0 : z ≠ 0 := by intro he; simpa [he] using hz
    rw [logMellinContinuation_eq_mellin h z hz, h.euler_mellin_eq n z hz,
      zpow_neg, zpow_natCast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr hz0)),
      one_mul]

theorem logMellinContinuation_unique {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ}
    (h : LogMellinPhysical f δ P) (H₀ : ℂ → ℂ)
    (hM : ∀ s : ℂ, 0 < s.re → H₀ s = mellin f s)
    (hR : ∀ s : ℂ, -δ < s.re → s ≠ 0 → DifferentiableAt ℂ H₀ s)
    (s : ℂ) (hs : -δ < s.re) (hs0 : s ≠ 0) :
    H₀ s = logMellinContinuation f P s := by
  refine halfPlane_identity h.delta_pos hR ?_ ?_ s hs hs0
  · intro z hz hz0
    exact (logMellinHolomorphicPart_differentiableAt h z hz).add
      (logPrincipalPart_differentiableAt P z hz0)
  · intro z hz
    exact (hM z hz).trans (logMellinContinuation_eq_mellin h z hz).symm

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.LogarithmicStripDecayAndInversion
section






/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open MeasureTheory
open scoped Classical

namespace DedekindZetaZeroFree.LargeSieve.Vendor

theorem logMellinContinuation_rapid_vertical_decay {f : ℝ → ℂ} {δ : ℝ}
    {P : Polynomial ℂ} (h : LogMellinPhysical f δ P)
    (u v : ℝ) (hu : -δ < u) (huv : u ≤ v) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, u ≤ σ → σ ≤ v → 1 ≤ |t| →
      (1 + |t|) ^ N *
        ‖logMellinContinuation f P ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
  set n : ℕ := max (P.natDegree + 1) (N + 1) with hn
  have hnP : P.natDegree < n := by omega
  have hNn : N ≤ n := by omega
  obtain ⟨C0, hC0, hbound⟩ :=
    LogMellinPhysical.high_euler_uniform_mellin_norm h n hnP u v hu huv
  refine ⟨2 ^ N * C0, by positivity, ?_⟩
  intro σ t hσu hσv ht
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs
  have hsr : s.re = σ := by rw [hs]; simp
  have hsi : s.im = t := by rw [hs]; simp
  have hs0 : s ≠ 0 := by
    intro hz
    have h1 : s.im = 0 := by rw [hz]; simp
    rw [hsi] at h1
    rw [h1] at ht
    simp only [abs_zero] at ht
    linarith
  have heuler := logMellinContinuation_eq_euler h n hnP s (by rw [hsr]; linarith) hs0
  have hmellin : ‖mellin (EulerIter n f) s‖ ≤ C0 := by
    rw [mellin]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [smul_eq_mul] using (hbound s (by rw [hsr]; exact hσu) (by rw [hsr]; exact hσv)).2
  have hnormz : ‖(-s) ^ (-(n : ℤ))‖ = ‖s‖ ^ (-(n : ℤ)) := by
    rw [norm_zpow, norm_neg]
  have hprod : ‖(-s) ^ (-(n : ℤ)) * mellin (EulerIter n f) s‖ ≤
      ‖s‖ ^ (-(n : ℤ)) * C0 := by
    rw [norm_mul, hnormz]
    exact mul_le_mul_of_nonneg_left hmellin (by positivity)
  have hsnorm : 1 ≤ ‖s‖ := by
    have h := Complex.abs_im_le_norm s
    rw [hsi] at h
    linarith
  have hB : 0 < ‖s‖ ^ n := pow_pos (lt_of_lt_of_le one_pos hsnorm) n
  have hA : (1 + |t|) ^ N ≤ (2 : ℝ) ^ N * ‖s‖ ^ n := by
    have hle : 1 + |t| ≤ 2 * ‖s‖ := by
      have h := Complex.abs_im_le_norm s
      rw [hsi] at h
      linarith
    calc (1 + |t|) ^ N ≤ (2 * ‖s‖) ^ N := pow_le_pow_left₀ (by positivity) hle N
      _ = (2 : ℝ) ^ N * ‖s‖ ^ N := by rw [mul_pow]
      _ ≤ (2 : ℝ) ^ N * ‖s‖ ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hsnorm hNn) (by positivity)
  have hAB : (1 + |t|) ^ N * ‖s‖ ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ N := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ hB]
    exact hA
  calc (1 + |t|) ^ N * ‖logMellinContinuation f P ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      = (1 + |t|) ^ N * ‖logMellinContinuation f P s‖ := by rw [hs]
    _ = (1 + |t|) ^ N * ‖(-s) ^ (-(n : ℤ)) * mellin (EulerIter n f) s‖ := by rw [heuler]
    _ ≤ (1 + |t|) ^ N * (‖s‖ ^ (-(n : ℤ)) * C0) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = ((1 + |t|) ^ N * ‖s‖ ^ (-(n : ℤ))) * C0 := by rw [mul_assoc]
    _ ≤ (2 : ℝ) ^ N * C0 := mul_le_mul_of_nonneg_right hAB hC0

theorem logMellinContinuation_admissible {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ}
    (h : LogMellinPhysical f δ P) :
    LogMellinAdmissible f δ P (logMellinContinuation f P) := by
  refine ⟨h, ?_, ?_, ?_⟩
  · intro s hs
    exact logMellinContinuation_eq_mellin h s hs
  · refine ⟨logMellinHolomorphicPart f P, ?_, ?_⟩
    · intro s hs
      exact logMellinHolomorphicPart_differentiableAt h s hs
    · intro s _ _
      rfl
  · intro u v hu huv N
    exact logMellinContinuation_rapid_vertical_decay h u v hu huv N

namespace LogMellinAdmissible

variable {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} {H : ℂ → ℂ}

theorem verticalIntegrable (h : LogMellinAdmissible f δ P H) (c : ℝ) (hc : 0 < c) :
    Complex.VerticalIntegrable H c volume := by
  have hcd : -δ < c := by linarith [h.delta_pos]
  obtain ⟨C, hC0, hdec⟩ := h.rapid_vertical_decay c c hcd le_rfl 2
  have hcont : Continuous (fun t : ℝ => H ((c : ℂ) + (t : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hre : ((c : ℂ) + (t : ℂ) * Complex.I).re = c := by simp
    have hne : ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro hz
      have h1 : ((c : ℂ) + (t : ℂ) * Complex.I).re = 0 := by rw [hz]; simp
      have h2 : c = 0 := by simpa [hre] using h1
      linarith
    have hlin : ContinuousAt (fun t : ℝ => (c : ℂ) + (t : ℂ) * Complex.I) t :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    exact ContinuousAt.comp (g := H) (f := fun t : ℝ => (c : ℂ) + (t : ℂ) * Complex.I) (x := t)
      ((h.differentiableAt _ (by rw [hre]; exact hcd) hne).continuousAt) hlin
  obtain ⟨C1, hC1⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := Set.Icc (-1) 1))
  set K : ℝ := 4 * (C + max C1 0) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hstep : ∀ t : ℝ, ((1 + |t|) ^ 2)⁻¹ ≤ (1 + t ^ 2)⁻¹ := by
    intro t
    have hle : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
      nlinarith [abs_nonneg t, sq_abs t, sq_nonneg t]
    simpa only [one_div] using one_div_le_one_div_of_le (show (0 : ℝ) < 1 + t ^ 2 by positivity) hle
  have hcase : ∀ t : ℝ, ‖H ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K * ((1 + |t|) ^ 2)⁻¹ := by
    intro t
    by_cases ht : 1 ≤ |t|
    · have hb := hdec c t le_rfl le_rfl ht
      have hpos : (0 : ℝ) < (1 + |t|) ^ 2 := by positivity
      have h2 : ‖H ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * ((1 + |t|) ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpos]
        linarith [hb]
      refine h2.trans ?_
      have hCK : C ≤ K := by
        rw [hK]; nlinarith [hC0, le_max_right C1 0]
      exact mul_le_mul_of_nonneg_right hCK (by positivity)
    · have ht' : |t| < 1 := not_le.mp ht
      have hb := hC1 t (by
        rw [Set.mem_Icc]
        exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩)
      refine hb.trans ?_
      have h4 : (1 + |t|) ^ 2 ≤ 4 := by
        nlinarith [abs_nonneg t, sq_abs t, sq_nonneg t, le_of_lt ht']
      have hinv : (4 : ℝ)⁻¹ ≤ ((1 + |t|) ^ 2)⁻¹ := by
        simpa only [one_div] using
          one_div_le_one_div_of_le (show (0 : ℝ) < (1 + |t|) ^ 2 by positivity) h4
      have h1 : K * (4 : ℝ)⁻¹ ≤ K * ((1 + |t|) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv hK0
      have h2 : K * (4 : ℝ)⁻¹ = C + max C1 0 := by rw [hK]; ring
      calc C1 ≤ max C1 0 := le_max_left _ _
        _ ≤ C + max C1 0 := by linarith [hC0]
        _ = K * (4 : ℝ)⁻¹ := h2.symm
        _ ≤ K * ((1 + |t|) ^ 2)⁻¹ := h1
  have hbound_all : ∀ t : ℝ, ‖H ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K * (1 + t ^ 2)⁻¹ :=
    fun t => (hcase t).trans (mul_le_mul_of_nonneg_left (hstep t) hK0)
  show Integrable (fun y : ℝ => H ((c : ℂ) + (y : ℂ) * Complex.I)) volume
  exact Integrable.mono' (integrable_inv_one_add_sq.const_mul K) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound_all)

end LogMellinAdmissible
end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.LogarithmicMellinContourBounds
section










section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.WeightedSeries.PoissonLogHeckeStrip

theorem completedGrowth
    (D : ℝ) (hD : 0 < D) (r n : ℕ) (U L : ℂ → ℂ)
    (hformula : ∀ s : ℂ, s ≠ 0 → s ≠ 1 →
      L s = U s * (D : ℂ) ^ (-(s / 2)) *
        (Complex.Gammaℂ s)⁻¹ ^ r / (s * (s - 1)) ^ n)
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ,
      ‖U s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε)))
    {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} {H : ℂ → ℂ}
    (hf : Vendor.LogMellinAdmissible f δ P H)
    (X : ℝ) (hX : 0 < X) (a b : ℝ) (haδ : -δ < a) (hab : a ≤ b) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
      ∀ σ t : ℝ, σ ∈ Set.Icc a b → 1 ≤ |t| →
        ‖Vendor.logMellinProduct H L X ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * Real.exp (A * Real.rpow (1 + |t|) (3 / 2 : ℝ)) := by
  obtain ⟨CU, hU⟩ := hgrowth (1 / 2) (by norm_num)
  obtain ⟨CG, AG, hCG, hAG, hG⟩ := Vendor.inverse_Gammaℂ_strip_exp_bound a b r
  obtain ⟨CH, hCH, hH⟩ := hf.rapid_vertical_decay a b haδ hab 0
  let B : ℝ := 1 + |a| + |b|
  let E : ℝ := Real.exp ((|Real.log X| + |Real.log D|) * B)
  have hB : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg a, abs_nonneg b]
  have hB0 : 0 ≤ B := le_trans (by norm_num) hB
  have hE : 0 ≤ E := Real.exp_nonneg _
  refine ⟨CH * E * (max CU 0 * CG), B ^ (3 / 2 : ℝ) + AG,
    by positivity, by positivity, ?_⟩
  intro σ t hσ ht
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hre : s.re = σ := by simp [s]
  have him : s.im = t := by simp [s]
  have hs0 : s ≠ 0 := by
    intro h
    have : t = 0 := by simpa [him] using congrArg Complex.im h
    norm_num [this] at ht
  have hs1 : s ≠ 1 := by
    intro h
    have : t = 0 := by simpa [him] using congrArg Complex.im h
    norm_num [this] at ht
  have hσabs : |σ| ≤ B := by
    apply abs_le.mpr
    have ha := neg_abs_le a
    have hb := le_abs_self b
    dsimp [B]
    constructor <;> linarith [hσ.1, hσ.2, abs_nonneg a, abs_nonneg b]
  have hH' : ‖H s‖ ≤ CH := by
    simpa [s] using hH σ t hσ.1 hσ.2 ht
  have hG' : ‖(Complex.Gammaℂ s)⁻¹‖ ^ r ≤ CG * Real.exp (AG * |t|) := by
    simpa [him] using hG s (by simpa [hre] using hσ)
  have hden : 1 ≤ ‖(s * (s - 1)) ^ n‖ := by
    rw [norm_pow, norm_mul]
    apply one_le_pow₀
    apply one_le_mul_of_one_le_of_one_le
    · exact ht.trans (by simpa [him] using Complex.abs_im_le_norm s)
    · exact ht.trans (by simpa [him] using Complex.abs_im_le_norm (s - 1))
  have hpowX : ‖(X : ℂ) ^ s‖ ≤ Real.exp (|Real.log X| * B) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX, hre, Real.rpow_def_of_pos hX]
    apply Real.exp_le_exp.mpr
    calc Real.log X * σ ≤ |Real.log X * σ| := le_abs_self _
      _ = |Real.log X| * |σ| := abs_mul _ _
      _ ≤ |Real.log X| * B := mul_le_mul_of_nonneg_left hσabs (abs_nonneg _)
  have hpowD : ‖(D : ℂ) ^ (-(s / 2))‖ ≤ Real.exp (|Real.log D| * B) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hD, Real.rpow_def_of_pos hD]
    apply Real.exp_le_exp.mpr
    have he : (-(s / 2)).re = -(σ / 2) := by simp [div_eq_mul_inv, hre]
    have heabs : |(-(s / 2)).re| ≤ B := by
      rw [he, abs_neg, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      linarith [abs_nonneg σ]
    calc Real.log D * (-(s / 2)).re ≤ |Real.log D * (-(s / 2)).re| := le_abs_self _
      _ = |Real.log D| * |(-(s / 2)).re| := abs_mul _ _
      _ ≤ |Real.log D| * B := mul_le_mul_of_nonneg_left heabs (abs_nonneg _)
  have hpow : ‖(X : ℂ) ^ s‖ * ‖(D : ℂ) ^ (-(s / 2))‖ ≤ E := by
    calc _ ≤ Real.exp (|Real.log X| * B) * Real.exp (|Real.log D| * B) :=
          mul_le_mul hpowX hpowD (norm_nonneg _) (Real.exp_nonneg _)
      _ = E := by dsimp [E]; rw [← Real.exp_add]; congr 1; ring
  have hnorm : ‖s‖ ≤ B * (1 + |t|) := by
    have hn := Complex.norm_le_abs_re_add_abs_im s
    rw [hre, him] at hn
    nlinarith [abs_nonneg t]
  have hS : 0 ≤ (1 + |t|) ^ (3 / 2 : ℝ) := by positivity
  have htS : |t| ≤ (1 + |t|) ^ (3 / 2 : ℝ) := by
    calc |t| ≤ 1 + |t| := by linarith
      _ ≤ (1 + |t|) ^ (3 / 2 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + |t| by linarith [abs_nonneg t])
          (show (1 : ℝ) ≤ 3 / 2 by norm_num)
  have hnormpow : ‖s‖ ^ (1 + (1 / 2 : ℝ)) ≤
      B ^ (3 / 2 : ℝ) * (1 + |t|) ^ (3 / 2 : ℝ) := by
    rw [show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num]
    calc _ ≤ (B * (1 + |t|)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm (by norm_num)
      _ = _ := Real.mul_rpow hB0 (by positivity)
  have hU' : ‖U s‖ ≤ max CU 0 *
      Real.exp (B ^ (3 / 2 : ℝ) * (1 + |t|) ^ (3 / 2 : ℝ)) := by
    calc _ ≤ CU * Real.exp (‖s‖ ^ (1 + (1 / 2 : ℝ))) := hU s
      _ ≤ max CU 0 * Real.exp (‖s‖ ^ (1 + (1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hnormpow) (le_max_right _ _)
  have hUG : ‖U s‖ * ‖(Complex.Gammaℂ s)⁻¹‖ ^ r ≤
      (max CU 0 * CG) * Real.exp ((B ^ (3 / 2 : ℝ) + AG) *
        (1 + |t|) ^ (3 / 2 : ℝ)) := by
    calc _ ≤ (max CU 0 * Real.exp (B ^ (3 / 2 : ℝ) * (1 + |t|) ^ (3 / 2 : ℝ))) *
        (CG * Real.exp (AG * |t|)) :=
          mul_le_mul hU' hG' (by positivity) (by positivity)
      _ = (max CU 0 * CG) * Real.exp
          (B ^ (3 / 2 : ℝ) * (1 + |t|) ^ (3 / 2 : ℝ) + AG * |t|) := by
        rw [Real.exp_add]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left htS hAG]
  change ‖Vendor.logMellinProduct H L X s‖ ≤ _
  rw [Vendor.logMellinProduct, hformula s hs0 hs1, norm_mul, norm_mul,
    norm_div, norm_mul, norm_mul, norm_pow]
  calc _ ≤ ‖H s‖ * ‖(X : ℂ) ^ s‖ *
      (‖U s‖ * ‖(D : ℂ) ^ (-(s / 2))‖ * ‖(Complex.Gammaℂ s)⁻¹‖ ^ r) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_self (by positivity) hden
    _ = ‖H s‖ * (‖(X : ℂ) ^ s‖ * ‖(D : ℂ) ^ (-(s / 2))‖) *
        (‖U s‖ * ‖(Complex.Gammaℂ s)⁻¹‖ ^ r) := by ring
    _ ≤ CH * E * ((max CU 0 * CG) * Real.exp ((B ^ (3 / 2 : ℝ) + AG) *
        (1 + |t|) ^ (3 / 2 : ℝ))) := by
      apply mul_le_mul
      · exact mul_le_mul hH' hpow (by positivity) hCH
      · exact hUG
      · positivity
      · positivity
    _ = _ := by simp only [Real.rpow_eq_pow]; ring

end DedekindZetaZeroFree.LargeSieve.WeightedSeries.PoissonLogHeckeStrip

end

end

section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped NumberField Classical Topology

namespace DedekindZetaZeroFree.LargeSieve.WeightedSeries.PoissonLogHeckeStrip

open Filter

private lemma patchPoint (R B : ℂ → ℂ) (p : ℂ) (S : Set ℂ)
    (hB : Vendor.HolomorphicNear B p) (heq : R =ᶠ[𝓝[≠] p] B)
    (hR : ∀ s ∈ S, s ≠ p → DifferentiableAt ℂ R s) :
    ∃ G : ℂ → ℂ, (∀ s ∈ S, DifferentiableAt ℂ G s) ∧ ∀ s, s ≠ p → G s = R s := by
  let G := Function.update R p (B p)
  have hGp : G =ᶠ[𝓝 p] B := by
    filter_upwards [eventually_nhdsWithin_iff.mp heq] with s hs
    by_cases hsp : s = p
    · subst s
      simp [G]
    · simpa [G, Function.update_of_ne hsp] using hs hsp
  have hGs : ∀ s, s ≠ p → G =ᶠ[𝓝 s] R := by
    intro s hs
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    exact Function.update_of_ne hz _ _
  refine ⟨G, ?_, fun s hs => Function.update_of_ne hs _ _⟩
  intro s hs
  by_cases hsp : s = p
  · subst s
    exact ((hB.self_of_nhds).congr_of_eventuallyEq hGp)
  · exact ((hR s hs hsp).congr_of_eventuallyEq (hGs s hsp))

private lemma powerDiff (X : ℝ) (hX : 0 < X) (s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ z) s :=
  (AnalyticAt.cpow analyticAt_const analyticAt_id
    (Complex.ofReal_mem_slitPlane.mpr hX)).differentiableAt

private lemma productDiff {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} {H : ℂ → ℂ}
    (hf : Vendor.LogMellinAdmissible f δ P H) (L : ℂ → ℂ) (X : ℝ) (hX : 0 < X)
    (s : ℂ) (hs : -δ < s.re) (hs0 : s ≠ 0) (hL : DifferentiableAt ℂ L s) :
    DifferentiableAt ℂ (Vendor.logMellinProduct H L X) s := by
  exact ((hf.differentiableAt s hs hs0).mul (powerDiff X hX s)).mul hL

private lemma partDiff (c : ℕ → ℂ) (N : ℕ) (p s : ℂ) (hs : s ≠ p) :
    DifferentiableAt ℂ (fun z : ℂ => ∑ j ∈ Finset.Icc 1 N, c j / (z - p) ^ j) s := by
  refine DifferentiableAt.fun_sum fun j _ => ?_
  exact (differentiableAt_const _).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.mpr hs))

theorem principalContour
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L ({1}ᶜ : Set ℂ)) (κ : ℂ)
    (hLp : Vendor.HasFinitePrincipalPart L 1 (fun _ => κ) 1)
    {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} {H : ℂ → ℂ}
    (hf : Vendor.LogMellinAdmissible f δ P H) (X : ℝ) (hX : 0 < X) :
    DifferentiableOn ℂ (Vendor.logMellinProduct H L X)
        {s : ℂ | -δ < s.re ∧ s ≠ 0 ∧ s ≠ 1} ∧
      Vendor.HasFinitePrincipalPart (Vendor.logMellinProduct H L X) 0
        (Vendor.logProductPrincipalCoeff P X L) (P.natDegree + 1) ∧
      Vendor.HasFinitePrincipalPart (Vendor.logMellinProduct H L X) 1
        (fun _ => κ * (X : ℂ) * H 1) 1 ∧
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | -δ < s.re} ∧
        ∀ s : ℂ, -δ < s.re → s ≠ 0 → s ≠ 1 →
          G s = Vendor.logMellinProduct H L X s -
            (∑ j ∈ Finset.Icc 1 (P.natDegree + 1),
              Vendor.logProductPrincipalCoeff P X L j / s ^ j) -
            κ * (X : ℂ) * H 1 / (s - 1) := by
  have hL0 : Vendor.HolomorphicNear L 0 := by
    filter_upwards [isOpen_ne.mem_nhds (show (0 : ℂ) ≠ 1 by norm_num)] with s hs
    exact (hL s hs).differentiableAt
  have hp0 := Vendor.logMellinProduct_principalPart_zero hf X hX L hL0
  have hp1 := Vendor.logMellinProduct_principalPart_one hf X hX L κ hLp
  have hdiff : ∀ s : ℂ, -δ < s.re → s ≠ 0 → s ≠ 1 →
      DifferentiableAt ℂ (Vendor.logMellinProduct H L X) s := by
    intro s hs hs0 hs1
    exact productDiff hf L X hX s hs hs0 (hL s hs1).differentiableAt
  refine ⟨fun s hs => (hdiff s hs.1 hs.2.1 hs.2.2).differentiableWithinAt, hp0, hp1, ?_⟩
  let C := κ * (X : ℂ) * H 1
  let Q0 := fun s : ℂ => ∑ j ∈ Finset.Icc 1 (P.natDegree + 1),
    Vendor.logProductPrincipalCoeff P X L j / s ^ j
  let Q1 := fun s : ℂ => C / (s - 1)
  let R := fun s : ℂ => Vendor.logMellinProduct H L X s - Q0 s - Q1 s
  have hQ0 : ∀ s : ℂ, s ≠ 0 → DifferentiableAt ℂ Q0 s := by
    intro s hs
    simpa [Q0] using partDiff (Vendor.logProductPrincipalCoeff P X L) (P.natDegree + 1) 0 s hs
  have hQ1 : ∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ Q1 s := by
    intro s hs
    exact (differentiableAt_const C).div (by fun_prop) (sub_ne_zero.mpr hs)
  obtain ⟨B0, hB0, heq0⟩ := hp0
  obtain ⟨B1, hB1, heq1⟩ := hp1
  have hnear0 : Vendor.HolomorphicNear (fun s => B0 s - Q1 s) 0 := by
    filter_upwards [hB0, isOpen_ne.mem_nhds (show (0 : ℂ) ≠ 1 by norm_num)] with s hb hs
    exact hb.sub (hQ1 s hs)
  have heqR0 : R =ᶠ[𝓝[≠] 0] (fun s => B0 s - Q1 s) := by
    filter_upwards [heq0] with s hs
    simp only [sub_zero] at hs
    dsimp [R, Q0]
    rw [hs]
    ring
  obtain ⟨G0, hG0, heqG0⟩ := patchPoint R (fun s => B0 s - Q1 s) 0
    {s : ℂ | -δ < s.re ∧ s ≠ 1} hnear0 heqR0 (by
      intro s hs hs0
      exact ((hdiff s hs.1 hs0 hs.2).sub (hQ0 s hs0)).sub (hQ1 s hs.2))
  have hnear1 : Vendor.HolomorphicNear (fun s => B1 s - Q0 s) 1 := by
    filter_upwards [hB1, isOpen_ne.mem_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with s hb hs
    exact hb.sub (hQ0 s hs)
  have havoid0 : ∀ᶠ s : ℂ in 𝓝 (1 : ℂ), s ≠ 0 :=
    isOpen_ne.mem_nhds (show (1 : ℂ) ≠ 0 by norm_num)
  have heqR1 : G0 =ᶠ[𝓝[≠] 1] (fun s => B1 s - Q0 s) := by
    filter_upwards [heq1, havoid0.filter_mono nhdsWithin_le_nhds]
      with s hs hs0
    rw [heqG0 s hs0]
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_one] at hs
    dsimp [R, Q1, C]
    rw [hs]
    ring
  obtain ⟨G, hG, heqG⟩ := patchPoint G0 (fun s => B1 s - Q0 s) 1
    {s : ℂ | -δ < s.re} hnear1 heqR1 (by
      intro s hs hs1
      exact hG0 s ⟨hs, hs1⟩)
  refine ⟨G, fun s hs => (hG s hs).differentiableWithinAt, ?_⟩
  intro s hs hs0 hs1
  rw [heqG s hs1, heqG0 s hs0]

end DedekindZetaZeroFree.LargeSieve.WeightedSeries.PoissonLogHeckeStrip

end

end

section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.WeightedSeries.PoissonLogHeckeStrip

theorem positiveLine
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F) → ℂ) (hc : ∀ I, ‖c I‖ ≤ 1) (L : ℂ → ℂ)
    (hseries : ∀ s : ℂ, 1 < s.re →
      L s = ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
        c I * (Ideal.absNorm I : ℂ) ^ (-s))
    (hhol : ∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s)
    {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} {H : ℂ → ℂ}
    (hf : Vendor.LogMellinAdmissible f δ P H)
    (X : ℝ) (hX : 0 < X) (b : ℝ) (hb : 1 < b) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ t : ℝ, ‖L ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B) ∧
      Complex.VerticalIntegrable (Vendor.logMellinProduct H L X) b MeasureTheory.volume := by
  let a : Ideal (𝓞 F) → ℝ := fun I =>
    if I = ⊥ then 0 else (Ideal.absNorm I : ℝ) ^ (-b)
  have ha : Summable a := DedekindZetaZeroFree.LargeSieve.summable_ideal_inverse_power F b hb
  have ha0 : ∀ I, 0 ≤ a I := by
    intro I
    dsimp [a]
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hterm : ∀ (t : ℝ) (I : Ideal (𝓞 F)),
      ‖(if I = ⊥ then 0 else
        c I * (Ideal.absNorm I : ℂ) ^ (-((b : ℂ) + (t : ℂ) * Complex.I)))‖ ≤ a I := by
    intro t I
    by_cases hI : I = ⊥
    · simp [hI, a]
    · have hn : 0 < (Ideal.absNorm I : ℝ) := by
        have hn0 : Ideal.absNorm I ≠ 0 := fun hz => hI (Ideal.absNorm_eq_zero_iff.mp hz)
        exact_mod_cast Nat.pos_of_ne_zero hn0
      simp only [if_neg hI, a, norm_mul]
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn]
      simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hc I) (Real.rpow_nonneg hn.le (-b))
  let B : ℝ := ∑' I, a I
  have hB : 0 ≤ B := tsum_nonneg ha0
  have hbound : ∀ t : ℝ, ‖L ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B := by
    intro t
    have hs : 1 < ((b : ℂ) + (t : ℂ) * Complex.I).re := by simpa using hb
    rw [hseries _ hs]
    have hnorm : Summable (fun I : Ideal (𝓞 F) =>
        ‖(if I = ⊥ then 0 else
          c I * (Ideal.absNorm I : ℂ) ^ (-((b : ℂ) + (t : ℂ) * Complex.I)))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hterm t) ha
    exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (hterm t) ha)
  refine ⟨B, hB, hbound, ?_⟩
  have hLc : Continuous (fun t : ℝ => L ((b : ℂ) + (t : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (hhol _ (by simpa using hb)).continuousAt.comp
      (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))
  haveI : NeZero (X : ℂ) := ⟨Complex.ofReal_ne_zero.mpr hX.ne'⟩
  have hXc : Continuous (fun t : ℝ => (X : ℂ) ^ ((b : ℂ) + (t : ℂ) * Complex.I)) :=
    (continuous_const_cpow (X : ℂ)).comp (by fun_prop)
  have hXbound : ∀ t : ℝ,
      ‖(X : ℂ) ^ ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ X ^ b := by
    intro t
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX]
    simp
  have hH : MeasureTheory.Integrable
      (fun t : ℝ => H ((b : ℂ) + (t : ℂ) * Complex.I)) MeasureTheory.volume :=
    hf.verticalIntegrable b (by linarith)
  have hHX := hH.mul_bdd hXc.aestronglyMeasurable (Filter.Eventually.of_forall hXbound)
  exact hHX.mul_bdd hLc.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

end DedekindZetaZeroFree.LargeSieve.WeightedSeries.PoissonLogHeckeStrip

end

end

section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.WeightedSeries.PoissonLogHeckeStrip

theorem negativeLine
    (D : ℝ) (hD : 0 < D) (r : ℕ) (W : ℂ) (hW : ‖W‖ ≤ 1)
    (L Lbar : ℂ → ℂ)
    (hFE : ∀ s : ℂ, s.re < 0 →
      L s = W * (D : ℂ) ^ ((1 / 2 : ℂ) - s) *
        Complex.Gammaℂ (1 - s) ^ r * (Complex.Gammaℂ s)⁻¹ ^ r * Lbar (1 - s))
    (hhol : ∀ s : ℂ, s.re < 0 → DifferentiableAt ℂ L s)
    {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} {H : ℂ → ℂ}
    (hf : Vendor.LogMellinAdmissible f δ P H)
    (X : ℝ) (hX : 0 < X) (a : ℝ) (haδ : -δ < a) (ha : a < 0)
    (B : ℝ) (hB : 0 ≤ B)
    (hbar : ∀ t : ℝ,
      ‖Lbar (1 - ((a : ℂ) + (t : ℂ) * Complex.I))‖ ≤ B) :
    Complex.VerticalIntegrable (Vendor.logMellinProduct H L X) a MeasureTheory.volume := by
  let z : ℝ → ℂ := fun t => (a : ℂ) + (t : ℂ) * Complex.I
  have hzre (t : ℝ) : (z t).re = a := by simp [z]
  have hz0 (t : ℝ) : z t ≠ 0 := by
    intro h
    have : a = 0 := by simpa [hzre] using congrArg Complex.re h
    linarith
  have hzcont : Continuous z := by unfold z; fun_prop
  have hcont : Continuous (fun t : ℝ => Vendor.logMellinProduct H L X (z t)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hH := hf.differentiableAt (z t) (by rw [hzre]; exact haδ) (hz0 t)
    have hL := hhol (z t) (by rw [hzre]; exact ha)
    have hpow : DifferentiableAt ℂ (fun s : ℂ => (X : ℂ) ^ s) (z t) :=
      differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne'))
    exact ((hH.mul hpow).mul hL).continuousAt.comp hzcont.continuousAt
  obtain ⟨C, k, hC, hgamma⟩ :=
    Vendor.gammaQuotient_polynomial_bound (by linarith : 0 < 1 - a) le_rfl r
  have hgamma' (t : ℝ) :
      ‖Complex.Gammaℂ (1 - z t) ^ r * (Complex.Gammaℂ (z t))⁻¹ ^ r‖ ≤
        C * (1 + |t|) ^ k := by
    have hg := hgamma (1 - z t) (by simp [hzre]) (by simp [hzre])
    simpa [div_eq_mul_inv, mul_pow, z] using hg
  have hDpow (t : ℝ) : ‖(D : ℂ) ^ ((1 / 2 : ℂ) - z t)‖ = D ^ (1 / 2 - a) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hD]
    congr 1
    simp [hzre]
  have hXpow (t : ℝ) : ‖(X : ℂ) ^ z t‖ = X ^ a := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX, hzre]
  have hLbound (t : ℝ) : ‖L (z t)‖ ≤
      (D ^ (1 / 2 - a) * C * B) * (1 + |t|) ^ k := by
    rw [hFE (z t) (by rw [hzre]; exact ha)]
    rw [show W * (D : ℂ) ^ ((1 / 2 : ℂ) - z t) *
        Complex.Gammaℂ (1 - z t) ^ r * (Complex.Gammaℂ (z t))⁻¹ ^ r * Lbar (1 - z t) =
        (W * (D : ℂ) ^ ((1 / 2 : ℂ) - z t)) *
          (Complex.Gammaℂ (1 - z t) ^ r * (Complex.Gammaℂ (z t))⁻¹ ^ r) * Lbar (1 - z t) by ring]
    simp only [norm_mul, hDpow]
    rw [← norm_mul (Complex.Gammaℂ (1 - z t) ^ r) ((Complex.Gammaℂ (z t))⁻¹ ^ r)]
    calc ‖W‖ * D ^ (1 / 2 - a) *
          ‖Complex.Gammaℂ (1 - z t) ^ r * (Complex.Gammaℂ (z t))⁻¹ ^ r‖ * ‖Lbar (1 - z t)‖
        ≤ (1 * D ^ (1 / 2 - a)) * (C * (1 + |t|) ^ k) * B :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hW (by positivity))
            (hgamma' t) (norm_nonneg _) (by positivity))
            (hbar t) (norm_nonneg _) (by positivity)
      _ = (D ^ (1 / 2 - a) * C * B) * (1 + |t|) ^ k := by ring
  let A : ℝ := X ^ a * (D ^ (1 / 2 - a) * C * B)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hprod (t : ℝ) : ‖Vendor.logMellinProduct H L X (z t)‖ ≤
      A * ((1 + |t|) ^ k * ‖H (z t)‖) := by
    simp only [Vendor.logMellinProduct, norm_mul, hXpow]
    calc ‖H (z t)‖ * X ^ a * ‖L (z t)‖
        ≤ (‖H (z t)‖ * X ^ a) * ((D ^ (1 / 2 - a) * C * B) * (1 + |t|) ^ k) :=
          mul_le_mul_of_nonneg_left (hLbound t) (by positivity)
      _ = A * ((1 + |t|) ^ k * ‖H (z t)‖) := by dsimp [A]; ring
  obtain ⟨CH, hCH, hdec⟩ := hf.rapid_vertical_decay a a haδ le_rfl (k + 2)
  have htail (t : ℝ) (ht : 1 ≤ |t|) :
      ‖Vendor.logMellinProduct H L X (z t)‖ ≤ (A * CH) * ((1 + |t|) ^ 2)⁻¹ := by
    have hb := hdec a t le_rfl le_rfl ht
    change (1 + |t|) ^ (k + 2) * ‖H (z t)‖ ≤ CH at hb
    have hm := mul_le_mul_of_nonneg_left (hprod t) (show 0 ≤ (1 + |t|) ^ 2 by positivity)
    have hb' : (1 + |t|) ^ 2 * ‖Vendor.logMellinProduct H L X (z t)‖ ≤ A * CH := by
      calc (1 + |t|) ^ 2 * ‖Vendor.logMellinProduct H L X (z t)‖
          ≤ (1 + |t|) ^ 2 * (A * ((1 + |t|) ^ k * ‖H (z t)‖)) := hm
        _ = A * ((1 + |t|) ^ (k + 2) * ‖H (z t)‖) := by rw [pow_add]; ring
        _ ≤ A * CH := mul_le_mul_of_nonneg_left hb hA
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (1 + |t|) ^ 2)]
    nlinarith [hb']
  obtain ⟨C1, hC1⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := Set.Icc (-1) 1))
  let K : ℝ := 4 * (A * CH + max C1 0)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hbound (t : ℝ) : ‖Vendor.logMellinProduct H L X (z t)‖ ≤ K * (1 + t ^ 2)⁻¹ := by
    have hstep : ((1 + |t|) ^ 2)⁻¹ ≤ (1 + t ^ 2)⁻¹ := by
      have hle : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
      simpa only [one_div] using one_div_le_one_div_of_le (show 0 < 1 + t ^ 2 by positivity) hle
    by_cases ht : 1 ≤ |t|
    · have hCK : A * CH ≤ K := by dsimp [K]; nlinarith [mul_nonneg hA hCH, le_max_right C1 0]
      exact (htail t ht).trans ((mul_le_mul_of_nonneg_right hCK (by positivity)).trans
        (mul_le_mul_of_nonneg_left hstep hK))
    · have ht' : |t| < 1 := not_le.mp ht
      have hb := hC1 t (show t ∈ Set.Icc (-1) 1 from
        ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩)
      have h4 : (1 + |t|) ^ 2 ≤ 4 := by nlinarith [abs_nonneg t, sq_abs t, sq_nonneg t]
      have hinv : (4 : ℝ)⁻¹ ≤ ((1 + |t|) ^ 2)⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le
          (show 0 < (1 + |t|) ^ 2 by positivity) h4
      have hCK : C1 ≤ K * (4 : ℝ)⁻¹ := by
        dsimp [K]
        have := le_max_left C1 0
        nlinarith [mul_nonneg hA hCH]
      exact hb.trans (hCK.trans ((mul_le_mul_of_nonneg_left hinv hK).trans
        (mul_le_mul_of_nonneg_left hstep hK)))
  show MeasureTheory.Integrable (fun t : ℝ => Vendor.logMellinProduct H L X (z t)) MeasureTheory.volume
  exact MeasureTheory.Integrable.mono' (integrable_inv_one_add_sq.const_mul K)
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

end DedekindZetaZeroFree.LargeSieve.WeightedSeries.PoissonLogHeckeStrip

end

end

section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped NumberField Classical Topology

namespace DedekindZetaZeroFree.LargeSieve

theorem principalLogMellinProduct_boundary_integrable
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} {H : ℂ → ℂ}
    (hf : Vendor.LogMellinAdmissible f δ P H)
    (X : ℝ) (hX : 0 < X) (a b : ℝ)
    (haδ : -δ < a) (ha : a < 0) (hb : 1 < b) :
    Complex.VerticalIntegrable
        (Vendor.logMellinProduct H (principalZetaContinuation F hF) X)
        a MeasureTheory.volume ∧
      Complex.VerticalIntegrable
        (Vendor.logMellinProduct H (principalZetaContinuation F hF) X)
        b MeasureTheory.volume := by
  have hhol : ∀ s : ℂ, s ≠ 1 →
      DifferentiableAt ℂ (principalZetaContinuation F hF) s := by
    intro s hs
    exact (principalZetaContinuation_analyticOnNhd F hF s (by simpa using hs)).differentiableAt
  have hseries : ∀ s : ℂ, 1 < s.re →
      principalZetaContinuation F hF s =
        ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
          (1 : ℂ) * (Ideal.absNorm I : ℂ) ^ (-s) := by
    intro s hs
    simpa using principalZetaContinuation_eq_dirichlet F hF s hs
  have hright : ∀ s : ℂ, 1 < s.re →
      DifferentiableAt ℂ (principalZetaContinuation F hF) s := by
    intro s hs
    apply hhol s
    intro h
    simpa [h] using hs
  obtain ⟨_, _, _, hbint⟩ := WeightedSeries.PoissonLogHeckeStrip.positiveLine F
    (fun _ => 1) (by intro I; simp) _ hseries hright hf X hX b hb
  obtain ⟨B, hB, hbound, _⟩ := WeightedSeries.PoissonLogHeckeStrip.positiveLine F
    (fun _ => 1) (by intro I; simp) _ hseries hright hf X hX (1 - a) (by linarith)
  refine ⟨?_, hbint⟩
  apply WeightedSeries.PoissonLogHeckeStrip.negativeLine
    (principalDiscriminant F) (principalDiscriminant_pos F)
    (principalComplexPlaces F) 1 (by simp)
    (principalZetaContinuation F hF) (principalZetaContinuation F hF)
    (by intro s hs; simpa using principalZetaContinuation_functional_equation F hF s hs)
    (by
      intro s hs
      apply hhol s
      intro h
      have hs' : (1 : ℝ) < 0 := by simpa [h] using hs
      linarith)
    hf X hX a haδ ha B hB
  intro t
  convert hbound (-t) using 1 <;> congr 1 <;> push_cast <;> ring

theorem principalLogMellinProduct_subquadratic_growth
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} {H : ℂ → ℂ}
    (hf : Vendor.LogMellinAdmissible f δ P H)
    (X : ℝ) (hX : 0 < X) (a b : ℝ)
    (haδ : -δ < a) (ha : a < 0) (hb : 1 < b) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
      ∀ σ t : ℝ, σ ∈ Set.Icc a b → 1 ≤ |t| →
        ‖Vendor.logMellinProduct H (principalZetaContinuation F hF) X
            ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * Real.exp (A * Real.rpow (1 + |t|) (3 / 2 : ℝ)) := by
  apply WeightedSeries.PoissonLogHeckeStrip.completedGrowth
    (principalDiscriminant F) (principalDiscriminant_pos F) (principalComplexPlaces F) 1
    (principalHeckeData F hF).E (principalZetaContinuation F hF)
    (by
      intro s hs0 hs1
      simpa using principalZetaContinuation_eq F hF s hs0 hs1)
    (principalHeckeData F hF).E_growth hf X hX a b haδ
  linarith

theorem principalLogMellinProduct_contour_data
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} {H : ℂ → ℂ}
    (hf : Vendor.LogMellinAdmissible f δ P H) (X : ℝ) (hX : 0 < X) :
    DifferentiableOn ℂ
        (Vendor.logMellinProduct H (principalZetaContinuation F hF) X)
        {s : ℂ | -δ < s.re ∧ s ≠ 0 ∧ s ≠ 1} ∧
      Vendor.HasFinitePrincipalPart
        (Vendor.logMellinProduct H (principalZetaContinuation F hF) X) 0
        (Vendor.logProductPrincipalCoeff P X (principalZetaContinuation F hF))
        (P.natDegree + 1) ∧
      Vendor.HasFinitePrincipalPart
        (Vendor.logMellinProduct H (principalZetaContinuation F hF) X) 1
        (fun _ => principalZetaResidueCoefficient F hF * (X : ℂ) * H 1) 1 ∧
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | -δ < s.re} ∧
        ∀ s : ℂ, -δ < s.re → s ≠ 0 → s ≠ 1 →
          G s = Vendor.logMellinProduct H (principalZetaContinuation F hF) X s -
            (∑ j ∈ Finset.Icc 1 (P.natDegree + 1),
              Vendor.logProductPrincipalCoeff P X
                (principalZetaContinuation F hF) j / s ^ j) -
            principalZetaResidueCoefficient F hF * (X : ℂ) * H 1 / (s - 1) := by
  have hp : Vendor.HasFinitePrincipalPart (principalZetaContinuation F hF) 1
      (fun _ => principalZetaResidueCoefficient F hF) 1 := by
    obtain ⟨R, hR, hEq⟩ := principalZetaContinuation_local_pole F hF
    refine ⟨R, Complex.analyticAt_iff_eventually_differentiableAt.mp hR, ?_⟩
    filter_upwards [hEq] with s hs
    simpa using (sub_eq_iff_eq_add.mp hs)
  exact WeightedSeries.PoissonLogHeckeStrip.principalContour
    (principalZetaContinuation F hF)
    (principalZetaContinuation_analyticOnNhd F hF)
    (principalZetaResidueCoefficient F hF) hp hf X hX

end DedekindZetaZeroFree.LargeSieve

end

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.LogarithmicSummationAndResidues
section










/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open Filter MeasureTheory
open scoped NumberField Classical Topology

namespace DedekindZetaZeroFree.LargeSieve

private lemma sum_pair (g : ({0, 1} : Finset ℝ) → ℂ) :
    (∑ p : ({0, 1} : Finset ℝ), g p) = g ⟨0, by simp⟩ + g ⟨1, by simp⟩ := by
  rw [show (Finset.univ : Finset ↥({0, 1} : Finset ℝ)) = {⟨0, by simp⟩, ⟨1, by simp⟩} from by
    ext p; simp [Subtype.ext_iff, Finset.mem_insert, Finset.mem_singleton, eq_comm, or_comm]]
  rw [Finset.sum_insert (by simp), Finset.sum_singleton]

def principalLogResidue0
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (P : Polynomial ℂ) (X : ℝ) : ℂ :=
  ∑ j ∈ P.support, (-1 : ℂ) ^ j * P.coeff j *
    iteratedDeriv j
      (fun s : ℂ => (X : ℂ) ^ s * principalZetaContinuation F hF s) 0

private lemma reflection_power {D q X : ℝ} (hD : 0 < D) (hq : 0 < q) (hX : 0 < X) (s : ℂ) :
    (X : ℂ) ^ s * (D * q : ℝ) ^ ((1 : ℂ) / 2 - s) =
      (X : ℂ) / (Real.sqrt q : ℂ) * (D : ℂ) ^ ((1 : ℂ) / 2 - s) *
        (X / q : ℝ) ^ (-(1 - s : ℂ)) := by
  have hqn : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hXn : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hsqrt : (q : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt q : ℂ) := by
    rw [show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hq.le, Real.sqrt_eq_rpow]
  push_cast
  rw [Complex.mul_cpow_ofReal_nonneg hD.le hq.le,
    Complex.div_cpow_ofReal_nonneg hX.le hq.le]
  have hpX : (X : ℂ) ^ s = (X : ℂ) * (X : ℂ) ^ (-(1 - s : ℂ)) := by
    conv_rhs => lhs; rw [← Complex.cpow_one (X : ℂ)]
    rw [← Complex.cpow_add _ _ hXn]
    congr 1; ring
  have hpq : (q : ℂ) ^ ((1 : ℂ) / 2 - s) =
      ((q : ℂ) ^ (-(1 - s : ℂ)))⁻¹ / (Real.sqrt q : ℂ) := by
    rw [← hsqrt, ← Complex.cpow_neg, ← Complex.cpow_sub _ _ hqn]
    congr 1; ring
  rw [hpX, hpq]
  ring

private lemma logarithmic_left_integral
    {F : Type} [Field F] [NumberField F]
    {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} {H : ℂ → ℂ}
    (hf : Vendor.LogMellinAdmissible f δ P H)
    (D : ℝ) (r : ℕ) (hD : 0 < D) (hr : 1 ≤ r)
    (q X : ℝ) (hq : 0 < q) (hX : 0 < X) (W : ℂ)
    (a : Ideal (𝓞 F) → ℂ) (ha : ∀ I, I ≠ ⊥ → ‖a I‖ ≤ 1)
    (L Lbar : ℂ → ℂ)
    (hFE : ∀ s : ℂ, s.re < 0 → L s = W * (D * q : ℝ) ^ ((1 : ℂ) / 2 - s) *
      Complex.Gammaℂ (1 - s) ^ r * (Complex.Gammaℂ s)⁻¹ ^ r * Lbar (1 - s))
    (hDS : ∀ s : ℂ, 1 < s.re → Lbar s = idealCoefficientLSeries a s) :
    let k := Vendor.reflectedLogDual D r H δ
    Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ‖a I.val * k (X * (Ideal.absNorm I.val : ℝ) / q)‖) ∧
    Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      a I.val * k (X * (Ideal.absNorm I.val : ℝ) / q)) ∧
    Vendor.verticalIntegral (-δ / 2) (Vendor.logMellinProduct H L X) =
      W * (X : ℂ) / (Real.sqrt q : ℂ) *
        (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
          a I.val * k (X * (Ideal.absNorm I.val : ℝ) / q)) := by
  let c : ℝ := 1 + δ / 2
  let K := Vendor.reflectedLogSpectrum D r H
  let k := Vendor.reflectedLogDual D r H δ
  have hc : 1 < c := by dsimp [c]; linarith [hf.delta_pos]
  have hcδ : c < 1 + δ := by dsimp [c]; linarith [hf.delta_pos]
  have hKcont : Continuous (fun t : ℝ => K ((c : ℂ) + t * Complex.I)) := by
    exact (Vendor.reflectedLogSpectrum_differentiableOn D r hD hr hf).continuousOn.comp_continuous
      (show Continuous (fun t : ℝ => (c : ℂ) + t * Complex.I) by fun_prop)
      (fun t => by simpa using And.intro hc hcδ)
  obtain ⟨_, _, _, hdn, hds, hVI, hVeq⟩ :=
    idealLogMellin_inverseSpectrum_interchange a ha K k hc (div_pos hX hq)
      hKcont (Vendor.reflectedLogSpectrum_verticalIntegrable D r hD hr hf c hc hcδ)
      (fun x hx => Vendor.reflectedLogDual_eq_mellinInv D r hD hr hf c x hc hcδ hx)
  have hscale : ∀ n : ℝ, X / q * n = X * n / q := by intro n; ring
  simp_rw [hscale] at hdn hds hVeq
  refine ⟨hdn, hds, ?_⟩
  let G : ℂ → ℂ := fun s => K s * (X / q : ℝ) ^ (-s) * idealCoefficientLSeries a s
  have heq : Vendor.verticalIntegral (-δ / 2) (Vendor.logMellinProduct H L X) =
      Vendor.verticalIntegral (-δ / 2) (fun s => (W * (X : ℂ) / (Real.sqrt q : ℂ)) * G (1 - s)) := by
    unfold Vendor.verticalIntegral
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    let s : ℂ := ((-δ / 2 : ℝ) : ℂ) + t * Complex.I
    have hs : s.re < 0 := by
      dsimp [s]
      simp only [Complex.add_re, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      linarith [hf.delta_pos]
    have ht : 1 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    change H s * (X : ℂ) ^ s * L s = _
    rw [hFE s hs]
    dsimp [G, K, Vendor.reflectedLogSpectrum, Vendor.logReflectionMultiplier]
    rw [← hDS (1 - s) ht]
    have hp := reflection_power hD hq hX s
    rw [show 1 - (1 - s) = s by ring, show 1 - s - 1 / 2 = (1 : ℂ) / 2 - s by ring]
    calc
      _ = W * H s * ((X : ℂ) ^ s * (D * q : ℝ) ^ ((1 : ℂ) / 2 - s)) *
          Complex.Gammaℂ (1 - s) ^ r * (Complex.Gammaℂ s)⁻¹ ^ r * Lbar (1 - s) := by ring
      _ = _ := by rw [hp]; ring
  rw [heq]
  have hreflect : Vendor.verticalIntegral (-δ / 2) (fun s =>
      (W * (X : ℂ) / (Real.sqrt q : ℂ)) * G (1 - s)) =
      Vendor.verticalIntegral c (fun s => (W * (X : ℂ) / (Real.sqrt q : ℂ)) * G s) := by
    have h := Vendor.verticalIntegral_one_sub (-δ / 2)
      (fun s => (W * (X : ℂ) / (Real.sqrt q : ℂ)) * G s)
    convert h using 1 <;> congr 1
    dsimp [c]; ring
  rw [hreflect, Vendor.verticalIntegral_const_mul c _ G hVI, hVeq]

theorem principal_logarithmic_contour
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} {H : ℂ → ℂ}
    (hf : Vendor.LogMellinAdmissible f δ P H) {X : ℝ} (hX : 0 < X)
    (a b : ℝ) (haδ : -δ < a) (ha0 : a < 0) (hb : 1 < b) :
    let M := Vendor.logMellinProduct H (principalZetaContinuation F hF) X
    Complex.VerticalIntegrable M a ∧ Complex.VerticalIntegrable M b ∧
    (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, f ((Ideal.absNorm I.val : ℝ) / X)) =
      Vendor.verticalIntegral b M ∧
    Vendor.verticalIntegral b M - Vendor.verticalIntegral a M =
      principalLogResidue0 F hF P X +
        principalZetaResidueCoefficient F hF * (X : ℂ) * H 1 := by
  obtain ⟨hholo, hpp0, hpp1, hG⟩ :=
    principalLogMellinProduct_contour_data F hF hf X hX
  obtain ⟨hbd_a, hbd_b⟩ :=
    principalLogMellinProduct_boundary_integrable F hF hf X hX a b haδ ha0 hb
  obtain ⟨Cg, Ag, hCg, hAg, hgrowth⟩ :=
    principalLogMellinProduct_subquadratic_growth F hF hf X hX a b haδ ha0 hb
  refine ⟨hbd_a, hbd_b, ?_, ?_⟩
  · have hnorm : ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
        ‖(fun I => principalCharacter F I) I‖ ≤ 1 :=
      fun I hI => by simp [principalCharacter_apply, hI]
    obtain ⟨_, hsrc⟩ :=
      idealLogMellin_source_interchange (fun I : Ideal (𝓞 F) => principalCharacter F I)
        hnorm hf hX hb
    have hsub : (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
          f ((Ideal.absNorm I.val : ℝ) / X))
        = ∑' I : Ideal (𝓞 F), idealMellinWeight (fun I => principalCharacter F I) f X I := by
      rw [show (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
            f ((Ideal.absNorm I.val : ℝ) / X))
          = ∑' x : ({I : Ideal (𝓞 F) | I ≠ ⊥}),
              f ((Ideal.absNorm x.val : ℝ) / X) from rfl,
        tsum_subtype ({I : Ideal (𝓞 F) | I ≠ ⊥})
          (fun I => f ((Ideal.absNorm I : ℝ) / X))]
      refine tsum_congr fun I => ?_
      by_cases hI : I = ⊥
      · simp [Set.indicator, idealMellinWeight, hI]
      · simp [Set.indicator, idealMellinWeight, hI, principalCharacter_apply]
    rw [hsub, ← hsrc]
    simp only [Vendor.verticalIntegral]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    simp only [Vendor.logMellinProduct]
    rw [idealCoefficientLSeries_eq_tsum_zeroBranch,
      principalZetaContinuation_eq_dirichlet F hF _ (by
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, add_zero]
        exact hb)]
    congr 1
    apply tsum_congr
    intro I
    by_cases hI : I = ⊥ <;> simp [hI, principalCharacter_apply]
  · have hab : a < b := by linarith
    have hmain := Vendor.verticalIntegral_sub_eq_sum_residues_of_finite_order
      (a := a) (b := b) hab ({0, 1} : Finset ℝ)
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with hp | hp
        · subst hp; exact ⟨ha0, by linarith⟩
        · subst hp; exact ⟨by linarith, by linarith⟩)
      (fun p => if (p.val : ℝ) = 0 then P.natDegree + 1 else 1)
      (fun p k => if (p.val : ℝ) = 0 then
          Vendor.logProductPrincipalCoeff P X (principalZetaContinuation F hF) k
        else if k = 1 then principalZetaResidueCoefficient F hF * (X : ℂ) * H 1 else 0)
      (Vendor.logMellinProduct H (principalZetaContinuation F hF) X) {s : ℂ | -δ < s.re}
      (isOpen_lt continuous_const Complex.continuous_re)
      (fun s hs => lt_of_lt_of_le haδ hs.1)
      (hholo.mono (by
        rintro s ⟨h1, h2⟩
        exact ⟨h1, (fun hs0 => h2 ⟨⟨0, by simp⟩, by simp [hs0]⟩),
          (fun hs1 => h2 ⟨⟨1, by simp⟩, by simp [hs1]⟩)⟩))
      (by
        refine ⟨hG.choose, hG.choose_spec.1, ?_⟩
        intro s hs hsne
        have hsum : (∑ p : ({0, 1} : Finset ℝ),
              ∑ k ∈ Finset.Icc 1 (if (p.val : ℝ) = 0 then P.natDegree + 1 else 1),
                (if (p.val : ℝ) = 0 then
                    Vendor.logProductPrincipalCoeff P X (principalZetaContinuation F hF) k
                  else if k = 1 then
                    principalZetaResidueCoefficient F hF * (X : ℂ) * H 1 else 0) /
                  (s - (p.val : ℂ)) ^ k)
            = (∑ j ∈ Finset.Icc 1 (P.natDegree + 1),
                Vendor.logProductPrincipalCoeff P X (principalZetaContinuation F hF) j /
                  s ^ j)
              + principalZetaResidueCoefficient F hF * (X : ℂ) * H 1 / (s - 1) := by
          rw [sum_pair]
          congr 1
          · simp
          · simp [Finset.Icc_self]
        rw [hsum, hG.choose_spec.2 s hs (hsne ⟨0, by simp⟩) (hsne ⟨1, by simp⟩)]
        ring)
      hbd_a hbd_b ⟨Cg, Ag, hCg, hAg, hgrowth⟩
    rw [hmain, sum_pair]
    simp only [Nat.succ_ne_zero, if_false, if_true, one_ne_zero, ↓reduceIte]
    rw [Vendor.logProductPrincipalCoeff_one]
    rfl

theorem principal_logarithmic_poisson
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} {H : ℂ → ℂ}
    (hf : Vendor.LogMellinAdmissible f δ P H) {X : ℝ} (hX : 0 < X) :
    let k := Vendor.reflectedLogDual (principalDiscriminant F)
      (principalComplexPlaces F) H δ
    Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ‖f ((Ideal.absNorm I.val : ℝ) / X)‖) ∧
    Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      f ((Ideal.absNorm I.val : ℝ) / X)) ∧
    Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ‖k (X * (Ideal.absNorm I.val : ℝ))‖) ∧
    Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      k (X * (Ideal.absNorm I.val : ℝ))) ∧
    (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, f ((Ideal.absNorm I.val : ℝ) / X)) =
      principalZetaResidueCoefficient F hF * (X : ℂ) * H 1 +
        principalLogResidue0 F hF P X +
        (X : ℂ) * (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
          k (X * (Ideal.absNorm I.val : ℝ))) := by
  have hnorm : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → ‖(1 : ℂ)‖ ≤ 1 := fun _ _ => by simp
  obtain ⟨hsn, hss⟩ := Vendor.logIdealTerm_summable (fun _ : Ideal (𝓞 F) => 1)
    hnorm hf.physical X hX
  have hn : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ‖f ((Ideal.absNorm I.val : ℝ) / X)‖) :=
    (hsn.subtype (fun I : Ideal (𝓞 F) => I ≠ ⊥)).congr
      (fun I => by simp only [Function.comp_apply, Vendor.logIdealTerm, if_neg I.property, one_mul])
  have hs : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      f ((Ideal.absNorm I.val : ℝ) / X)) :=
    (hss.subtype (fun I : Ideal (𝓞 F) => I ≠ ⊥)).congr
      (fun I => by simp only [Function.comp_apply, Vendor.logIdealTerm, if_neg I.property, one_mul])
  obtain ⟨hdn, hds, hleft⟩ := logarithmic_left_integral hf
    (principalDiscriminant F) (principalComplexPlaces F)
    (principalDiscriminant_pos F) (principalComplexPlaces_pos F hF)
    1 X one_pos hX 1 (fun _ : Ideal (𝓞 F) => 1) hnorm
    (principalZetaContinuation F hF) (principalZetaContinuation F hF)
    (fun s hs => by simpa only [mul_one, one_mul] using
      principalZetaContinuation_functional_equation F hF s hs)
    (fun s hs => by
      rw [principalZetaContinuation_eq_dirichlet F hF s hs,
        idealCoefficientLSeries_eq_tsum_zeroBranch]
      apply tsum_congr
      intro I
      split_ifs <;> simp)
  simp only [div_one, Real.sqrt_one, Complex.ofReal_one, one_mul] at hdn hds hleft
  obtain ⟨_, _, hsrc, hshift⟩ := principal_logarithmic_contour
     F hF hf hX (-δ / 2) 2
    (by linarith [hf.delta_pos]) (by linarith [hf.delta_pos]) (by norm_num)
  refine ⟨hn, hs, hdn, hds, ?_⟩
  rw [hsrc]
  rw [hleft] at hshift
  rw [sub_eq_iff_eq_add] at hshift
  rw [hshift]
  ring

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.FieldTransform.LogarithmicOriginExpansion
section








/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped NumberField Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve

theorem transformed_field_origin_uniform
    (D : ℝ) (r : ℕ) (b : ℝ)
    (hD : 0 < D) (hr : 1 ≤ r) (hb : 0 < b) :
    (∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
        Vendor.PositiveSideSupport b h → ∀ n : ℕ, n < r →
          ‖(originPolynomial D r h).coeff n‖ ≤ C * Vendor.S b N h) ∧
    (∀ (j : ℕ) (δ : ℝ), 0 < δ → δ < 1 →
      ∃ (N : ℕ) (C : ℝ), 0 < C ∧
        ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
          Vendor.PositiveSideSupport b h → ∀ x : ℝ, 0 < x → x ≤ 1 →
            ‖Vendor.EulerIter j (fun y : ℝ => fieldTransform D r h y -
              Polynomial.eval (Real.log y : ℂ) (originPolynomial D r h)) x‖ ≤
                C * Vendor.S b N h * x ^ δ) ∧
    (∀ (j : ℕ) (δ : ℝ), 0 < δ → δ < 1 →
      ∃ (N : ℕ) (C : ℝ), 0 < N ∧ 0 < C ∧
        ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
          Vendor.PositiveSideSupport b h → ∀ x : ℝ, 0 < x → x ≤ 1 →
            ‖Vendor.EulerIter j (fun y : ℝ => fieldTransform D r h (y ^ 2) -
              Polynomial.eval ((2 * Real.log y : ℝ) : ℂ) (originPolynomial D r h)) x‖ ≤
                C * Vendor.S b N h * x ^ (2 * δ)) ∧
    (∀ j n : ℕ, ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
        Vendor.PositiveSideSupport b h → ∀ x : ℝ, 1 ≤ x →
          ‖Vendor.EulerIter j (fieldTransform D r h) x‖ ≤
            C * Vendor.S b N h * Real.rpow x (-(n : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨N, C, hC, hb'⟩ := originPolynomial_coeff_uniform_bound D r b hD hr hb
    exact ⟨N, C, hC, fun h hh hhc hsupp n hn =>
      hb' h hh hhc (fun x hx => hsupp x hx) n hn⟩
  · intro j δ hδ hδ1
    obtain ⟨N, C, hC, hb'⟩ :=
      fieldTransform_origin_remainder_uniform_bound D r b δ j hD hr hb hδ hδ1
    exact ⟨N, C, hC, fun h hh hhc hsupp x hx hx1 =>
      hb' h hh hhc (fun y hy => hsupp y hy) x hx hx1⟩
  · intro j δ hδ hδ1
    obtain ⟨N, C, hN, hC, hb'⟩ :=
      fieldTransform_comp_sq_origin_remainder_uniform_bound D r b δ j hD hr hb hδ hδ1
    exact ⟨N, C, hN, hC, fun h hh hhc hsupp x hx hx1 =>
      hb' h hh hhc (fun y hy => hsupp y hy) x hx hx1⟩
  · intro j n
    obtain ⟨N, C, hC, hb'⟩ :=
      fieldTransform_uniform_euler_two_ended_bound D r b j n 1 hD hr hb (by norm_num)
    exact ⟨N, C, hC, fun h hh hhc hsupp x hx1 => (hb' h hh hhc hsupp).2 x hx1⟩

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.LogarithmicTransformAdmissibility
section







/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped Classical ContDiff Topology
open Filter MeasureTheory

namespace DedekindZetaZeroFree.LargeSieve.Vendor

private theorem exists_posSideSupport (h : ℝ → ℂ) (hhc : HasCompactSupport h) :
    ∃ b : ℝ, 0 < b ∧ PositiveSideSupport b h := by
  obtain ⟨K, hK, hK0⟩ := exists_compact_iff_hasCompactSupport.mpr hhc
  obtain ⟨b, hb⟩ := hK.bddAbove
  refine ⟨max b 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx => hK0 x ?_⟩
  intro hxK
  exact absurd (hb hxK) (not_le.mpr (lt_of_le_of_lt (le_max_left _ _) hx))

private theorem fieldTransform_logMellinPhysical
    (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    LogMellinPhysical (fieldTransform D r h) δ (originPolynomial D r h) := by
  obtain ⟨b, hb, hb0⟩ := exists_posSideSupport h hhc
  refine ⟨hδ, fieldTransform_contDiffOn D r h hD hr hh hhc, ?_, ?_⟩
  · intro j n
    obtain ⟨C, hC, _, hinf⟩ :=
      fieldTransform_euler_two_ended_bound D r h hD hr hh hhc j n δ hδ
    exact ⟨C, hC.le, hinf⟩
  · intro j
    obtain ⟨N, C, hC, hbound⟩ :=
      (transformed_field_origin_uniform D r b hD hr hb).2.1 j δ hδ hδ1
    have hS := S_nonneg b hb N h hh
    refine ⟨C * S b N h, mul_nonneg hC.le hS, fun x hx hx1 => ?_⟩
    exact hbound h hh hhc hb0 x hx hx1

private theorem B_differentiableAt_of_lt_one (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) {δ : ℝ} (hδ1 : δ < 1)
    (s : ℂ) (hs : -δ < s.re) (hs0 : s ≠ 0) :
    DifferentiableAt ℂ (B D r h) s := by
  have hs1 : -1 < s.re := lt_trans (by linarith) hs
  have hU : ({s : ℂ | -1 < s.re ∧ s ≠ 0}) ∈ 𝓝 s :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne).mem_nhds
      ⟨hs1, hs0⟩
  refine (A_div_analyticOnNhd D r h hD hr hh hhc s ⟨hs1, hs0⟩).differentiableAt
    |>.congr_of_eventuallyEq ?_
  filter_upwards [hU] with s' hs'
  exact B_eq_A_div D r h hD hr hh hhc s' hs'.1 hs'.2

private theorem smooth_euler {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (j : ℕ) : ContDiffOn ℝ ∞ (EulerIter j f) (Set.Ioi 0) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    have hd : ContDiffOn ℝ ∞ (deriv (EulerIter j f)) (Set.Ioi 0) :=
      ih.deriv_of_isOpen isOpen_Ioi (by simp)
    have hm : ContDiffOn ℝ ∞ (fun x : ℝ => (x : ℂ) * deriv (EulerIter j f) x)
        (Set.Ioi 0) := Complex.ofRealCLM.contDiff.contDiffOn.mul hd
    exact hm.congr (fun x hx => EulerIter_succ_of_pos j f x hx)

private theorem euler_sq {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (j : ℕ) : ∀ x : ℝ, 0 < x →
      EulerIter j (fun y => f (y ^ 2)) x = (2 : ℂ) ^ j * EulerIter j f (x ^ 2) := by
  induction j with
  | zero => intro x hx; simp
  | succ j ih =>
    intro x hx
    have hx2 : 0 < x ^ 2 := pow_pos hx 2
    have hd : DifferentiableAt ℝ (EulerIter j f) (x ^ 2) :=
      ((smooth_euler hf j).differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds hx2)
    have hs := hd.hasDerivAt.scomp (h := fun y : ℝ => y ^ 2) x
      (show HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x by
        simpa using (hasDerivAt_pow 2 x))
    have hsq : HasDerivAt (fun y : ℝ => EulerIter j f (y ^ 2))
        ((2 * x : ℝ) • deriv (EulerIter j f) (x ^ 2)) x := by
      simpa [Function.comp_def] using hs
    have heq : EulerIter j (fun y => f (y ^ 2)) =ᶠ[𝓝 x]
        (fun y => (2 : ℂ) ^ j * EulerIter j f (y ^ 2)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact ih y hy
    rw [EulerIter_succ_of_pos _ _ _ hx, heq.deriv_eq,
      deriv_const_mul _ hsq.differentiableAt, hsq.deriv,
      EulerIter_succ_of_pos _ _ _ hx2, pow_succ]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow]
    ring

private theorem euler_congr_pos {f g : ℝ → ℂ} (hfg : ∀ x, 0 < x → f x = g x)
    (j : ℕ) : ∀ x, 0 < x → EulerIter j f x = EulerIter j g x := by
  induction j with
  | zero => exact hfg
  | succ j ih =>
    intro x hx
    have heq : EulerIter j f =ᶠ[𝓝 x] EulerIter j g := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact ih y hy
    rw [EulerIter_succ_of_pos _ _ _ hx, EulerIter_succ_of_pos _ _ _ hx, heq.deriv_eq]

private theorem smooth_log_poly (P : Polynomial ℂ) :
    ContDiffOn ℝ ∞ (fun x : ℝ => P.eval (Real.log x : ℂ)) (Set.Ioi 0) := by
  have hp : ContDiff ℝ ∞ (fun z : ℂ => P.eval z) := by
    have h : ContDiff ℂ ∞ (fun z : ℂ => P.aeval z) := Polynomial.contDiff_aeval P ∞
    simpa only [Polynomial.coe_aeval_eq_eval] using h.restrict_scalars ℝ
  have hl : ContDiffOn ℝ ∞ Real.log (Set.Ioi 0) :=
    Real.contDiffOn_log.mono (fun x hx => by simpa using ne_of_gt hx)
  exact hp.comp_contDiffOn (Complex.ofRealCLM.contDiff.comp_contDiffOn hl)

private theorem physical_sq {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ}
    (hf : LogMellinPhysical f δ P) :
    LogMellinPhysical (fun x : ℝ => f (x ^ 2)) (2 * δ)
      (P.comp (Polynomial.C (2 : ℂ) * Polynomial.X)) := by
  refine ⟨by linarith [hf.delta_pos], ?_, ?_, ?_⟩
  · exact hf.contDiffOn.comp (((contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2).contDiffOn)
      (fun x hx => by simpa using pow_pos hx 2)
  · intro j n
    obtain ⟨C, hC, hb⟩ := hf.rapid_decay j n
    refine ⟨(2 : ℝ) ^ j * C, by positivity, fun x hx => ?_⟩
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
    rw [euler_sq hf.contDiffOn j x hx0, norm_mul, norm_pow]
    norm_num only [Complex.norm_ofNat]
    have hp : Real.rpow (x ^ 2) (-(n : ℝ)) ≤ Real.rpow x (-(n : ℝ)) := by
      have he : Real.rpow (x ^ 2) (-(n : ℝ)) = Real.rpow x (2 * -(n : ℝ)) :=
        (congrArg (fun z => Real.rpow z (-(n : ℝ))) (Real.rpow_two x).symm).trans
          (Real.rpow_mul hx0.le 2 (-(n : ℝ))).symm
      exact he.le.trans (Real.rpow_le_rpow_of_exponent_le hx (by nlinarith))
    calc (2 : ℝ) ^ j * ‖EulerIter j f (x ^ 2)‖
        ≤ (2 : ℝ) ^ j * (C * Real.rpow (x ^ 2) (-(n : ℝ))) :=
          mul_le_mul_of_nonneg_left (hb _ hx2) (by positivity)
      _ ≤ (2 : ℝ) ^ j * (C * Real.rpow x (-(n : ℝ))) := by gcongr
      _ = ((2 : ℝ) ^ j * C) * Real.rpow x (-(n : ℝ)) := by ring
  · intro j
    obtain ⟨C, hC, hb⟩ := hf.origin_remainder j
    refine ⟨(2 : ℝ) ^ j * C, by positivity, fun x hx hx1 => ?_⟩
    have heq : ∀ y : ℝ, 0 < y →
        f (y ^ 2) - (P.comp (Polynomial.C (2 : ℂ) * Polynomial.X)).eval (Real.log y : ℂ) =
          (fun z => f z - P.eval (Real.log z : ℂ)) (y ^ 2) := by
      intro y hy
      simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
      norm_num
    rw [euler_congr_pos heq j x hx,
      euler_sq (hf.contDiffOn.sub (smooth_log_poly P)) j x hx, norm_mul, norm_pow]
    norm_num only [Complex.norm_ofNat]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hp : Real.rpow (x ^ 2) δ = Real.rpow x (2 * δ) := by
      exact (congrArg (fun z => Real.rpow z δ) (Real.rpow_two x).symm).trans
        (Real.rpow_mul hx.le 2 δ).symm
    calc (2 : ℝ) ^ j * ‖EulerIter j (fun z => f z - P.eval (Real.log z : ℂ)) (x ^ 2)‖
        ≤ (2 : ℝ) ^ j * (C * Real.rpow (x ^ 2) δ) :=
          mul_le_mul_of_nonneg_left (hb _ (pow_pos hx 2) hx2) (by positivity)
      _ = ((2 : ℝ) ^ j * C) * Real.rpow x (2 * δ) := by rw [hp]; ring

end DedekindZetaZeroFree.LargeSieve.Vendor

namespace DedekindZetaZeroFree.LargeSieve.Vendor.LogMellinAdmissible

theorem comp_sq {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} {H : ℂ → ℂ}
    (hf : DedekindZetaZeroFree.LargeSieve.Vendor.LogMellinAdmissible f δ P H) :
    DedekindZetaZeroFree.LargeSieve.Vendor.LogMellinAdmissible (fun x : ℝ => f (x ^ 2)) (2 * δ)
      (P.comp (Polynomial.C (2 : ℂ) * Polynomial.X))
      (fun s : ℂ => (1 / 2 : ℂ) * H (s / 2)) := by
  have hp := physical_sq hf.physical
  have ha := logMellinContinuation_admissible hp
  have hre : ∀ s : ℂ, (s / 2).re = s.re / 2 := by
    intro s
    rw [Complex.div_re]
    norm_num [Complex.normSq]
    ring
  have hm : ∀ s : ℂ, 0 < s.re →
      (1 / 2 : ℂ) * H (s / 2) = mellin (fun x : ℝ => f (x ^ 2)) s := by
    intro s hs
    have hs2 : 0 < (s / 2).re := by rw [hre]; linarith
    rw [hf.eq_mellin _ hs2]
    have he := mellin_comp_rpow f s 2
    simp only [Real.rpow_two] at he
    simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 2), Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_ofNat, one_div] using he.symm
  have hd : ∀ s : ℂ, -(2 * δ) < s.re → s ≠ 0 →
      DifferentiableAt ℂ (fun z : ℂ => (1 / 2 : ℂ) * H (z / 2)) s := by
    intro s hs hs0
    have hs2 : -δ < (s / 2).re := by rw [hre]; linarith
    have hne : s / 2 ≠ 0 := div_ne_zero hs0 (by norm_num)
    exact (differentiableAt_const _).mul
      ((hf.differentiableAt _ hs2 hne).comp s (by fun_prop))
  have heq : ∀ s : ℂ, -(2 * δ) < s.re → s ≠ 0 →
      (1 / 2 : ℂ) * H (s / 2) =
        logMellinContinuation (fun x : ℝ => f (x ^ 2))
          (P.comp (Polynomial.C (2 : ℂ) * Polynomial.X)) s :=
    fun s hs hs0 => logMellinContinuation_unique hp _ hm hd s hs hs0
  refine ⟨hp, hm, ?_, ?_⟩
  · obtain ⟨A, hA, hAH⟩ := ha.holomorphic_remainder
    exact ⟨A, hA, fun s hs hs0 => by rw [heq s hs hs0, hAH s hs hs0]⟩
  · intro u v hu huv N
    obtain ⟨C, hC, hb⟩ := ha.rapid_vertical_decay u v hu huv N
    refine ⟨C, hC, fun σ t hσ hσv ht => ?_⟩
    have hs : -(2 * δ) < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
      simpa using lt_of_lt_of_le hu hσ
    have hs0 : ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro hz
      have hti : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      rw [hz] at hti
      have ht0 : t = 0 := by simpa using hti.symm
      rw [ht0, abs_zero] at ht
      linarith
    rw [heq _ hs hs0]
    exact hb σ t hσ hσv ht

end DedekindZetaZeroFree.LargeSieve.Vendor.LogMellinAdmissible

namespace DedekindZetaZeroFree.LargeSieve

theorem fieldTransform_logMellinAdmissible
    (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    Vendor.LogMellinAdmissible (fieldTransform D r h) δ
      (originPolynomial D r h) (B D r h) := by
  have hphys := Vendor.fieldTransform_logMellinPhysical D r h hD hr hh hhc δ hδ hδ1
  have hadm := Vendor.logMellinContinuation_admissible hphys
  have hM : ∀ s : ℂ, 0 < s.re → B D r h s = mellin (fieldTransform D r h) s :=
    fun s hs => (mellin_fieldTransform_eq_B D r h hD hr hh hhc s hs).symm
  have hR : ∀ s : ℂ, -δ < s.re → s ≠ 0 → DifferentiableAt ℂ (B D r h) s :=
    fun s hs hs0 => Vendor.B_differentiableAt_of_lt_one D r h hD hr hh hhc hδ1 s hs hs0
  have hEq : ∀ s : ℂ, -δ < s.re → s ≠ 0 →
      B D r h s = Vendor.logMellinContinuation (fieldTransform D r h)
        (originPolynomial D r h) s :=
    fun s hs hs0 => Vendor.logMellinContinuation_unique hphys (B D r h) hM hR s hs hs0
  refine ⟨hphys, hM, ?_, ?_⟩
  · obtain ⟨A, hAdiff, hAeq⟩ := hadm.holomorphic_remainder
    exact ⟨A, hAdiff, fun s hs hs0 => by rw [hEq s hs hs0, hAeq s hs hs0]⟩
  · intro u v hu huv N
    obtain ⟨C, hC, hbound⟩ := hadm.rapid_vertical_decay u v hu huv N
    refine ⟨C, hC, fun σ t hσ hσv ht => ?_⟩
    have hσre : -δ < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
      simpa using lt_of_lt_of_le hu hσ
    have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    have hs0 : ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro hcon
      have ht0 : t = 0 := by rw [hcon] at him; simpa using him.symm
      rw [ht0] at ht
      simp only [abs_zero] at ht
      exact absurd ht (by norm_num)
    rw [hEq _ hσre hs0]
    exact hbound σ t hσ hσv ht

theorem fieldTransform_comp_sq_logMellinAdmissible
    (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    Vendor.LogMellinAdmissible (fun x : ℝ => fieldTransform D r h (x ^ 2)) (2 * δ)
      ((originPolynomial D r h).comp (Polynomial.C (2 : ℂ) * Polynomial.X))
      (fun s : ℂ => (1 / 2 : ℂ) * B D r h (s / 2)) := by
  exact Vendor.LogMellinAdmissible.comp_sq
    (fieldTransform_logMellinAdmissible D r h hD hr hh hhc δ hδ hδ1)

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.PrincipalHeckeSummation
section








section

noncomputable section
open scoped NumberField Classical ContDiff Topology
open Filter

namespace DedekindZetaZeroFree.LargeSieve.PrincipalPoisson

 def numerator {F : Type} [Field F] [NumberField F]
    (data : PrincipalHeckeData F) (Q : ℂ → ℂ) (X : ℝ) (s : ℂ) : ℂ :=
  (X : ℂ) ^ s * (principalDiscriminant F : ℂ) ^ (-s / 2) *
    (Complex.Gammaℂ s)⁻¹ ^ (principalComplexPlaces F - 1) * Q s * data.E s
private lemma numerator_diff {F : Type} [Field F] [NumberField F]
    (data : PrincipalHeckeData F) (Q : ℂ → ℂ) (hQ : Differentiable ℂ Q)
    (X : ℝ) (hX : 0 < X) : Differentiable ℂ (numerator data Q X) := by
  unfold numerator
  apply Differentiable.mul _ data.E_differentiable
  apply Differentiable.mul _ hQ
  apply Differentiable.mul _ (Complex.differentiable_Gammaℂ_inv.pow _)
  exact (differentiable_id.const_cpow (by simp [hX.ne'])).mul
    ((differentiable_neg.div_const _).const_cpow
      (by simp [ne_of_gt (principalDiscriminant_pos F)]))
private lemma dslope_diff (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ) :
    Differentiable ℂ (dslope f c) := by
  rw [← differentiableOn_univ] at *
  exact (Complex.differentiableOn_dslope (by simp)).mpr hf
private lemma regular_algebra (f : ℂ → ℂ) (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    dslope (dslope f 0) 1 s = f s / (s * (s - 1)) - (f 1 / (s - 1) + (-f 0) / s) := by
  rw [dslope_of_ne _ hs1, slope_def_field, dslope_of_ne _ hs0,
    slope_def_field, dslope_of_ne _ (by norm_num : (1 : ℂ) ≠ 0), slope_def_field]
  simp only [sub_zero, div_one]
  field_simp
  <;> ring
private lemma residues_numerator {F : Type} [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) (data : PrincipalHeckeData F)
    (h : ℝ → ℂ) (Q : ℂ → ℂ) (hQ : Differentiable ℂ Q) (hQ0 : Q 0 = h 0 / 2)
    (X : ℝ) (hX : 0 < X) :
    numerator data Q X 1 = principalMellinResidueOne data Q X ∧
    -(numerator data Q X 0) = principalMellinResidueZero data h := by
  have hc := (numerator_diff data Q hQ X hX).continuous
  have ht1 : Tendsto (fun s : ℂ => numerator data Q X s / s)
      (𝓝[≠] (1 : ℂ)) (𝓝 (numerator data Q X 1)) := by
    have H := ((hc.continuousAt.tendsto.div tendsto_id (by norm_num : (1 : ℂ) ≠ 0)).mono_left (y := 𝓝[≠] (1 : ℂ)) nhdsWithin_le_nhds)
    convert H using 1 <;> first | rfl | (norm_num <;> ring)
  have he1 : (fun s : ℂ => (s - 1) * principalMellinIntegrand data Q X s) =ᶠ[𝓝[≠] 1]
      (fun s => numerator data Q X s / s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    change s ≠ _ at hs
    unfold principalMellinIntegrand numerator
    field_simp [hs, sub_ne_zero.mpr hs]
  have ht0 : Tendsto (fun s : ℂ => numerator data Q X s / (s - 1))
      (𝓝[≠] (0 : ℂ)) (𝓝 (-numerator data Q X 0)) := by
    have H := ((hc.continuousAt.tendsto.div (tendsto_id.sub tendsto_const_nhds)
      (by norm_num : (0 : ℂ) - 1 ≠ 0)).mono_left (y := 𝓝[≠] (0 : ℂ)) nhdsWithin_le_nhds)
    convert H using 1 <;> first | rfl | (norm_num <;> ring)
  have he0 : (fun s : ℂ => s * principalMellinIntegrand data Q X s) =ᶠ[𝓝[≠] 0]
      (fun s => numerator data Q X s / (s - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    change s ≠ _ at hs
    unfold principalMellinIntegrand numerator
    field_simp [hs, sub_ne_zero.mpr hs]
  exact ⟨(tendsto_nhds_unique (ht1.congr' he1.symm)
      (principalMellinIntegrand_residue_one hF data Q hQ X hX)),
    (tendsto_nhds_unique (ht0.congr' he0.symm)
      (principalMellinIntegrand_residue_zero hF data h Q hQ hQ0 X hX))⟩
private lemma integrand_growth {F : Type} [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) (data : PrincipalHeckeData F)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (X : ℝ) (hX : 0 < X) (a b : ℝ) (hab : a ≤ b) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ σ t : ℝ, σ ∈ Set.Icc a b → 1 ≤ |t| →
      ‖principalMellinIntegrand data (Vendor.originMellinQ h) X
        ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * Real.exp (A * (1 + |t|) ^ (3 / 2 : ℝ)) := by
  obtain ⟨CG, AG, hCG, hAG, hG⟩ := Vendor.inverse_Gammaℂ_strip_exp_bound a b
    (principalComplexPlaces F)
  obtain ⟨CH, hCH, hH⟩ := Vendor.Gammaℂ_mul_originMellinQ_rapid_decay h hh hc a b hab 0
  obtain ⟨CE, hE⟩ := data.E_growth (1 / 2) (by norm_num)
  have hCE : 0 ≤ CE := by
    have := hE 0
    simp only [norm_zero, Real.zero_rpow (by norm_num : (1 + (1 / 2 : ℝ)) ≠ 0), Real.exp_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  have hD := (principalDiscriminant_pos F).le
  let B := 1 + max |a| |b|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpowcont : ContinuousOn (fun σ : ℝ =>
      X ^ σ * (principalDiscriminant F) ^ (-σ / 2)) (Set.Icc a b) := by
    exact ((Real.continuous_const_rpow hX.ne').mul
      ((Real.continuous_const_rpow (principalDiscriminant_pos F).ne').comp
        (by fun_prop))).continuousOn
  obtain ⟨CP, hCP⟩ := isCompact_Icc.exists_bound_of_continuousOn hpowcont
  let P := max CP 0
  have hP : 0 ≤ P := le_max_right _ _
  refine ⟨P * CG * CH * CE, AG + B ^ (3 / 2 : ℝ), by positivity, by positivity, ?_⟩
  intro σ t hσ ht
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = t := by simp [s]
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht; linarith
  have hGamma : Complex.Gammaℂ s ≠ 0 := by
    unfold Complex.Gammaℂ
    apply mul_ne_zero (mul_ne_zero (by norm_num) (by simp [Real.pi_ne_zero]))
    apply Complex.Gamma_ne_zero
    intro n hn
    apply ht0
    have := congrArg Complex.im hn
    simpa [hsim] using this
  have hidentity : principalMellinIntegrand data (Vendor.originMellinQ h) X s =
      (X : ℂ) ^ s * (principalDiscriminant F : ℂ) ^ (-s / 2) *
      (Complex.Gammaℂ s)⁻¹ ^ principalComplexPlaces F *
      (Complex.Gammaℂ s * Vendor.originMellinQ h s) * data.E s / (s * (s - 1)) := by
    unfold principalMellinIntegrand
    rw [show principalComplexPlaces F = (principalComplexPlaces F - 1) + 1 by
      have := principalComplexPlaces_pos F hF; omega, pow_succ]
    simp only [Nat.add_sub_cancel]
    simp [mul_assoc, hGamma]
  have hPole : 1 ≤ ‖s * (s - 1)‖ := by
    rw [norm_mul]
    have h1 : 1 ≤ ‖s‖ := ht.trans (by simpa [hsim] using Complex.abs_im_le_norm s)
    have h2 : 1 ≤ ‖s - 1‖ := ht.trans (by simpa [hsim] using Complex.abs_im_le_norm (s - 1))
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hreal : X ^ σ * principalDiscriminant F ^ (-σ / 2) ≤ P := by
    have := hCP σ hσ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
    exact this.trans (le_max_left _ _)
  have hH' : ‖Complex.Gammaℂ s * Vendor.originMellinQ h s‖ ≤ CH := by
    simpa [s] using hH σ t hσ.1 hσ.2 ht
  have hG' : ‖(Complex.Gammaℂ s)⁻¹‖ ^ principalComplexPlaces F ≤ CG * Real.exp (AG * |t|) := by
    simpa [hsim] using hG s (hsre ▸ hσ)
  have hn : ‖s‖ ≤ B * (1 + |t|) := by
    have hσabs : |σ| ≤ max |a| |b| := by
      rw [abs_le]
      exact ⟨(neg_abs_le a).trans hσ.1 |>.trans' (neg_le_neg (le_max_left _ _)),
        hσ.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
    calc ‖s‖ ≤ |σ| + |t| := by simpa [s] using norm_add_le (σ : ℂ) ((t : ℂ) * Complex.I)
      _ ≤ B * (1 + |t|) := by dsimp [B]; nlinarith [abs_nonneg t, le_max_left |a| |b|, abs_nonneg a]
  have hE' : ‖data.E s‖ ≤ CE * Real.exp (B ^ (3 / 2 : ℝ) * (1 + |t|) ^ (3 / 2 : ℝ)) := by
    apply (hE s).trans
    apply mul_le_mul_of_nonneg_left _ hCE
    apply Real.exp_le_exp.mpr
    rw [show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num]
    calc ‖s‖ ^ (3 / 2 : ℝ) ≤ (B * (1 + |t|)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) hn (by norm_num)
      _ = _ := Real.mul_rpow hB (by positivity)
  have hExp : AG * |t| ≤ AG * (1 + |t|) ^ (3 / 2 : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hAG
    exact (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)).trans
      (Real.self_le_rpow_of_one_le (by linarith [abs_nonneg t]) (by norm_num))
  rw [hidentity, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
    Complex.norm_cpow_eq_rpow_re_of_pos hX,
    Complex.norm_cpow_eq_rpow_re_of_pos (principalDiscriminant_pos F), hsre,
    show (-s / 2).re = -σ / 2 by simp [hsre]]
  calc X ^ σ * principalDiscriminant F ^ (-σ / 2) *
        ‖(Complex.Gammaℂ s)⁻¹‖ ^ principalComplexPlaces F *
        ‖Complex.Gammaℂ s * Vendor.originMellinQ h s‖ * ‖data.E s‖ / ‖s * (s - 1)‖
      ≤ X ^ σ * principalDiscriminant F ^ (-σ / 2) *
        ‖(Complex.Gammaℂ s)⁻¹‖ ^ principalComplexPlaces F *
        ‖Complex.Gammaℂ s * Vendor.originMellinQ h s‖ * ‖data.E s‖ :=
      div_le_self (by positivity) hPole
    _ ≤ P * (CG * Real.exp (AG * |t|)) * CH *
        (CE * Real.exp (B ^ (3 / 2 : ℝ) * (1 + |t|) ^ (3 / 2 : ℝ))) := by
      gcongr
    _ = P * CG * CH * CE * Real.exp (AG * |t| + B ^ (3 / 2 : ℝ) * (1 + |t|) ^ (3 / 2 : ℝ)) := by
      rw [Real.exp_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith

theorem principalMellinIntegrand_contour_shift
    {F : Type} [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (data : PrincipalHeckeData F) (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hcompact : HasCompactSupport h)
    (X : ℝ) (hX : 0 < X) (a b : ℝ)
    (ha : -1 < a) (ha0 : a < 0) (hb : 1 < b)
    (hleft : Complex.VerticalIntegrable
      (principalMellinIntegrand data (Vendor.originMellinQ h) X) a)
    (hright : Complex.VerticalIntegrable
      (principalMellinIntegrand data (Vendor.originMellinQ h) X) b) :
    Vendor.verticalIntegral b (principalMellinIntegrand data (Vendor.originMellinQ h) X) -
      Vendor.verticalIntegral a (principalMellinIntegrand data (Vendor.originMellinQ h) X) =
        principalMellinResidueOne data (Vendor.originMellinQ h) X +
          principalMellinResidueZero data h := by
  let Q := Vendor.originMellinQ h
  have hQ := Vendor.originMellinQ_differentiable h hh hcompact
  have hQ0 := Vendor.originMellinQ_zero h hh hcompact
  have hnum := numerator_diff data Q hQ X hX
  obtain ⟨hR1, hR0⟩ := residues_numerator hF data h Q hQ hQ0 X hX
  let p : Fin 2 → ℝ := ![1, 0]
  let R : Fin 2 → ℂ := ![principalMellinResidueOne data Q X,
    principalMellinResidueZero data h]
  have hp : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at *
  have hpstrip : ∀ j, p j ∈ Set.Ioo a b := by
    intro j
    fin_cases j <;> simp [p] <;> constructor <;> linarith
  have hdiff : DifferentiableOn ℂ (principalMellinIntegrand data Q X)
      (Set.univ \ Set.range (fun j => (p j : ℂ))) := by
    intro s hs
    have h0 : s ≠ 0 := by
      intro h
      apply hs.2
      exact ⟨1, by simp [p, h]⟩
    have h1 : s ≠ 1 := by
      intro h
      apply hs.2
      exact ⟨0, by simp [p, h]⟩
    exact ((hnum s).div (differentiableAt_id.mul (differentiableAt_id.sub_const 1))
      (mul_ne_zero h0 (sub_ne_zero.mpr h1))).differentiableWithinAt
  have hregular : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g Set.univ ∧
      ∀ s ∈ Set.univ, (∀ j, s ≠ (p j : ℂ)) →
        g s = principalMellinIntegrand data Q X s - ∑ j : Fin 2, R j / (s - (p j : ℂ)) := by
    refine ⟨dslope (dslope (numerator data Q X) 0) 1,
      (dslope_diff _ (dslope_diff _ hnum 0) 1).differentiableOn, ?_⟩
    intro s hs hsp
    have h0 : s ≠ 0 := by simpa [p] using hsp 1
    have h1 : s ≠ 1 := by simpa [p] using hsp 0
    rw [regular_algebra _ s h0 h1]
    simp only [Fin.sum_univ_two, R, p, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.ofReal_one, Complex.ofReal_zero, sub_zero]
    rw [hR1, ← hR0]
    rfl
  have hshift := Vendor.verticalIntegral_sub_eq_sum_residues_of_subquadratic_strip_growth
    (a := a) (b := b) (by linarith) 2 p R hp hpstrip
    (principalMellinIntegrand data Q X) Set.univ isOpen_univ (by simp) hdiff hregular
    hleft hright (integrand_growth hF data h hh hcompact X hX a b (by linarith))
  simpa [Fin.sum_univ_two, R, Q] using hshift

end DedekindZetaZeroFree.LargeSieve.PrincipalPoisson

end

end

section

noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.PrincipalPoisson

theorem principalMellinIntegrand_one_sub_eq_dual
    {F : Type} [Field F] [NumberField F] (data : PrincipalHeckeData F)
    (h : ℝ → ℂ) (X : ℝ) (hX : 0 < X) (s : ℂ) (hs : 1 < s.re) :
    principalMellinIntegrand data (Vendor.originMellinQ h) X (1 - s) =
      (X : ℂ) * (B (principalDiscriminant F) (principalComplexPlaces F) h s *
        (X : ℂ) ^ (-s) * idealCoefficientLSeries (principalCharacter F) s) := by
  have hs0 : s ≠ 0 := by
    intro h0; rw [h0] at hs; norm_num at hs
  have hs1 : s ≠ 1 := by
    intro h1; rw [h1] at hs; norm_num at hs
  have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have h1s1 : 1 - s ≠ 1 := by
    intro hh; exact hs0 (by linear_combination -hh)

  have hE : data.E (1 - s) = s * (s - 1) * data.Lambda s := by
    rw [data.E_eq_mul_Lambda (1 - s) h1s0 h1s1,
      ← data.Lambda_functional_equation s hs0 hs1]
    ring

  have hL : (∑' I : Ideal (𝓞 F),
      if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s)) =
      idealCoefficientLSeries (principalCharacter F) s := by
    rw [idealCoefficientLSeries]
    rw [show (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
          (principalCharacter F).toFun I.val * (Ideal.absNorm I.val : ℂ) ^ (-s)) =
        (∑' I : ↑({I : Ideal (𝓞 F) | I ≠ ⊥}),
          (principalCharacter F).toFun I.val * (Ideal.absNorm I.val : ℂ) ^ (-s))
        from rfl]
    rw [tsum_subtype ({I : Ideal (𝓞 F) | I ≠ ⊥})
      (fun I => (principalCharacter F).toFun I * (Ideal.absNorm I : ℂ) ^ (-s))]
    apply tsum_congr
    intro I
    by_cases hI : I = ⊥
    · simp [Set.indicator, hI]
    · simp [Set.indicator, hI, principalCharacter_apply]
  have hLam := data.Lambda_dirichlet s hs
  have hXne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hDne : (principalDiscriminant F : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (principalDiscriminant_pos F))

  have hXpow : (X : ℂ) ^ (1 - s) = (X : ℂ) * (X : ℂ) ^ (-s) := by
    rw [show (1 - s : ℂ) = 1 + (-s) by ring,
      Complex.cpow_add 1 (-s) hXne, Complex.cpow_one]
  have hDpow : (principalDiscriminant F : ℂ) ^ (-(1 - s) / 2) *
      (principalDiscriminant F : ℂ) ^ (s / 2) =
      (principalDiscriminant F : ℂ) ^ (s - 1 / 2) := by
    rw [← Complex.cpow_add (-(1 - s) / 2) (s / 2) hDne]
    congr 1
    ring
  have hden : (1 - s) * ((1 - s) - 1) = s * (s - 1) := by ring
  have hdenne : (1 - s) * ((1 - s) - 1) ≠ 0 := by
    rw [hden]
    exact mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
  rw [principalMellinIntegrand, B]
  rw [hE, hLam, hL]
  rw [div_eq_iff hdenne]
  rw [hXpow, ← hDpow, hden]
  ring

end DedekindZetaZeroFree.LargeSieve.PrincipalPoisson

end

end

section

noncomputable section
open scoped NumberField Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve.PrincipalPoisson

theorem principalMellinIntegrand_eq_primal
    {F : Type} [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (data : PrincipalHeckeData F) (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hcompact : HasCompactSupport h)
    (X : ℝ) (hX : 0 < X) (s : ℂ) (hs : 1 < s.re) :
    principalMellinIntegrand data (Vendor.originMellinQ h) X s =
      mellin h s * (X : ℂ) ^ s * idealCoefficientLSeries (principalCharacter F) s := by
  have hs0 : s ≠ 0 := by intro hc; rw [hc] at hs; norm_num at hs
  have hs1 : s ≠ 1 := by intro hc; rw [hc] at hs; norm_num at hs
  have hD : (principalDiscriminant F : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (principalDiscriminant_pos F)
  have hG : Complex.Gammaℂ s ≠ 0 := by
    rw [Complex.Gammaℂ_def]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_)
      (Complex.Gamma_ne_zero_of_re_pos (by linarith))
    rw [Complex.cpow_ne_zero_iff]
    exact Or.inl (by
      simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hr : 1 ≤ principalComplexPlaces F := principalComplexPlaces_pos F hF
  have hAD : (principalDiscriminant F : ℂ) ^ (-s / 2) *
      (principalDiscriminant F : ℂ) ^ (s / 2) = 1 := by
    rw [← Complex.cpow_add _ _ hD, show -s / 2 + s / 2 = 0 by ring, Complex.cpow_zero]
  have hBC : (Complex.Gammaℂ s)⁻¹ ^ (principalComplexPlaces F - 1) *
      (Complex.Gammaℂ s) ^ principalComplexPlaces F = Complex.Gammaℂ s := by
    obtain ⟨n, hn⟩ : ∃ n, principalComplexPlaces F = n + 1 :=
      ⟨principalComplexPlaces F - 1, (Nat.succ_pred_eq_of_pos hr).symm⟩
    rw [hn, Nat.add_sub_cancel]
    rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hG, one_pow, one_mul]
  have hGQ : Complex.Gammaℂ s * Vendor.originMellinQ h s = mellin h s :=
    Vendor.Gammaℂ_mul_originMellinQ_eq_mellin h hh hcompact s (by linarith)
  have hZ : (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s)) =
      idealCoefficientLSeries (principalCharacter F) s := by
    rw [idealCoefficientLSeries]
    symm
    have hsupp : Function.support (fun I : Ideal (𝓞 F) =>
        if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s)) ⊆
        {I : Ideal (𝓞 F) | I ≠ ⊥} := by
      intro I hI
      by_contra heq
      simp only [Set.mem_setOf_eq, not_not] at heq
      subst I
      simpa [Function.mem_support] using hI
    calc
      (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
          principalCharacter F I.val * (Ideal.absNorm I.val : ℂ) ^ (-s))
          = ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
              (if I.val = ⊥ then 0 else (Ideal.absNorm I.val : ℂ) ^ (-s)) := by
            apply tsum_congr
            intro I
            simp [I.property]
      _ = ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s) :=
            tsum_subtype_eq_of_support_subset hsupp
  rw [principalMellinIntegrand]
  rw [mul_div_assoc, ← data.Lambda_eq_div s hs0 hs1, data.Lambda_dirichlet s hs]
  calc
    (X : ℂ) ^ s * (principalDiscriminant F : ℂ) ^ (-s / 2) *
        (Complex.Gammaℂ s)⁻¹ ^ (principalComplexPlaces F - 1) *
        Vendor.originMellinQ h s *
        ((principalDiscriminant F : ℂ) ^ (s / 2) *
          (Complex.Gammaℂ s) ^ principalComplexPlaces F *
          (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s)))
        = ((X : ℂ) ^ s * Vendor.originMellinQ h s) *
            ((principalDiscriminant F : ℂ) ^ (-s / 2) *
              (principalDiscriminant F : ℂ) ^ (s / 2)) *
            ((Complex.Gammaℂ s)⁻¹ ^ (principalComplexPlaces F - 1) *
              (Complex.Gammaℂ s) ^ principalComplexPlaces F) *
            (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s)) := by
          ring
    _ = ((X : ℂ) ^ s * Vendor.originMellinQ h s) * 1 * Complex.Gammaℂ s *
            (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s)) := by
          rw [hAD, hBC]
    _ = (X : ℂ) ^ s * (Complex.Gammaℂ s * Vendor.originMellinQ h s) *
            (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s)) := by
          ring
    _ = (X : ℂ) ^ s * mellin h s *
            (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s)) := by
          rw [hGQ]
    _ = mellin h s * (X : ℂ) ^ s * idealCoefficientLSeries (principalCharacter F) s := by
          rw [hZ]; ring

end DedekindZetaZeroFree.LargeSieve.PrincipalPoisson

end

end

section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped NumberField Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve

theorem principalPoisson
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hcompact : HasCompactSupport h)
    (X : ℝ) (hX : 0 < X) :
    let T : ℝ → ℂ := fun x => if 0 < x then
      mellinInv 2 (fun s =>
        (principalDiscriminant F : ℂ) ^ (s - 1 / 2) *
        Complex.Gammaℂ s ^ principalComplexPlaces F *
        (Complex.Gammaℂ (1 - s))⁻¹ ^ (principalComplexPlaces F - 1) *
        Vendor.originMellinQ h (1 - s)) x else 0
    Summable (fun I : Ideal (𝓞 F) =>
      ‖if I = ⊥ then (0 : ℂ) else T (X * (Ideal.absNorm I : ℝ))‖) ∧
    Summable (fun I : Ideal (𝓞 F) =>
      if I = ⊥ then (0 : ℂ) else T (X * (Ideal.absNorm I : ℝ))) ∧
    (∑ᶠ I : Ideal (𝓞 F), if I = ⊥ then 0 else h ((Ideal.absNorm I : ℝ) / X)) =
      principalPoleCoefficient F hF /
          ((Real.sqrt (principalDiscriminant F) : ℂ) *
            Complex.Gammaℂ 1 ^ principalComplexPlaces F) *
        (X : ℂ) * Vendor.originMellinH h 1 -
      (if principalComplexPlaces F = 1 then
        principalPoleCoefficient F hF * h 0 / 2 else 0) +
      (X : ℂ) * ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
        T (X * (Ideal.absNorm I : ℝ)) := by
  let data := principalHeckeData F hF
  let B₀ := B (principalDiscriminant F) (principalComplexPlaces F) h
  let T₀ := fieldTransform (principalDiscriminant F) (principalComplexPlaces F) h
  let J := principalMellinIntegrand data (Vendor.originMellinQ h) X
  let P := fun s : ℂ => mellin h s * (X : ℂ) ^ s *
    idealCoefficientLSeries (principalCharacter F) s
  let G := fun s : ℂ => B₀ s * (X : ℂ) ^ (-s) *
    idealCoefficientLSeries (principalCharacter F) s
  have ha0 : principalCharacter F ⊥ = 0 := by simp
  have ha : ∀ I : Ideal (𝓞 F), ‖principalCharacter F I‖ ≤ 1 := by
    intro I
    simp only [principalCharacter_apply]
    split_ifs <;> simp
  have hB : Complex.VerticalIntegrable B₀ (3 / 2) := by
    simpa [Complex.VerticalIntegrable] using
      B_inverse_integrable (principalDiscriminant F) (principalComplexPlaces F) h
        (principalDiscriminant_pos F) (principalComplexPlaces_pos F hF) hh hcompact
        (3 / 2) 1 (by norm_num) (by norm_num)
  have hT : ∀ x : ℝ, 0 < x → T₀ x = mellinInv (3 / 2) B₀ x := by
    intro x hx
    simp only [T₀, fieldTransform, if_pos hx]
    exact (B_mellinInv_eq (principalDiscriminant F) (principalComplexPlaces F) h
      (principalDiscriminant_pos F) (principalComplexPlaces_pos F hF) hh hcompact
      (3 / 2) x (by norm_num) hx).symm
  obtain ⟨hnorm, hsum, hG, hdual⟩ := idealMellin_dual_interchange
    (principalCharacter F) ha0 ha B₀ T₀ (c := 3 / 2) (X := X) (q := 1)
    (by norm_num) hX (by norm_num) hB hT
  simp only [div_one] at hnorm hsum hG hdual
  have hnorm' : Summable (fun I : Ideal (𝓞 F) =>
      ‖if I = ⊥ then (0 : ℂ) else T₀ (X * (Ideal.absNorm I : ℝ))‖) := by
    have hn : Summable ((fun I : Ideal (𝓞 F) =>
        ‖T₀ (X * (Ideal.absNorm I : ℝ))‖) ∘
        (Subtype.val : {I : Ideal (𝓞 F) | I ≠ ⊥} → Ideal (𝓞 F))) :=
      hnorm.congr fun I => by simp [I.property]
    have hi := (summable_subtype_iff_indicator).mp hn
    exact hi.congr fun I => by
      by_cases hI : I = ⊥ <;> simp [Set.indicator_apply, hI]
  have hsum' : Summable (fun I : Ideal (𝓞 F) =>
      if I = ⊥ then (0 : ℂ) else T₀ (X * (Ideal.absNorm I : ℝ))) := by
    have hn : Summable ((fun I : Ideal (𝓞 F) => T₀ (X * (Ideal.absNorm I : ℝ))) ∘
        (Subtype.val : {I : Ideal (𝓞 F) | I ≠ ⊥} → Ideal (𝓞 F))) :=
      hsum.congr fun I => by simp [I.property]
    have hi := (summable_subtype_iff_indicator).mp hn
    exact hi.congr fun I => by
      by_cases hI : I = ⊥ <;> simp [Set.indicator_apply, hI]
  have htsum : (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
      principalCharacter F I.val * T₀ (X * (Ideal.absNorm I.val : ℝ))) =
      ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else T₀ (X * (Ideal.absNorm I : ℝ)) := by
    have hs : Function.support (fun I : Ideal (𝓞 F) =>
        if I = ⊥ then (0 : ℂ) else T₀ (X * (Ideal.absNorm I : ℝ))) ⊆
        {I : Ideal (𝓞 F) | I ≠ ⊥} := by
      intro I hI
      by_contra heq
      simp only [Set.mem_setOf_eq, not_not] at heq
      subst I
      simpa [Function.mem_support] using hI
    calc
      _ = ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
          if I.val = ⊥ then 0 else T₀ (X * (Ideal.absNorm I.val : ℝ)) := by
        apply tsum_congr
        intro I
        simp [I.property]
      _ = _ := tsum_subtype_eq_of_support_subset hs
  have hprimalLine : ∀ t : ℝ, J (2 + t * Complex.I) = P (2 + t * Complex.I) := by
    intro t
    exact PrincipalPoisson.principalMellinIntegrand_eq_primal hF data h hh hcompact X hX
      _ (by norm_num)
  have hdualLine : ∀ t : ℝ,
      J (1 - ((3 / 2 : ℂ) + t * Complex.I)) =
        (X : ℂ) * G ((3 / 2 : ℂ) + t * Complex.I) := by
    intro t
    exact PrincipalPoisson.principalMellinIntegrand_one_sub_eq_dual data h X hX
      _ (by norm_num)
  have hright : Complex.VerticalIntegrable J 2 := by
    exact (idealMellin_verticalIntegrable (principalCharacter F) ha0 ha hh hcompact
      hX (by norm_num : (1 : ℝ) < 2)).congr
      (Filter.Eventually.of_forall fun t => (hprimalLine t).symm)
  have hleft : Complex.VerticalIntegrable J (-1 / 2) := by
    have hint := (hG.const_mul (X : ℂ)).comp_neg
    apply hint.congr
    filter_upwards [] with t
    change (X : ℂ) * G (((3 / 2 : ℝ) : ℂ) + (-t : ℝ) * Complex.I) =
      J ((-1 / 2 : ℝ) + t * Complex.I)
    have heq := hdualLine (-t)
    push_cast at heq ⊢
    rw [← heq]
    congr 1
    ring
  have hsource : (∑ᶠ I : Ideal (𝓞 F), if I = ⊥ then 0 else
      h ((Ideal.absNorm I : ℝ) / X)) = Vendor.verticalIntegral 2 J := by
    have hm := idealMellin_finsum_eq_verticalIntegral (principalCharacter F) ha0 ha
      hh hcompact hX (by norm_num : (1 : ℝ) < 2)
    have hp : Vendor.verticalIntegral 2 P = Vendor.verticalIntegral 2 J := by
      unfold Vendor.verticalIntegral
      congr 1
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall fun t => (hprimalLine t).symm
    have hw : idealMellinWeight (principalCharacter F) h X =
        fun I => if I = ⊥ then 0 else h ((Ideal.absNorm I : ℝ) / X) := by
      funext I
      by_cases hI : I = ⊥ <;> simp [idealMellinWeight, hI]
    rw [hw] at hm
    exact hm.trans hp
  have htarget : Vendor.verticalIntegral (-1 / 2) J =
      (X : ℂ) * ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
        T₀ (X * (Ideal.absNorm I : ℝ)) := by
    have href := Vendor.verticalIntegral_one_sub (3 / 2) J
    have hc : (1 - (3 / 2 : ℝ)) = -1 / 2 := by norm_num
    rw [hc] at href
    rw [← href]
    have heq : Vendor.verticalIntegral (3 / 2) (fun s => J (1 - s)) =
        Vendor.verticalIntegral (3 / 2) (fun s => (X : ℂ) * G s) := by
      unfold Vendor.verticalIntegral
      congr 1
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using hdualLine t
    rw [heq, Vendor.verticalIntegral_const_mul _ _ G hG, hdual, htsum]
  have hshift := PrincipalPoisson.principalMellinIntegrand_contour_shift
    hF data h hh hcompact X hX (-1 / 2) 2
    (by norm_num) (by norm_num) (by norm_num) hleft hright
  have hres : principalMellinResidueOne data (Vendor.originMellinQ h) X +
      principalMellinResidueZero data h =
        principalPoleCoefficient F hF /
          ((Real.sqrt (principalDiscriminant F) : ℂ) *
            Complex.Gammaℂ 1 ^ principalComplexPlaces F) *
          (X : ℂ) * Vendor.originMellinH h 1 -
        (if principalComplexPlaces F = 1 then
          principalPoleCoefficient F hF * h 0 / 2 else 0) := by
    simp only [principalMellinResidueOne, principalMellinResidueZero,
      Vendor.originMellinH, principalPoleCoefficient, data]
    split_ifs <;> ring
  change Summable (fun I : Ideal (𝓞 F) =>
      ‖if I = ⊥ then (0 : ℂ) else T₀ (X * (Ideal.absNorm I : ℝ))‖) ∧
    Summable (fun I : Ideal (𝓞 F) =>
      if I = ⊥ then (0 : ℂ) else T₀ (X * (Ideal.absNorm I : ℝ))) ∧ _
  refine ⟨hnorm', hsum', ?_⟩
  rw [hsource]
  change Vendor.verticalIntegral 2 J = _
  change Vendor.verticalIntegral 2 J =
    (principalPoleCoefficient F hF /
        ((Real.sqrt (principalDiscriminant F) : ℂ) *
          Complex.Gammaℂ 1 ^ principalComplexPlaces F) *
        (X : ℂ) * Vendor.originMellinH h 1 -
      (if principalComplexPlaces F = 1 then
        principalPoleCoefficient F hF * h 0 / 2 else 0)) +
      (X : ℂ) * ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
        T₀ (X * (Ideal.absNorm I : ℝ))
  rw [← hres]
  rw [htarget] at hshift
  exact (sub_eq_iff_eq_add).mp hshift

end DedekindZetaZeroFree.LargeSieve

end

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.Cutoffs.NormalizedCharactersAndMoebiusSums
section






/-
https://github.com/openai/math
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/OAI/NumberTheory/DirichletL/QuadraticSieve/MainTermDifference.lean.
-/

open scoped NumberField Classical BigOperators NNReal

namespace DedekindZetaZeroFree.LargeSieve.Vendor.CutoffDifference.SplitData

noncomputable section

variable {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
  [Subsingleton Rˣ]

def divisors (g : R) : Finset R :=
  if g = 0 then ∅ else (UniqueFactorizationMonoid.factors g).powerset.toFinset.image
    Multiset.prod

def normalizedValue (n : R →* (ℝ≥0)) (χ : R →* ℂ) (b : R) : ℂ :=
  χ b / (Real.sqrt (n b : ℝ) : ℂ)

def cutoff (n : R →* (ℝ≥0)) (K : ℝ) (b : R) : ℤ :=
  if (n b : ℝ) ≤ K then 1 else 0

def moebiusDivisorSum (n : R →* (ℝ≥0)) (χ : R →* ℂ) (g : R) : ℂ :=
  ∑ e ∈ divisors g, (UniqueFactorizationMonoid.moebius e : ℂ) * normalizedValue n χ e

def density (n : R →* (ℝ≥0)) (g : R) : ℝ :=
  ∏ p ∈ (UniqueFactorizationMonoid.factors g).toFinset, (1 - 1 / (n p : ℝ))

def boundaryElements (H : Finset R) (g : R) : Finset R :=
  (H ×ˢ (divisors g ×ˢ divisors g)).image (fun x => x.1 * x.2.1 * x.2.2)

def boundaryCoefficient (n : R →* (ℝ≥0)) (K : ℝ) (H : Finset R) (g b : R) : ℤ :=
  ∑ h ∈ H, ∑ d ∈ divisors g, ∑ e ∈ divisors g,
    if h * d * e = b then
      UniqueFactorizationMonoid.moebius e * (cutoff n K (h * d) - cutoff n K h)
    else 0

theorem normalizedValue_mul (n : R →* ℝ≥0) (χ : R →* ℂ) (a b : R) :
    normalizedValue n χ (a * b) = normalizedValue n χ a * normalizedValue n χ b := by
  simp only [normalizedValue, map_mul, NNReal.coe_mul, Real.sqrt_mul (n a).coe_nonneg,
    Complex.ofReal_mul, div_mul_div_comm]

end
end DedekindZetaZeroFree.LargeSieve.Vendor.CutoffDifference.SplitData

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.SquarefreeDivisorsAndPrimeSubsets
section






open scoped NumberField Classical BigOperators NNReal
namespace DedekindZetaZeroFree.LargeSieve.Vendor.CutoffDifference
open SplitData
noncomputable section
variable {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
  [Subsingleton Rˣ]

private theorem nodup_prod_eq_finset_prod (l : Multiset R) (hl : l.Nodup) :
    l.prod = ∏ x ∈ l.toFinset, x := by
  rw [Finset.prod_multiset_count]
  refine Finset.prod_congr rfl fun x hx => ?_
  rw [Multiset.count_eq_one_of_mem hl (Multiset.mem_toFinset.mp hx), pow_one]

private theorem moebius_finset_prod_prime (S : Finset R) (hS : ∀ p ∈ S, Prime p) :
    UniqueFactorizationMonoid.moebius (∏ p ∈ S, p) = (-1 : ℤ) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hSa : Prime a := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ p ∈ S, Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hrel : IsRelPrime a (∏ p ∈ S, p) := by
      refine hSa.irreducible.isRelPrime_iff_not_dvd.mpr ?_
      rw [Prime.dvd_finsetProd_iff hSa]
      rintro ⟨b, hb, hdvd⟩
      exact ha (by rw [(prime_dvd_prime_iff_eq hSa (hS' b hb)).mp hdvd]; exact hb)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ, hrel.moebius_mul,
      ih hS', hSa.irreducible.moebius_eq]
    ring

theorem squarefree_divisor_dictionary (g : R) (hg0 : g ≠ 0) (hg : Squarefree g) :
    let P := (UniqueFactorizationMonoid.factors g).toFinset
    (∀ p ∈ P, Prime p) ∧
    (∏ p ∈ P, p) = g ∧
    divisors g = P.powerset.image (fun S => ∏ p ∈ S, p) ∧
    Set.InjOn (fun S : Finset R => ∏ p ∈ S, p) (↑P.powerset : Set (Finset R)) ∧
    (∀ S ∈ P.powerset,
      UniqueFactorizationMonoid.moebius (∏ p ∈ S, p) = (-1 : ℤ) ^ S.card) ∧
    (∀ d : R, d ∈ divisors g ↔ d ∣ g) := by
  classical
  have hnd : (UniqueFactorizationMonoid.factors g).Nodup := by
    rw [UniqueFactorizationMonoid.factors_eq_normalizedFactors g]
    exact (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hg0).mp hg
  have hprod : (UniqueFactorizationMonoid.factors g).prod = g :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.factors_prod hg0)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro p hp
    exact UniqueFactorizationMonoid.prime_of_factor p (Multiset.mem_toFinset.mp hp)
  ·
    rw [← nodup_prod_eq_finset_prod (UniqueFactorizationMonoid.factors g) hnd, hprod]
  ·
    rw [divisors, if_neg hg0]
    ext d
    simp only [Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_powerset,
      Finset.mem_powerset]
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨m.toFinset,
        Multiset.toFinset_subset.mpr ((Multiset.le_iff_subset (Multiset.nodup_of_le hm hnd)).mp hm),
        (nodup_prod_eq_finset_prod m (Multiset.nodup_of_le hm hnd)).symm⟩
    · rintro ⟨S, hS, rfl⟩
      refine ⟨S.val, ?_, ?_⟩
      · rw [Multiset.le_iff_subset S.nodup, ← Multiset.toFinset_subset, Finset.val_toFinset]
        exact hS
      · rw [nodup_prod_eq_finset_prod S.val S.nodup, Finset.val_toFinset]
  ·
    intro S hS T hT heq
    simp only [SetLike.mem_coe, Finset.mem_powerset] at hS hT
    have hkey : ∀ p ∈ (UniqueFactorizationMonoid.factors g).toFinset, ∀ U ⊆
        (UniqueFactorizationMonoid.factors g).toFinset,
        (p ∣ ∏ q ∈ U, q ↔ p ∈ U) := by
      intro p hp U hU
      refine ⟨fun hdvd => ?_, fun hmem => Finset.dvd_prod_of_mem _ hmem⟩
      rw [Prime.dvd_finsetProd_iff (UniqueFactorizationMonoid.prime_of_factor p
        (Multiset.mem_toFinset.mp hp))] at hdvd
      obtain ⟨q, hqU, hpq⟩ := hdvd
      rw [(prime_dvd_prime_iff_eq (UniqueFactorizationMonoid.prime_of_factor p
        (Multiset.mem_toFinset.mp hp)) (UniqueFactorizationMonoid.prime_of_factor q
        (Multiset.mem_toFinset.mp (hU hqU)))).mp hpq]
      exact hqU
    have heq' : (∏ q ∈ S, q) = (∏ q ∈ T, q) := heq
    ext p
    by_cases hp : p ∈ (UniqueFactorizationMonoid.factors g).toFinset
    · rw [← hkey p hp S hS, ← hkey p hp T hT, heq']
    · exact iff_of_false (fun h => hp (hS h)) (fun h => hp (hT h))
  ·
    intro S hS
    rw [Finset.mem_powerset] at hS
    exact moebius_finset_prod_prime S fun p hp =>
      UniqueFactorizationMonoid.prime_of_factor p (Multiset.mem_toFinset.mp (hS hp))
  ·
    intro d
    rw [divisors, if_neg hg0, Finset.mem_image]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rw [Multiset.mem_toFinset, Multiset.mem_powerset] at hm
      rw [← hprod]
      obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hm
      rw [ht, Multiset.prod_add]
      exact dvd_mul_right _ _
    · intro hd
      have hd0 : d ≠ 0 := fun h => hg0 (by rw [h] at hd; exact zero_dvd_iff.mp hd)
      refine ⟨UniqueFactorizationMonoid.factors d, ?_, ?_⟩
      · rw [Multiset.mem_toFinset, Multiset.mem_powerset]
        rw [UniqueFactorizationMonoid.factors_eq_normalizedFactors,
          UniqueFactorizationMonoid.factors_eq_normalizedFactors]
        exact (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          hd0 hg0).mp hd
      · exact associated_iff_eq.mp (UniqueFactorizationMonoid.factors_prod hd0)

end
end DedekindZetaZeroFree.LargeSieve.Vendor.CutoffDifference

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.DivisorCutoffCancellation
section






section
open scoped NumberField Classical BigOperators NNReal
namespace DedekindZetaZeroFree.LargeSieve.Vendor.CutoffDifference
open SplitData
noncomputable section
variable {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
  [Subsingleton Rˣ]

private lemma cutoff_eq_zero_iff (n : R →* ℝ≥0) (K : ℝ) (a : R) :
    cutoff n K a = 0 ↔ K < (n a : ℝ) := by
  simp only [cutoff]
  by_cases h : (n a : ℝ) ≤ K
  · rw [if_pos h]; exact iff_of_false (by norm_num) (by linarith)
  · rw [if_neg h]; exact iff_of_true rfl (not_le.mp h)

private lemma cutoff_eq_one_iff (n : R →* ℝ≥0) (K : ℝ) (a : R) :
    cutoff n K a = 1 ↔ (n a : ℝ) ≤ K := by
  simp only [cutoff]
  by_cases h : (n a : ℝ) ≤ K
  · rw [if_pos h]; exact iff_of_true rfl h
  · rw [if_neg h]; exact iff_of_false (by norm_num) h

private lemma zero_le_cutoff (n : R →* ℝ≥0) (K : ℝ) (a : R) : 0 ≤ cutoff n K a := by
  simp only [cutoff]; split <;> norm_num

private lemma cutoff_le_one (n : R →* ℝ≥0) (K : ℝ) (a : R) : cutoff n K a ≤ 1 := by
  simp only [cutoff]; split <;> norm_num

private lemma cutoff_mono (n : R →* ℝ≥0) (K : ℝ) {a b : R}
    (h : (n a : ℝ) ≤ (n b : ℝ)) : cutoff n K b ≤ cutoff n K a := by
  by_cases hb : (n b : ℝ) ≤ K
  · rw [(cutoff_eq_one_iff n K b).mpr hb, (cutoff_eq_one_iff n K a).mpr (le_trans h hb)]
  · have hb0 : cutoff n K b = 0 := (cutoff_eq_zero_iff n K b).mpr (not_le.mp hb)
    rw [hb0]; exact zero_le_cutoff n K a

private lemma mem_divisors_iff {g : R} (hg0 : g ≠ 0) {d : R} :
    d ∈ divisors g ↔ ∃ s ≤ UniqueFactorizationMonoid.factors g, s.prod = d := by
  simp only [divisors, if_neg hg0, Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_powerset]

private lemma one_le_prod_map_of_le_factors (n : R →* ℝ≥0)
    (hn : ∀ p : R, Prime p → 1 < (n p : ℝ))
    {g : R} {s : Multiset R} (hs : s ≤ UniqueFactorizationMonoid.factors g) :
    (1 : ℝ≥0) ≤ (s.map n).prod := by
  apply Multiset.one_le_prod_of_one_le
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
  have hpf : p ∈ UniqueFactorizationMonoid.factors g := Multiset.mem_of_le hs hp
  have hprime : Prime p := UniqueFactorizationMonoid.prime_of_factor p hpf
  have h1 : (1 : ℝ) < (n p : ℝ) := hn p hprime
  exact (NNReal.coe_lt_coe.mp (by simpa using h1)).le

private lemma one_le_n_of_mem_divisors (n : R →* ℝ≥0)
    (hn : ∀ p : R, Prime p → 1 < (n p : ℝ))
    {g d : R} (hg0 : g ≠ 0) (hd : d ∈ divisors g) : (1 : ℝ≥0) ≤ n d := by
  obtain ⟨s, hs, rfl⟩ := (mem_divisors_iff hg0).mp hd
  rw [MonoidHom.map_multiset_prod]
  exact one_le_prod_map_of_le_factors n hn hs

private lemma n_le_n_of_mem_divisors (n : R →* ℝ≥0)
    (hn : ∀ p : R, Prime p → 1 < (n p : ℝ))
    {g d : R} (hg0 : g ≠ 0) (hd : d ∈ divisors g) : n d ≤ n g := by
  obtain ⟨s, hs, rfl⟩ := (mem_divisors_iff hg0).mp hd
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hs
  have hfg : (UniqueFactorizationMonoid.factors g).prod = g := by
    obtain ⟨v, hv⟩ := UniqueFactorizationMonoid.factors_prod hg0
    rw [Subsingleton.elim v 1] at hv
    simpa using hv
  have hng : n g = ((UniqueFactorizationMonoid.factors g).map n).prod := by
    conv_lhs => rw [← hfg]
    rw [MonoidHom.map_multiset_prod]
  have hu_le : u ≤ UniqueFactorizationMonoid.factors g := by
    rw [hu]; exact Multiset.le_add_left u s
  rw [hng, hu, Multiset.map_add, Multiset.prod_add, MonoidHom.map_multiset_prod]
  exact le_mul_of_one_le_right' (one_le_prod_map_of_le_factors n hn hu_le)

theorem nonzero_coefficient_annulus (n : R →* ℝ≥0)
    (hn : ∀ p : R, Prime p → 1 < (n p : ℝ))
    (g : R) (hg0 : g ≠ 0) (K : ℝ) (hK : 0 < K)
    (H : Finset R) (b : R) (hb : boundaryCoefficient n K H g b ≠ 0) :
    K < (n b : ℝ) ∧ (n b : ℝ) ≤ K * (n g : ℝ) ^ 2 := by
  simp only [boundaryCoefficient] at hb
  obtain ⟨h, _hhH, hb1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  obtain ⟨d, hd, hb2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb1
  obtain ⟨e, he, hb3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb2
  have hbe : h * d * e = b := by
    by_contra hne
    exact hb3 (by rw [if_neg hne])
  rw [if_pos hbe] at hb3
  have hcut : cutoff n K (h * d) - cutoff n K h ≠ 0 :=
    fun h0 => hb3 (by rw [h0, mul_zero])
  have hne : cutoff n K (h * d) ≠ cutoff n K h := sub_ne_zero.mp hcut
  have hd1 : (1 : ℝ≥0) ≤ n d := one_le_n_of_mem_divisors n hn hg0 hd
  have he1 : (1 : ℝ≥0) ≤ n e := one_le_n_of_mem_divisors n hn hg0 he
  have hdg : n d ≤ n g := n_le_n_of_mem_divisors n hn hg0 hd
  have heg : n e ≤ n g := n_le_n_of_mem_divisors n hn hg0 he
  have hhle_nn : n h ≤ n (h * d) := by rw [map_mul]; exact le_mul_of_one_le_right' hd1
  have hhle : (n h : ℝ) ≤ (n (h * d) : ℝ) := NNReal.coe_le_coe.mpr hhle_nn
  have hle_cut : cutoff n K (h * d) ≤ cutoff n K h := cutoff_mono n K hhle
  have hlt : cutoff n K (h * d) < cutoff n K h := lt_of_le_of_ne hle_cut hne
  have hcuthd0 : cutoff n K (h * d) = 0 := by
    have h1 : cutoff n K (h * d) < 1 := lt_of_lt_of_le hlt (cutoff_le_one n K h)
    have h2 : 0 ≤ cutoff n K (h * d) := zero_le_cutoff n K (h * d)
    omega
  have hKlt : K < (n (h * d) : ℝ) := (cutoff_eq_zero_iff n K (h * d)).mp hcuthd0
  have hnhK : (n h : ℝ) ≤ K := by
    have hpos : 0 < cutoff n K h := lt_of_le_of_lt (zero_le_cutoff n K (h * d)) hlt
    have hle1 : cutoff n K h ≤ 1 := cutoff_le_one n K h
    have h1 : cutoff n K h = 1 := by omega
    exact (cutoff_eq_one_iff n K h).mp h1
  have hnb_eq : (n b : ℝ) = (n (h * d) : ℝ) * (n e : ℝ) := by
    rw [← hbe, map_mul, NNReal.coe_mul]
  have he1r : (1 : ℝ) ≤ (n e : ℝ) := NNReal.coe_le_coe.mpr he1
  have hnd_pos : 0 < (n (h * d) : ℝ) := lt_trans hK hKlt
  refine ⟨?_, ?_⟩
  · calc K < (n (h * d) : ℝ) := hKlt
      _ = (n (h * d) : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n (h * d) : ℝ) * (n e : ℝ) := mul_le_mul_of_nonneg_left he1r (le_of_lt hnd_pos)
      _ = (n b : ℝ) := hnb_eq.symm
  · have hnb_eq2 : (n b : ℝ) = (n h : ℝ) * (n d : ℝ) * (n e : ℝ) := by
      rw [hnb_eq, map_mul, NNReal.coe_mul]
    rw [hnb_eq2]
    have h0nh : 0 ≤ (n h : ℝ) := (n h).coe_nonneg
    have h0nd : 0 ≤ (n d : ℝ) := (n d).coe_nonneg
    have h0ne : 0 ≤ (n e : ℝ) := (n e).coe_nonneg
    have h0ng : 0 ≤ (n g : ℝ) := (n g).coe_nonneg
    have hd_nn : (n d : ℝ) ≤ (n g : ℝ) := NNReal.coe_le_coe.mpr hdg
    have he_nn : (n e : ℝ) ≤ (n g : ℝ) := NNReal.coe_le_coe.mpr heg
    calc (n h : ℝ) * (n d : ℝ) * (n e : ℝ)
        ≤ K * (n g : ℝ) * (n g : ℝ) := by
          apply mul_le_mul
          · exact mul_le_mul hnhK hd_nn h0nd hK.le
          · exact he_nn
          · exact h0ne
          · exact mul_nonneg hK.le h0ng
      _ = K * (n g : ℝ) ^ 2 := by ring

end
end DedekindZetaZeroFree.LargeSieve.Vendor.CutoffDifference

end

section
open scoped NumberField Classical BigOperators NNReal
namespace DedekindZetaZeroFree.LargeSieve.Vendor.CutoffDifference
open SplitData
noncomputable section
variable {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
  [Subsingleton Rˣ]

private lemma abs_moebius_le_one (a : R) : |UniqueFactorizationMonoid.moebius a| ≤ 1 := by
  rw [UniqueFactorizationMonoid.moebius]
  split_ifs with h
  · rw [abs_neg_one_pow]
  · simp

private lemma abs_cutoff_sub_le_one (n : R →* ℝ≥0) (K : ℝ) (a b : R) :
    |cutoff n K a - cutoff n K b| ≤ 1 := by
  simp only [cutoff]
  split_ifs <;> norm_num

private lemma divisors_ne_zero (g : R) (hg0 : g ≠ 0) {d : R} (hd : d ∈ divisors g) :
    d ≠ 0 := by
  rw [divisors] at hd
  split_ifs at hd with hg
  · simp at hd
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
    rw [Multiset.mem_toFinset, Multiset.mem_powerset] at hm
    have hdvd : m.prod ∣ g :=
      (Multiset.prod_dvd_prod_of_le hm).trans (UniqueFactorizationMonoid.factors_prod hg).dvd
    intro h0
    rw [h0] at hdvd
    exact hg0 (zero_dvd_iff.mp hdvd)

private lemma inner_sum_norm_le_one (n : R →* ℝ≥0) (K : ℝ) (H : Finset R) (g b : R)
    (hg0 : g ≠ 0) {d e : R} (hd : d ∈ divisors g) (he : e ∈ divisors g) :
    ‖((∑ h ∈ H, if h * d * e = b then
        UniqueFactorizationMonoid.moebius e * (cutoff n K (h * d) - cutoff n K h)
      else 0 : ℤ) : ℂ)‖ ≤ 1 := by
  classical
  set F : R → ℤ := fun h => UniqueFactorizationMonoid.moebius e *
    (cutoff n K (h * d) - cutoff n K h) with hF
  set S := H.filter (fun h => h * d * e = b) with hS
  have hcard : S.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro h1 h1S h2 h2S
    rw [hS, Finset.mem_filter] at h1S h2S
    have hde : d * e ≠ 0 := mul_ne_zero (divisors_ne_zero g hg0 hd) (divisors_ne_zero g hg0 he)
    have heq : h1 * (d * e) = h2 * (d * e) := by
      rw [← mul_assoc, ← mul_assoc, h1S.2, h2S.2]
    exact mul_right_cancel₀ hde heq
  have hsum : (∑ h ∈ H, (if h * d * e = b then F h else 0)) = ∑ h ∈ S, F h := by
    rw [hS]
    exact (Finset.sum_filter (fun h => h * d * e = b) F).symm
  rw [hsum]
  have hbound : ∀ h ∈ S, ‖((F h : ℤ) : ℂ)‖ ≤ 1 := by
    intro h _
    rw [Complex.norm_intCast, ← Int.cast_abs]
    have : |F h| ≤ 1 := by
      rw [hF]
      simp only
      rw [abs_mul]
      simpa using mul_le_mul (abs_moebius_le_one e)
        (abs_cutoff_sub_le_one n K (h * d) h) (abs_nonneg _) zero_le_one
    exact_mod_cast this
  calc ‖((∑ h ∈ S, F h : ℤ) : ℂ)‖
      = ‖∑ h ∈ S, ((F h : ℤ) : ℂ)‖ := by push_cast; ring_nf
    _ ≤ ∑ h ∈ S, ‖((F h : ℤ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _h ∈ S, (1 : ℝ) := Finset.sum_le_sum hbound
    _ = (S.card : ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast hcard

theorem boundary_coefficient_card_bound (n : R →* ℝ≥0) (K : ℝ)
    (H : Finset R) (g : R) (hg0 : g ≠ 0) (b : R) :
    ‖(boundaryCoefficient n K H g b : ℂ)‖ ≤ (divisors g).card ^ 2 := by
  classical
  by_cases hg : g = 0
  · subst hg
    simp [boundaryCoefficient, divisors]
  let F : R → R → R → ℤ := fun h d e =>
    if h * d * e = b then UniqueFactorizationMonoid.moebius e *
      (cutoff n K (h * d) - cutoff n K h) else 0
  have hbc : boundaryCoefficient n K H g b
      = ∑ h ∈ H, ∑ d ∈ divisors g, ∑ e ∈ divisors g, F h d e := by
    rw [boundaryCoefficient]
  rw [hbc]
  have hrearr : (∑ h ∈ H, ∑ d ∈ divisors g, ∑ e ∈ divisors g, F h d e)
      = ∑ d ∈ divisors g, ∑ e ∈ divisors g, ∑ h ∈ H, F h d e := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_comm]
  rw [hrearr]
  have hcast : ((∑ d ∈ divisors g, ∑ e ∈ divisors g, ∑ h ∈ H, F h d e : ℤ) : ℂ)
      = ∑ d ∈ divisors g, ∑ e ∈ divisors g, ∑ h ∈ H, ((F h d e : ℤ) : ℂ) := by
    push_cast
    rfl
  rw [hcast]
  have hle : ∀ d ∈ divisors g, ∀ e ∈ divisors g,
      ‖∑ h ∈ H, ((F h d e : ℤ) : ℂ)‖ ≤ 1 := by
    intro d hd e he
    rw [← Int.cast_sum]
    exact inner_sum_norm_le_one n K H g b hg0 hd he
  calc ‖∑ d ∈ divisors g, ∑ e ∈ divisors g, ∑ h ∈ H, ((F h d e : ℤ) : ℂ)‖
      ≤ ∑ d ∈ divisors g, ‖∑ e ∈ divisors g, ∑ h ∈ H, ((F h d e : ℤ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ divisors g, ∑ e ∈ divisors g, ‖∑ h ∈ H, ((F h d e : ℤ) : ℂ)‖ :=
        Finset.sum_le_sum (fun d _ => norm_sum_le _ _)
    _ ≤ ∑ d ∈ divisors g, ∑ e ∈ divisors g, (1 : ℝ) :=
        Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (fun e he => hle d hd e he))
    _ = (divisors g).card ^ 2 := by simp [pow_two]

end
end DedekindZetaZeroFree.LargeSieve.Vendor.CutoffDifference

end

section
open scoped NumberField Classical BigOperators NNReal
namespace DedekindZetaZeroFree.LargeSieve.Vendor.CutoffDifference
open SplitData
noncomputable section
variable {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
  [Subsingleton Rˣ]

theorem collect_cutoff_triple_sum (n : R →* ℝ≥0) (χ : R →* ℂ)
    (K : ℝ) (H : Finset R) (g : R) :
    (∑ h ∈ H, ∑ d ∈ divisors g, ∑ e ∈ divisors g,
      (UniqueFactorizationMonoid.moebius e : ℂ) * normalizedValue n χ (h * d * e) *
        ((cutoff n K (h * d) - cutoff n K h : ℤ) : ℂ)) =
    ∑ b ∈ boundaryElements H g,
      (boundaryCoefficient n K H g b : ℂ) * normalizedValue n χ b := by
  classical

  let F : R × (R × R) → ℂ := fun x =>
    (UniqueFactorizationMonoid.moebius x.2.2 : ℂ) * normalizedValue n χ (x.1 * x.2.1 * x.2.2) *
      ((cutoff n K (x.1 * x.2.1) - cutoff n K x.1 : ℤ) : ℂ)

  have hmain : (∑ h ∈ H, ∑ d ∈ divisors g, ∑ e ∈ divisors g,
      (UniqueFactorizationMonoid.moebius e : ℂ) * normalizedValue n χ (h * d * e) *
        ((cutoff n K (h * d) - cutoff n K h : ℤ) : ℂ))
      = ∑ x ∈ H ×ˢ (divisors g ×ˢ divisors g), F x := by
    refine Eq.trans ?_ (Finset.sum_product (s := H) (t := divisors g ×ˢ divisors g) (f := F)).symm
    refine Finset.sum_congr rfl fun h _ => ?_
    exact (Finset.sum_product (s := divisors g) (t := divisors g) (f := fun y => F (h, y))).symm

  have hfiber : ∀ b : R,
      (∑ x ∈ (H ×ˢ (divisors g ×ˢ divisors g)).filter
        (fun x => x.1 * x.2.1 * x.2.2 = b), F x)
      = (boundaryCoefficient n K H g b : ℂ) * normalizedValue n χ b := by
    intro b
    rw [Finset.sum_filter]
    rw [show (∑ x ∈ H ×ˢ (divisors g ×ˢ divisors g),
          (if x.1 * x.2.1 * x.2.2 = b then F x else 0))
        = ∑ h ∈ H, ∑ d ∈ divisors g, ∑ e ∈ divisors g,
            (if h * d * e = b then F (h, (d, e)) else 0) from by
      refine Eq.trans (Finset.sum_product (s := H) (t := divisors g ×ˢ divisors g)
        (f := fun x => if x.1 * x.2.1 * x.2.2 = b then F x else 0)) ?_
      refine Finset.sum_congr rfl fun h _ => ?_
      exact Finset.sum_product (s := divisors g) (t := divisors g)
        (f := fun y => if h * y.1 * y.2 = b then F (h, y) else 0)]
    have hcoeff : (boundaryCoefficient n K H g b : ℂ) * normalizedValue n χ b
        = ∑ h ∈ H, ∑ d ∈ divisors g, ∑ e ∈ divisors g,
            (if h * d * e = b then
              ((UniqueFactorizationMonoid.moebius e * (cutoff n K (h * d) - cutoff n K h) : ℤ) : ℂ) *
                normalizedValue n χ b
             else 0) := by
      simp only [boundaryCoefficient]
      push_cast
      simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [hcoeff]
    refine Finset.sum_congr rfl fun h _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hb : h * d * e = b
    · rw [if_pos hb, if_pos hb]
      show (UniqueFactorizationMonoid.moebius e : ℂ) * normalizedValue n χ (h * d * e) *
          ((cutoff n K (h * d) - cutoff n K h : ℤ) : ℂ)
        = ((UniqueFactorizationMonoid.moebius e * (cutoff n K (h * d) - cutoff n K h) : ℤ) : ℂ) *
          normalizedValue n χ b
      rw [hb, Int.cast_mul]
      ring
    · rw [if_neg hb, if_neg hb]

  have hRHS : (∑ b ∈ boundaryElements H g,
        (boundaryCoefficient n K H g b : ℂ) * normalizedValue n χ b)
      = ∑ x ∈ H ×ˢ (divisors g ×ˢ divisors g), F x := by
    show (∑ b ∈ (H ×ˢ (divisors g ×ˢ divisors g)).image
        (fun x => x.1 * x.2.1 * x.2.2),
        (boundaryCoefficient n K H g b : ℂ) * normalizedValue n χ b) = _
    rw [Finset.sum_congr rfl (fun b _ => (hfiber b).symm)]
    rw [Finset.sum_fiberwise_eq_sum_filter
      (s := H ×ˢ (divisors g ×ˢ divisors g))
      (t := (H ×ˢ (divisors g ×ˢ divisors g)).image (fun x => x.1 * x.2.1 * x.2.2))
      (g := fun x => x.1 * x.2.1 * x.2.2) (f := F)]
    rw [Finset.filter_true_of_mem (fun x hx => Finset.mem_image_of_mem _ hx)]
  exact hmain.trans hRHS.symm

end
end DedekindZetaZeroFree.LargeSieve.Vendor.CutoffDifference

end

section
open scoped NumberField Classical BigOperators NNReal
namespace DedekindZetaZeroFree.LargeSieve.Vendor.CutoffDifference
open SplitData
noncomputable section
variable {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
  [Subsingleton Rˣ]

private lemma nv_prod (n : R →* ℝ≥0) (χ : R →* ℂ) (S : Finset R) :
    normalizedValue n χ (∏ p ∈ S, p) = ∏ p ∈ S, normalizedValue n χ p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [normalizedValue]
  | insert a S ha ih =>
      rw [Finset.prod_insert ha, normalizedValue_mul, ih, Finset.prod_insert ha]

private lemma prod_one_sub (f : R → ℂ) (P : Finset R) :
    ∏ p ∈ P, (1 - f p) = ∑ S ∈ P.powerset, (-1:ℂ)^S.card * ∏ p ∈ S, f p := by
  rw [show (∏ p ∈ P, (1 - f p)) = ∏ p ∈ P, (1 + (- f p)) by
    apply Finset.prod_congr rfl
    intro p hp
    ring]
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.prod_neg]

theorem local_density_euler (n : R →* ℝ≥0) (χ : R →* ℂ)
    (hn : ∀ p : R, Prime p → 1 < (n p : ℝ))
    (g : R) (hg0 : g ≠ 0) (hg : Squarefree g)
    (hχ : ∀ p : R, Prime p → p ∣ g → χ p ^ 2 = 1) :
    (∑ d ∈ divisors g, normalizedValue n χ d) * moebiusDivisorSum n χ g =
      (density n g : ℂ) := by
  classical
  obtain ⟨hPrime, hprod, hdiv, hinj, hmu, _hmem⟩ :=
    squarefree_divisor_dictionary g hg0 hg
  set P : Finset R := (UniqueFactorizationMonoid.factors g).toFinset with hP
  have hdiv' : divisors g = P.powerset.image (fun S : Finset R => ∏ p ∈ S, p) := hdiv

  have hsum1 : (∑ d ∈ divisors g, normalizedValue n χ d) =
      ∏ p ∈ P, (1 + normalizedValue n χ p) := by
    rw [hdiv', Finset.sum_image hinj]
    rw [Finset.prod_one_add P (f := fun p => normalizedValue n χ p)]
    apply Finset.sum_congr rfl
    intro p hp
    rw [nv_prod]

  have hsum2 : moebiusDivisorSum n χ g = ∏ p ∈ P, (1 - normalizedValue n χ p) := by
    unfold moebiusDivisorSum
    rw [hdiv', Finset.sum_image hinj]
    rw [prod_one_sub (fun p => normalizedValue n χ p) P]
    apply Finset.sum_congr rfl
    intro S hS
    rw [hmu S hS, nv_prod]
    push_cast
    ring
  rw [hsum1, hsum2, ← Finset.prod_mul_distrib]

  have hfac : ∀ p ∈ P, (1 + normalizedValue n χ p) * (1 - normalizedValue n χ p)
      = 1 - 1/(((n p : ℝ) : ℂ)) := by
    intro p hp
    have hpP : Prime p := hPrime p hp
    have hpg : p ∣ g := hprod ▸ Finset.dvd_prod_of_mem (fun q : R => q) hp
    have hchi : χ p ^ 2 = 1 := hχ p hpP hpg
    have hnpos : (0:ℝ) < (n p : ℝ) := lt_trans zero_lt_one (hn p hpP)
    have hs : (((Real.sqrt (n p : ℝ) : ℝ)) : ℂ)^2 = ((n p : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hnpos)]
    have hxx : (normalizedValue n χ p)^2 = 1/(((n p : ℝ) : ℂ)) := by
      unfold normalizedValue
      rw [div_pow, hs, hchi]
    rw [show (1 + normalizedValue n χ p) * (1 - normalizedValue n χ p)
        = 1 - (normalizedValue n χ p)^2 by ring, hxx]
  rw [Finset.prod_congr rfl hfac, density, ← hP]
  push_cast
  ring

end
end DedekindZetaZeroFree.LargeSieve.Vendor.CutoffDifference

end

section
open scoped NumberField Classical BigOperators NNReal
namespace DedekindZetaZeroFree.LargeSieve.Vendor.CutoffDifference
open SplitData
noncomputable section
variable {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
  [Subsingleton Rˣ]

private lemma dvd_of_mem_divisors {g d : R} (hg0 : g ≠ 0) (hd : d ∈ divisors g) :
    d ∣ g := by
  rw [SplitData.divisors, if_neg hg0] at hd
  simp only [Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_powerset] at hd
  obtain ⟨s, hs, rfl⟩ := hd
  have hprod : (UniqueFactorizationMonoid.factors g).prod = g :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.factors_prod hg0)
  exact hprod ▸ Multiset.prod_dvd_prod_of_le hs

private lemma squarefree_prod_of_nodup_prime [Nontrivial R] {m : Multiset R}
    (hprime : ∀ p ∈ m, Prime p) (hnd : m.Nodup) : Squarefree m.prod := by
  rw [UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
      (m.prod_ne_zero_of_prime hprime),
    UniqueFactorizationMonoid.normalizedFactors_prod_of_prime hprime]
  exact hnd

theorem divisor_pair_squarefree_times_square (g : R) (hg0 : g ≠ 0)
    (hg : Squarefree g) (h : R) (hh : Squarefree h) (hhg : IsRelPrime h g)
    (d e : R) (hd : d ∈ divisors g) (he : e ∈ divisors g) :
    ∃ a t : R, Squarefree a ∧ t ∣ g ∧ h * d * e = a * t ^ 2 := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  ·
    exact ⟨0, 0, (fun x _ => (Subsingleton.elim x 1) ▸ isUnit_one),
      (Subsingleton.elim 0 g) ▸ dvd_zero 0, Subsingleton.elim _ _⟩
  · haveI := hnt
    have hdvd : d ∣ g := dvd_of_mem_divisors hg0 hd
    have hevd : e ∣ g := dvd_of_mem_divisors hg0 he
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hg0 hdvd
    have he0 : e ≠ 0 := ne_zero_of_dvd_ne_zero hg0 hevd

    set m := UniqueFactorizationMonoid.normalizedFactors d with hmdef
    set n := UniqueFactorizationMonoid.normalizedFactors e with hndef
    set P := UniqueFactorizationMonoid.normalizedFactors g with hPdef
    have hm : m.prod = d :=
      associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hd0)
    have hn : n.prod = e :=
      associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors he0)
    have hP : P.prod = g :=
      associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hg0)
    have hPnodup : P.Nodup :=
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hg0).mp hg
    have hmP : m ≤ P :=
      (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hd0 hg0).mp hdvd
    have hnP : n ≤ P :=
      (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors he0 hg0).mp hevd
    have hprimeP : ∀ p ∈ P, Prime p := fun p hp =>
      UniqueFactorizationMonoid.prime_of_normalized_factor p hp
    have hXle : (m ∪ n) - (m ∩ n) ≤ P :=
      le_trans (Multiset.sub_le_self _ _) (Multiset.union_le hmP hnP)

    refine ⟨h * ((m ∪ n) - (m ∩ n)).prod, (m ∩ n).prod, ?_, ?_, ?_⟩
    · have hXnodup : ((m ∪ n) - (m ∩ n)).Nodup := Multiset.nodup_of_le hXle hPnodup
      have hXprime : ∀ p ∈ (m ∪ n) - (m ∩ n), Prime p := fun p hp =>
        hprimeP p (Multiset.mem_of_le hXle hp)
      have hXsq : Squarefree ((m ∪ n) - (m ∩ n)).prod :=
        squarefree_prod_of_nodup_prime hXprime hXnodup
      have hXg : ((m ∪ n) - (m ∩ n)).prod ∣ g :=
        hP ▸ Multiset.prod_dvd_prod_of_le hXle
      exact squarefree_mul_iff.mpr ⟨hhg.of_dvd_right hXg, hh, hXsq⟩
    · exact hP ▸ Multiset.prod_dvd_prod_of_le (le_trans Multiset.inter_le_left hmP)
    · have hle : m ∩ n ≤ m ∪ n :=
        le_trans Multiset.inter_le_left Multiset.le_union_left
      have hinter : (m ∪ n) ∩ (m ∩ n) = m ∩ n :=
        le_antisymm Multiset.inter_le_right (Multiset.le_inter hle le_rfl)
      have h2 : (m ∪ n).prod = ((m ∪ n) - (m ∩ n)).prod * (m ∩ n).prod := by
        conv_lhs => rw [← Multiset.sub_add_inter (m ∪ n) (m ∩ n), hinter]
        rw [Multiset.prod_add]
      have h1 : m.prod * n.prod = ((m ∪ n) - (m ∩ n)).prod * (m ∩ n).prod ^ 2 := by
        rw [← Multiset.prod_add, ← Multiset.union_add_inter m n, Multiset.prod_add, h2,
          pow_two]
        ac_rfl
      have key : h * d * e = h * (m.prod * n.prod) := by
        rw [← hm, ← hn]
        ac_rfl
      rw [key, h1]
      ac_rfl

end
end DedekindZetaZeroFree.LargeSieve.Vendor.CutoffDifference

end

section

open scoped NumberField Classical BigOperators NNReal
namespace DedekindZetaZeroFree.LargeSieve.Vendor.CutoffDifference
noncomputable section
variable {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
  [Subsingleton Rˣ]

def divisors (g : R) : Finset R :=
  if g = 0 then ∅ else (UniqueFactorizationMonoid.factors g).powerset.toFinset.image
    Multiset.prod

def normalizedValue (n : R →* (ℝ≥0)) (χ : R →* ℂ) (b : R) : ℂ :=
  χ b / (Real.sqrt (n b : ℝ) : ℂ)

def cutoff (n : R →* (ℝ≥0)) (K : ℝ) (b : R) : ℤ :=
  if (n b : ℝ) ≤ K then 1 else 0

def divisorCutoffSum (n : R →* (ℝ≥0)) (χ : R →* ℂ) (K : ℝ)
    (H : Finset R) (g : R) : ℂ :=
  ∑ h ∈ H, ∑ d ∈ divisors g,
    normalizedValue n χ (h * d) * (cutoff n K (h * d) : ℂ)

def baseCutoffSum (n : R →* (ℝ≥0)) (χ : R →* ℂ) (K : ℝ)
    (H : Finset R) : ℂ :=
  ∑ h ∈ H, normalizedValue n χ h * (cutoff n K h : ℂ)

def moebiusDivisorSum (n : R →* (ℝ≥0)) (χ : R →* ℂ) (g : R) : ℂ :=
  ∑ e ∈ divisors g, (UniqueFactorizationMonoid.moebius e : ℂ) * normalizedValue n χ e

def density (n : R →* (ℝ≥0)) (g : R) : ℝ :=
  ∏ p ∈ (UniqueFactorizationMonoid.factors g).toFinset, (1 - 1 / (n p : ℝ))

def boundaryElements (H : Finset R) (g : R) : Finset R :=
  (H ×ˢ (divisors g ×ˢ divisors g)).image (fun x => x.1 * x.2.1 * x.2.2)

def boundaryCoefficient (n : R →* (ℝ≥0)) (K : ℝ) (H : Finset R) (g b : R) : ℤ :=
  ∑ h ∈ H, ∑ d ∈ divisors g, ∑ e ∈ divisors g,
    if h * d * e = b then
      UniqueFactorizationMonoid.moebius e * (cutoff n K (h * d) - cutoff n K h)
    else 0

private theorem normalizedValue_mul (n : R →* ℝ≥0) (χ : R →* ℂ) (a b : R) :
    normalizedValue n χ (a * b) = normalizedValue n χ a * normalizedValue n χ b :=
  SplitData.normalizedValue_mul n χ a b

theorem main_terms_difference (n : R →* (ℝ≥0)) (χ : R →* ℂ)
    (hn : ∀ p : R, Prime p → 1 < (n p : ℝ))
    (g : R) (hg0 : g ≠ 0) (hg : Squarefree g)
    (hχ : ∀ p : R, Prime p → p ∣ g → χ p ^ 2 = 1)
    (K : ℝ) (hK : 0 < K) (H : Finset R)
    (hH : ∀ h ∈ H, Squarefree h ∧ IsRelPrime h g) :
    divisorCutoffSum n χ K H g * moebiusDivisorSum n χ g -
      baseCutoffSum n χ K H * (density n g : ℂ) =
    ∑ h ∈ H, ∑ d ∈ divisors g, ∑ e ∈ divisors g,
      (UniqueFactorizationMonoid.moebius e : ℂ) * normalizedValue n χ (h * d * e) *
        ((cutoff n K (h * d) - cutoff n K h : ℤ) : ℂ) := by
  have hfirst : divisorCutoffSum n χ K H g * moebiusDivisorSum n χ g =
      ∑ h ∈ H, ∑ d ∈ divisors g, ∑ e ∈ divisors g,
        (UniqueFactorizationMonoid.moebius e : ℂ) * normalizedValue n χ (h * d * e) *
          (cutoff n K (h * d) : ℂ) := by
    simp only [divisorCutoffSum, moebiusDivisorSum, Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    simp only [normalizedValue_mul]
    ring
  have hsecond : baseCutoffSum n χ K H * (density n g : ℂ) =
      ∑ h ∈ H, ∑ d ∈ divisors g, ∑ e ∈ divisors g,
        (UniqueFactorizationMonoid.moebius e : ℂ) * normalizedValue n χ (h * d * e) *
          (cutoff n K h : ℂ) := by
    have heuler : (∑ d ∈ divisors g, normalizedValue n χ d) * moebiusDivisorSum n χ g =
        (density n g : ℂ) := local_density_euler n χ hn g hg0 hg hχ
    rw [← heuler]
    simp only [baseCutoffSum, moebiusDivisorSum, Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    simp only [normalizedValue_mul]
    ring
  rw [hfirst, hsecond]
  simp only [← Finset.sum_sub_distrib, Int.cast_sub, mul_sub]

theorem main_terms_difference_collected (n : R →* (ℝ≥0)) (χ : R →* ℂ)
    (hn : ∀ p : R, Prime p → 1 < (n p : ℝ))
    (g : R) (hg0 : g ≠ 0) (hg : Squarefree g)
    (hχ : ∀ p : R, Prime p → p ∣ g → χ p ^ 2 = 1)
    (K : ℝ) (hK : 0 < K) (H : Finset R)
    (hH : ∀ h ∈ H, Squarefree h ∧ IsRelPrime h g) :
    divisorCutoffSum n χ K H g * moebiusDivisorSum n χ g -
      baseCutoffSum n χ K H * (density n g : ℂ) =
    ∑ b ∈ boundaryElements H g,
      (boundaryCoefficient n K H g b : ℂ) * normalizedValue n χ b := by
  rw [main_terms_difference n χ hn g hg0 hg hχ K hK H hH]
  exact collect_cutoff_triple_sum n χ K H g

theorem boundary_coefficient_properties (n : R →* (ℝ≥0))
    (hn : ∀ p : R, Prime p → 1 < (n p : ℝ))
    (g : R) (hg0 : g ≠ 0) (hg : Squarefree g)
    (K : ℝ) (hK : 0 < K) (H : Finset R)
    (hH : ∀ h ∈ H, Squarefree h ∧ IsRelPrime h g) (b : R) :
    (boundaryCoefficient n K H g b ≠ 0 →
      K < (n b : ℝ) ∧ (n b : ℝ) ≤ K * (n g : ℝ) ^ 2 ∧
        ∃ a t : R, Squarefree a ∧ t ∣ g ∧ b = a * t ^ 2) ∧
    ‖(boundaryCoefficient n K H g b : ℂ)‖ ≤ (divisors g).card ^ 2 := by
  refine ⟨?_, boundary_coefficient_card_bound n K H g hg0 b⟩
  intro hb
  obtain ⟨hlower, hupper⟩ := nonzero_coefficient_annulus n hn g hg0 K hK H b hb
  refine ⟨hlower, hupper, ?_⟩
  have hex : ∃ h ∈ H, ∃ d ∈ divisors g, ∃ e ∈ divisors g, h * d * e = b := by
    by_contra hnone
    apply hb
    unfold boundaryCoefficient
    apply Finset.sum_eq_zero
    intro h hh
    apply Finset.sum_eq_zero
    intro d hd
    apply Finset.sum_eq_zero
    intro e he
    exact if_neg (fun heq => hnone ⟨h, hh, d, hd, e, he, heq⟩)
  obtain ⟨h, hh, d, hd, e, he, rfl⟩ := hex
  exact divisor_pair_squarefree_times_square g hg0 hg h (hH h hh).1 (hH h hh).2
    d e hd he

end
end DedekindZetaZeroFree.LargeSieve.Vendor.CutoffDifference

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.MoebiusCoprimality
section







noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.PoissonCoprimeExact

open UniqueFactorizationMonoid

private lemma sum_mu {F : Type*} [Field F] [NumberField F]
    (a : Ideal (𝓞 F)) (ha : a ≠ ⊥) :
    (∑ d ∈ idealDivisors a, (moebius d : ℂ)) = if a = ⊤ then 1 else 0 := by
  let r := UniqueFactorizationMonoid.radical a
  have hr : r ≠ ⊥ := radical_ne_zero
  obtain ⟨hp, hprod, hd, hi, hmu, hmem⟩ :=
    DedekindZetaZeroFree.LargeSieve.Vendor.CutoffDifference.squarefree_divisor_dictionary r hr squarefree_radical
  have heq : idealDivisors r = DedekindZetaZeroFree.LargeSieve.Vendor.CutoffDifference.SplitData.divisors r := by
    ext d
    rw [mem_idealDivisors hr, hmem]
  have hsub : idealDivisors r ⊆ idealDivisors a := by
    intro d hd
    exact (mem_idealDivisors ha).mpr (((mem_idealDivisors hr).mp hd).trans radical_dvd_self)
  have hz : ∀ d ∈ idealDivisors a, d ∉ idealDivisors r → (moebius d : ℂ) = 0 := by
    intro d hd hdr
    have hns : ¬ Squarefree d := by
      intro hs
      apply hdr
      exact (mem_idealDivisors hr).mpr ((dvd_radical_iff hs.isRadical ha).mpr
        ((mem_idealDivisors ha).mp hd))
    simp [moebius_of_not_squarefree hns]
  rw [← Finset.sum_subset hsub hz, heq, hd]
  trans ∑ S ∈ (factors r).toFinset.powerset, (moebius (∏ p ∈ S, p) : ℂ)
  · exact Finset.sum_image hi
  have he : (∑ S ∈ (factors r).toFinset.powerset, (moebius (∏ p ∈ S, p) : ℂ)) =
      ∑ S ∈ (factors r).toFinset.powerset, (-1 : ℂ) ^ S.card := by
    apply Finset.sum_congr rfl
    intro S hS
    rw [hmu S hS]
    push_cast
    rfl
  rw [he]
  have heprod : (∑ S ∈ (factors r).toFinset.powerset, (-1 : ℂ) ^ S.card) =
      ∏ p ∈ (factors r).toFinset, (1 + (-1 : ℂ)) := by
    rw [Finset.prod_one_add]
    simp
  rw [heprod]
  have hP : (factors r).toFinset = ∅ ↔ a = ⊤ := by
    constructor
    · intro h
      have hr1 : r = 1 := hprod.symm.trans
        ((congrArg (fun S : Finset (Ideal (𝓞 F)) => ∏ p ∈ S, p) h).trans (by simp))
      exact Ideal.isUnit_iff.mp ((radical_eq_one_iff.mp hr1).resolve_left ha)
    · intro h
      subst a
      have hr1 : r = 1 := radical_of_isUnit (Ideal.isUnit_iff.mpr rfl)
      rw [hr1]
      simp only [factors_one, Multiset.toFinset_zero]
  by_cases h : a = ⊤
  · rw [hP.mpr h, Finset.prod_empty, if_pos h]
  · have hne : (factors r).toFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (fun he => h (hP.mp he))
    rw [if_neg h]
    simp only [add_neg_cancel]
    obtain ⟨p, hp⟩ := hne
    exact Finset.prod_eq_zero hp rfl
private lemma indicator {F : Type*} [Field F] [NumberField F]
    (m I : Ideal (𝓞 F)) (hm : m ≠ ⊥) (hI : I ≠ ⊥) :
    (∑ d ∈ idealDivisors m, if d ∣ I then (moebius d : ℂ) else 0) =
      if I ⊔ m = ⊤ then 1 else 0 := by
  have hsup : I ⊔ m ≠ ⊥ := fun h => hm (le_bot_iff.mp (h ▸ le_sup_right))
  have heq : (idealDivisors m).filter (fun d => d ∣ I) = idealDivisors (I ⊔ m) := by
    ext d
    simp only [Finset.mem_filter, mem_idealDivisors hm, mem_idealDivisors hsup,
      Ideal.dvd_iff_le, sup_le_iff]
    exact and_comm
  rw [← Finset.sum_filter, heq, sum_mu _ hsup]

theorem coprimeFinsum_eq_moebiusMultiples
    {F : Type*} [Field F] [NumberField F]
    (g : Ideal (𝓞 F) → ℂ)
    (hg : Function.HasFiniteSupport (fun I => if I = ⊥ then 0 else g I))
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) :
    (∑ᶠ I : Ideal (𝓞 F), if I ≠ ⊥ ∧ I ⊔ m = ⊤ then g I else 0) =
      ∑ d ∈ idealDivisors m, (UniqueFactorizationMonoid.moebius d : ℂ) *
        (∑ᶠ I : Ideal (𝓞 F), if I ≠ ⊥ ∧ d ∣ I then g I else 0) := by
  have hg' : (Function.support (fun I => if I = ⊥ then 0 else g I)).Finite := hg
  let S := hg'.toFinset
  have hs (p : Ideal (𝓞 F) → Prop) [DecidablePred p] :
      Function.support (fun I => if I ≠ ⊥ ∧ p I then g I else 0) ⊆ (S : Set (Ideal (𝓞 F))) := by
    intro I h
    have hn : I ≠ ⊥ ∧ p I := by
      by_contra hn
      simp [Function.mem_support, hn] at h
    have hgI : g I ≠ 0 := by simpa only [Function.mem_support, if_pos hn] using h
    change I ∈ hg'.toFinset
    rw [Set.Finite.mem_toFinset]
    simp [Function.mem_support, hn.1, hgI]
  rw [finsum_eq_finsetSum_of_support_subset _ (hs (fun I => I ⊔ m = ⊤))]
  simp_rw [finsum_eq_finsetSum_of_support_subset _ (hs (fun I => _ ∣ I))]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I hIS
  by_cases hI : I = ⊥
  · simp [hI]
  · have hid := indicator m I hm hI
    have he : (∑ d ∈ idealDivisors m, (moebius d : ℂ) *
        (if I ≠ ⊥ ∧ d ∣ I then g I else 0)) =
        (∑ d ∈ idealDivisors m, if d ∣ I then (moebius d : ℂ) else 0) * g I := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hdI : d ∣ I <;> simp [hI, hdI]
    rw [he, hid]
    by_cases hc : I ⊔ m = ⊤ <;> simp [hI, hc]

end DedekindZetaZeroFree.LargeSieve.PoissonCoprimeExact

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.SquareTransformCoprimeSummationAndResidues
section









section

noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.SquarePoisson

private lemma mobius_indicator {F : Type*} [Field F] [NumberField F] (m I : Ideal (𝓞 F)) (hm : m ≠ ⊥) (hI : I ≠ ⊥) :
    (∑ d ∈ idealDivisors m, if d ∣ I then (UniqueFactorizationMonoid.moebius d : ℂ) else 0) =
      if I ⊔ m = ⊤ then 1 else 0 := by
  let f : Ideal (𝓞 F) → ℂ := fun J => if J = I then 1 else 0
  have hg : Function.HasFiniteSupport (fun J : Ideal (𝓞 F) => if J = ⊥ then (0 : ℂ) else f J) := by
    apply (Set.finite_singleton I).subset
    intro J hJ
    have hJI : J = I := by
      by_contra h
      have : f J = 0 := by simp [f, h]
      simp [Function.mem_support, this] at hJ
    exact hJI
  have h := DedekindZetaZeroFree.LargeSieve.PoissonCoprimeExact.coprimeFinsum_eq_moebiusMultiples f hg m hm
  have hc : (∑ᶠ J : Ideal (𝓞 F), if J ≠ ⊥ ∧ J ⊔ m = ⊤ then f J else 0) =
      if I ⊔ m = ⊤ then 1 else 0 := by
    rw [finsum_eq_single (fun J : Ideal (𝓞 F) => if J ≠ ⊥ ∧ J ⊔ m = ⊤ then f J else 0) I (by intro J hJ; simp [f, hJ])]
    simp [f, hI]
  have hd (d : Ideal (𝓞 F)) :
      (∑ᶠ J : Ideal (𝓞 F), if J ≠ ⊥ ∧ d ∣ J then f J else 0) =
      if d ∣ I then 1 else 0 := by
    rw [finsum_eq_single (fun J : Ideal (𝓞 F) => if J ≠ ⊥ ∧ d ∣ J then f J else 0) I (by intro J hJ; simp [f, hJ])]
    simp [f, hI]
  rw [hc] at h
  simp_rw [hd] at h
  simpa [mul_ite] using h.symm

private lemma multiples_tsum {F : Type} [Field F] [NumberField F]
    (g : ℝ → ℂ) (X : ℝ) (hX : 0 < X) (d : Ideal (𝓞 F)) (hd : d ≠ ⊥) :
    (∑' I : Ideal (𝓞 F), if I ≠ ⊥ ∧ d ∣ I then
      g ((Ideal.absNorm I : ℝ) / X) else 0) =
    ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
      g ((Ideal.absNorm I : ℝ) / (X / (Ideal.absNorm d : ℝ))) := by
  let f : Ideal (𝓞 F) → ℂ := fun I => if I ≠ ⊥ ∧ d ∣ I then
      g ((Ideal.absNorm I : ℝ) / X) else 0
  have hi : Function.Injective (fun J : Ideal (𝓞 F) => d * J) :=
    fun J K h => mul_left_cancel₀ hd h
  have hs : Function.support f ⊆ Set.range (fun J => d * J) := by
    intro I hI
    have h : I ≠ ⊥ ∧ d ∣ I := by
      by_contra h
      simp [Function.mem_support, f, h] at hI
    obtain ⟨J, hJ⟩ := h.2
    exact ⟨J, hJ.symm⟩
  change (∑' I, f I) = _
  rw [← hi.tsum_eq hs]
  apply tsum_congr
  intro J
  by_cases hJ : J = ⊥
  · simp [f, hJ]
  · have hdN : (Ideal.absNorm d : ℝ) ≠ 0 := by
      exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr hd)
    have hmul : d * J ≠ ⊥ := mul_ne_zero hd hJ
    change (if d * J ≠ ⊥ ∧ d ∣ d * J then _ else 0) = _
    rw [if_pos ⟨hmul, dvd_mul_right d J⟩, if_neg hJ]
    congr 1
    rw [map_mul, Nat.cast_mul]
    field_simp

theorem finite_mobius_poisson
    (F : Type) [Field F] [NumberField F]
    (g k : ℝ → ℂ) (A R : ℂ)
    (hsum : ∀ (Y : ℝ), 0 < Y → Summable (fun I : Ideal (𝓞 F) =>
      if I = ⊥ then (0 : ℝ) else ‖g ((Ideal.absNorm I : ℝ) / Y)‖))
    (hprincipal : ∀ (Y : ℝ), 0 < Y →
      (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
        g ((Ideal.absNorm I : ℝ) / Y)) =
      A * (Y : ℂ) + R +
        (Y : ℂ) * ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
          k (Y * (Ideal.absNorm I : ℝ)))
    (X : ℝ) (hX : 0 < X) (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) :
    ((∑' I : Ideal (𝓞 F), if I ≠ ⊥ ∧ I ⊔ m = ⊤ then
      g ((Ideal.absNorm I : ℝ) / X) else 0) =
      A * (X : ℂ) *
        (∑ d ∈ idealDivisors m,
          (UniqueFactorizationMonoid.moebius d : ℂ) / (Ideal.absNorm d : ℂ)) +
      R * (∑ d ∈ idealDivisors m, (UniqueFactorizationMonoid.moebius d : ℂ)) +
      ∑ d ∈ idealDivisors m, (UniqueFactorizationMonoid.moebius d : ℂ) *
        ((X : ℂ) / (Ideal.absNorm d : ℂ)) *
        ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
          k (X * (Ideal.absNorm I : ℝ) / (Ideal.absNorm d : ℝ))) ∧
    (∑ d ∈ idealDivisors m, (UniqueFactorizationMonoid.moebius d : ℂ)) =
      if m = ⊤ then 1 else 0 := by
  have hmass : (∑ d ∈ idealDivisors m, (UniqueFactorizationMonoid.moebius d : ℂ)) =
      if m = ⊤ then 1 else 0 := by
    have h := mobius_indicator m m hm hm
    simp only [sup_idem] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro d hd
    rw [if_pos ((mem_idealDivisors hm).mp hd)]
  refine ⟨?_, hmass⟩
  let f : Ideal (𝓞 F) → ℂ := fun I => g ((Ideal.absNorm I : ℝ) / X)
  have hdSum (d : Ideal (𝓞 F)) : Summable (fun I =>
      if I ≠ ⊥ ∧ d ∣ I then f I else 0) := by
    apply (hsum X hX).of_norm_bounded
    intro I
    by_cases hI : I = ⊥
    · simp [hI]
    · by_cases hdI : d ∣ I <;> simp [hI, hdI, f]
  have hpoint (I : Ideal (𝓞 F)) :
      (if I ≠ ⊥ ∧ I ⊔ m = ⊤ then f I else 0) =
      ∑ d ∈ idealDivisors m, (UniqueFactorizationMonoid.moebius d : ℂ) *
        (if I ≠ ⊥ ∧ d ∣ I then f I else 0) := by
    by_cases hI : I = ⊥
    · simp [hI]
    · have hid := mobius_indicator m I hm hI
      have he : (∑ d ∈ idealDivisors m, (UniqueFactorizationMonoid.moebius d : ℂ) *
          (if I ≠ ⊥ ∧ d ∣ I then f I else 0)) =
          (∑ d ∈ idealDivisors m, if d ∣ I then
            (UniqueFactorizationMonoid.moebius d : ℂ) else 0) * f I := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d hd
        by_cases hdI : d ∣ I <;> simp [hI, hdI]
      rw [he, hid]
      by_cases hc : I ⊔ m = ⊤ <;> simp [hI, hc]
  change (∑' I, if I ≠ ⊥ ∧ I ⊔ m = ⊤ then f I else 0) = _
  simp_rw [hpoint]
  rw [Summable.tsum_finsetSum (fun d hd => (hdSum d).mul_left _)]
  simp_rw [tsum_mul_left]
  have hscaled (d : Ideal (𝓞 F)) (hd : d ∈ idealDivisors m) :
      (∑' I : Ideal (𝓞 F), if I ≠ ⊥ ∧ d ∣ I then f I else 0) =
        A * ((X : ℂ) / (Ideal.absNorm d : ℂ)) + R +
        ((X : ℂ) / (Ideal.absNorm d : ℂ)) *
          ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
            k (X * (Ideal.absNorm I : ℝ) / (Ideal.absNorm d : ℝ)) := by
    have hd0 := ne_bot_of_mem_idealDivisors hd
    have hdpos : 0 < (Ideal.absNorm d : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hd0)
    rw [show (∑' I : Ideal (𝓞 F), if I ≠ ⊥ ∧ d ∣ I then f I else 0) =
        ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
          g ((Ideal.absNorm I : ℝ) / (X / (Ideal.absNorm d : ℝ))) from
      multiples_tsum g X hX d hd0]
    rw [hprincipal _ (div_pos hX hdpos)]
    push_cast
    congr 2
    apply tsum_congr
    intro I
    congr 1
    congr 1
    ring
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [hscaled d hd]
  ring
end DedekindZetaZeroFree.LargeSieve.SquarePoisson

end

end

section

noncomputable section
open scoped NumberField Classical ContDiff Topology
namespace DedekindZetaZeroFree.LargeSieve.SquarePoisson

theorem reflected_and_ideal_estimates (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    (∀ (c : ℝ), 1 < c → c < 2 → ∀ (x : ℝ), 0 < x →
      Complex.VerticalIntegrable (reflectedSpectrum D r h) c ∧
        reflectedTransform D r h x = mellinInv c (reflectedSpectrum D r h) x) ∧
    (∀ (F : Type) [Field F] [NumberField F] (X : ℝ), 0 < X →
      Summable (fun I : Ideal (𝓞 F) => if I = ⊥ then (0 : ℝ) else
        ‖weight D r h ((Ideal.absNorm I : ℝ) / X)‖) ∧
      Summable (fun I : Ideal (𝓞 F) => if I = ⊥ then (0 : ℝ) else
        ‖reflectedTransform D r h (X * (Ideal.absNorm I : ℝ))‖)) := by
  have hadm : Vendor.LogMellinAdmissible (weight D r h) 1
      ((originPolynomial D r h).comp (Polynomial.C (2 : ℂ) * Polynomial.X))
      (spectrum D r h) := by
    convert fieldTransform_comp_sq_logMellinAdmissible D r h hD hr hh hc
        (1 / 2) (by norm_num) (by norm_num) using 1
    · rfl
    · norm_num
    · funext s
      dsimp [spectrum]
      ring
  have hspec : Vendor.reflectedLogSpectrum D r (spectrum D r h) =
      reflectedSpectrum D r h := rfl
  have hdual : Vendor.reflectedLogDual D r (spectrum D r h) 1 =
      reflectedTransform D r h := by
    funext x
    simp only [Vendor.reflectedLogDual, reflectedTransform, hspec,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
  have hlines : ∀ c : ℝ, 1 < c → c < 2 → ∀ x : ℝ, 0 < x →
      Complex.VerticalIntegrable (reflectedSpectrum D r h) c ∧
      reflectedTransform D r h x = mellinInv c (reflectedSpectrum D r h) x := by
    intro c hc1 hc2 x hx
    have hcδ : c < 1 + (1 : ℝ) := by linarith
    exact ⟨by simpa only [hspec] using
        Vendor.reflectedLogSpectrum_verticalIntegrable D r hD hr hadm c hc1 hcδ,
      by simpa only [hspec, hdual] using
        Vendor.reflectedLogDual_eq_mellinInv D r hD hr hadm c x hc1 hcδ hx⟩
  refine ⟨hlines, ?_⟩
  intro F _ _ X hX
  constructor
  · have hs := (Vendor.logIdealTerm_summable (F := F)
        (fun _ => (1 : ℂ)) (fun _ _ => by norm_num) hadm.physical X hX).1
    exact hs.congr (fun I => by
      by_cases hI : I = ⊥ <;> simp [Vendor.logIdealTerm, hI])
  · let a : Ideal (𝓞 F) → ℂ := fun I => if I = ⊥ then 0 else 1
    have ha0 : a ⊥ = 0 := by simp [a]
    have ha : ∀ I, ‖a I‖ ≤ 1 := by
      intro I
      by_cases hI : I = ⊥ <;> simp [a, hI]
    have hline : Complex.VerticalIntegrable (reflectedSpectrum D r h) (3 / 2) :=
      (hlines (3 / 2) (by norm_num) (by norm_num) 1 (by norm_num)).1
    have hinv : ∀ x : ℝ, 0 < x → reflectedTransform D r h x =
        mellinInv (3 / 2) (reflectedSpectrum D r h) x :=
      fun x hx => (hlines (3 / 2) (by norm_num) (by norm_num) x hx).2
    have hs := (idealMellin_dual_interchange a ha0 ha
      (reflectedSpectrum D r h) (reflectedTransform D r h)
      (c := 3 / 2) (X := X) (q := 1) (by norm_num) hX (by norm_num)
      hline hinv).1
    have hs' : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
        ‖reflectedTransform D r h (X * (Ideal.absNorm I.val : ℝ))‖) :=
      hs.congr (fun I => by simp [a, I.property])
    have hi := (summable_subtype_iff_indicator
      (s := {I : Ideal (𝓞 F) | I ≠ ⊥})
      (f := fun I => ‖reflectedTransform D r h (X * (Ideal.absNorm I : ℝ))‖)).mp hs'
    exact hi.congr (fun I => by
      by_cases hI : I = ⊥ <;> simp [Set.indicator_apply, hI])
end DedekindZetaZeroFree.LargeSieve.SquarePoisson

end

end

section

noncomputable section
open scoped NumberField Classical ContDiff Topology
open Filter
namespace DedekindZetaZeroFree.LargeSieve.SquarePoisson
private lemma deriv_pow_mul {V : ℂ → ℂ} {n j : ℕ} (hjn : j ≤ n)
    (hV : AnalyticAt ℂ V 0) :
    iteratedDeriv j (fun s : ℂ => s ^ n * V s) 0 =
      if j = n then (n.factorial : ℂ) * V 0 else 0 := by
  rw [show (fun s : ℂ => s ^ n * V s) = (fun s : ℂ => s ^ n) * V from rfl,
    iteratedDeriv_mul (by fun_prop) hV.contDiffAt]
  by_cases hj : j = n
  · subst j
    rw [if_pos rfl, Finset.sum_eq_single n]
    · simp only [iteratedDeriv_fun_pow_zero, if_pos rfl, Nat.choose_self,
        Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero, ite_true]
    · intro i hi hin
      rw [iteratedDeriv_fun_pow_zero, if_neg hin]
      ring
    · simp
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    have hin : i ≠ n := by rw [Finset.mem_range] at hi; omega
    rw [iteratedDeriv_fun_pow_zero, if_neg hin]
    ring

private lemma origin_residue_eval
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (X : ℝ) (hX : 0 < X) :
    principalLogResidue0 F hF
      ((originPolynomial (principalDiscriminant F) (principalComplexPlaces F) h).comp
        (Polynomial.C (2 : ℂ) * Polynomial.X)) X =
      -(2 : ℂ) ^ (principalComplexPlaces F - 1) *
        kappa (principalHeckeData F hF) * mellin h 1 := by
  let D := principalDiscriminant F
  let r := principalComplexPlaces F
  let data := principalHeckeData F hF
  let P := (originPolynomial D r h).comp (Polynomial.C (2 : ℂ) * Polynomial.X)
  have hD : 0 < D := principalDiscriminant_pos F
  have hr : 1 ≤ r := principalComplexPlaces_pos F hF
  have hP : P.natDegree ≤ r - 1 := by
    apply (Polynomial.natDegree_comp_le).trans
    simpa using originPolynomial_natDegree_le D r h hD hr hh hc
  have hV : AnalyticAt ℂ (fun s : ℂ => (X : ℂ) ^ s * data.zetaOriginFactor s) 0 :=
    (analyticAt_const.cpow analyticAt_id (Complex.ofReal_mem_slitPlane.2 hX)).mul
      (principalZetaZeroFactor_analyticAt F hF)
  have hEq : (fun s : ℂ => (X : ℂ) ^ s * principalZetaContinuation F hF s) =
      (fun s : ℂ => s ^ (r - 1) * ((X : ℂ) ^ s * data.zetaOriginFactor s)) := by
    ext s
    simp only [principalZetaContinuation, r, data]
    ring
  change ∑ j ∈ P.support, (-1 : ℂ) ^ j * P.coeff j *
    iteratedDeriv j (fun s : ℂ => (X : ℂ) ^ s * principalZetaContinuation F hF s) 0 = _
  rw [hEq, Finset.sum_eq_single (r - 1)]
  · rw [deriv_pow_mul le_rfl hV, if_pos rfl]
    simp only [Complex.cpow_zero, one_mul]
    have hcoeff := originPolynomial_coeff_top D r h hD hr hh hc
    have hPcoeff : P.coeff (r - 1) =
        (originPolynomial D r h).coeff (r - 1) * (2 : ℂ) ^ (r - 1) := by
      simp [P]
    rw [hPcoeff, hcoeff]
    have hzero : data.zetaOriginFactor 0 = -data.E 1 / (2 : ℂ) ^ r := by
      dsimp [PrincipalHeckeData.zetaOriginFactor]
      rw [PrincipalHeckeData.E_zero_eq_one data]
      simp only [zero_add, neg_zero, zero_div, Complex.cpow_zero, one_mul, zero_sub]
      rw [Complex.Gammaℂ_one, inv_div, div_one]
      rw [show (Real.pi : ℂ) / (2 * (Real.pi : ℂ)) = 1 / 2 by field_simp, div_pow]
      norm_num
      ring
    rw [hzero]
    have hhalf : (D : ℂ) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt D : ℂ))⁻¹ := by
      have h1 : (Real.sqrt D : ℂ) = (D : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) := by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_of_lt hD) (1 / 2 : ℝ)]
      rw [h1, ← Complex.cpow_neg]
      norm_num
    rw [hhalf]
    change _ = -(2 : ℂ) ^ (r - 1) * (data.E 1 / ((Real.sqrt D : ℂ) * Complex.Gammaℂ 1 ^ r)) * mellin h 1
    rw [Complex.Gammaℂ_one]
    have hfac : ((r - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsq : (Real.sqrt D : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hD)
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hsign : ((-1 : ℂ) ^ (r - 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm (r - 1) 2, pow_mul]
      norm_num
    push_cast
    rw [mul_pow]
    field_simp [hfac, hsq, hpi]
    ring_nf
    simp only [← pow_mul] at hsign
    rw [hsign, inv_pow]
    field_simp
    <;> ring
  · intro j hj hjn
    rw [deriv_pow_mul ((Polynomial.le_natDegree_of_mem_supp j hj).trans hP) hV, if_neg hjn]
    ring
  · intro hn
    rw [Polynomial.notMem_support_iff.mp hn]
    ring
private lemma tsum_nonzero {F : Type} [Field F] [NumberField F]
    (f : Ideal (𝓞 F) → ℂ) :
    (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else f I) =
      ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, f I := by
  change _ = ∑' I : {I : Ideal (𝓞 F) | I ≠ ⊥}, f I
  rw [tsum_subtype]
  congr 1
  ext I
  by_cases hi : I = ⊥ <;> simp [Set.indicator, hi]

theorem square_log_poisson
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (X : ℝ) (hX : 0 < X) :
    let data := principalHeckeData F hF
    (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
      weight (principalDiscriminant F) (principalComplexPlaces F) h
        ((Ideal.absNorm I : ℝ) / X)) =
      kappa data * (X : ℂ) * mellin h (1 / 2) / 2 -
        (2 : ℂ) ^ (principalComplexPlaces F - 1) * kappa data * mellin h 1 +
      (X : ℂ) * ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
        reflectedTransform (principalDiscriminant F) (principalComplexPlaces F) h
          (X * (Ideal.absNorm I : ℝ)) := by
  dsimp only
  let D := principalDiscriminant F
  let r := principalComplexPlaces F
  let H := fun s : ℂ => (1 / 2 : ℂ) * B D r h (s / 2)
  have hD : 0 < D := principalDiscriminant_pos F
  have hr : 1 ≤ r := principalComplexPlaces_pos F hF
  have hf := fieldTransform_comp_sq_logMellinAdmissible D r h hD hr hh hc
    (1 / 2) (by norm_num) (by norm_num)
  have hp := (principal_logarithmic_poisson F hF hf hX).2.2.2.2
  have hdual : Vendor.reflectedLogDual D r H (2 * (1 / 2)) =
      reflectedTransform D r h := by
    have hspec : Vendor.reflectedLogSpectrum D r H = reflectedSpectrum D r h := by
      ext s
      simp only [Vendor.reflectedLogSpectrum, Vendor.logReflectionMultiplier,
        reflectedSpectrum, spectrum, H]
      ring
    ext x
    simp only [Vendor.reflectedLogDual, reflectedTransform, hspec]
    norm_num
  change (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, weight D r h ((Ideal.absNorm I.val : ℝ) / X)) =
    principalZetaResidueCoefficient F hF * (X : ℂ) * H 1 +
      principalLogResidue0 F hF
        ((originPolynomial D r h).comp (Polynomial.C (2 : ℂ) * Polynomial.X)) X +
      (X : ℂ) * (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
        Vendor.reflectedLogDual D r H (2 * (1 / 2)) (X * (Ideal.absNorm I.val : ℝ))) at hp
  rw [hdual] at hp
  rw [origin_residue_eval F hF h hh hc X hX] at hp
  have hhalf : H 1 = mellin h (1 / 2) / 2 := by
    change (1 / 2 : ℂ) * B D r h (1 / 2) = _
    rw [B_half_eq_mellin D r h hD hr hh hc]
    ring
  rw [hhalf] at hp
  rw [tsum_nonzero, tsum_nonzero]
  change _ = _
  rw [hp]
  change (kappa (principalHeckeData F hF) * (X : ℂ) * (mellin h (1 / 2) / 2) + _ + _) = _
  ring
end DedekindZetaZeroFree.LargeSieve.SquarePoisson

end

end

section
/-
https://github.com/openai/math
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped NumberField Classical ContDiff Topology
open Filter
namespace DedekindZetaZeroFree.LargeSieve.SquareSecondPass

def weight (D : ℝ) (r : ℕ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  fieldTransform D r h (x ^ 2)

def spectrum (D : ℝ) (r : ℕ) (h : ℝ → ℂ) (s : ℂ) : ℂ :=
  B D r h (s / 2) / 2

def reflectedSpectrum (D : ℝ) (r : ℕ) (h : ℝ → ℂ) (s : ℂ) : ℂ :=
  (D : ℂ) ^ (s - 1 / 2) * Complex.Gammaℂ s ^ r *
    (Complex.Gammaℂ (1 - s))⁻¹ ^ r * spectrum D r h (1 - s)

def reflectedTransform (D : ℝ) (r : ℕ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 0 < x then mellinInv (3 / 2) (reflectedSpectrum D r h) x else 0
variable {F : Type} [Field F] [NumberField F]

def kappa (data : PrincipalHeckeData F) : ℂ :=
  data.E 1 / ((Real.sqrt (principalDiscriminant F) : ℂ) *
    Complex.Gammaℂ 1 ^ principalComplexPlaces F)

theorem principal_summable (data : PrincipalHeckeData F)
    (hF : NumberField.IsTotallyComplex F) (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (X : ℝ) (hX : 0 < X) :
    Summable (fun I : Ideal (𝓞 F) => if I = ⊥ then (0 : ℝ) else
      ‖weight (principalDiscriminant F) (principalComplexPlaces F) h
        ((Ideal.absNorm I : ℝ) / X)‖) ∧
    Summable (fun I : Ideal (𝓞 F) => if I = ⊥ then (0 : ℝ) else
      ‖reflectedTransform (principalDiscriminant F) (principalComplexPlaces F) h
        (X * (Ideal.absNorm I : ℝ))‖) := by
  exact (SquarePoisson.reflected_and_ideal_estimates
    (principalDiscriminant F) (principalComplexPlaces F) h
    (principalDiscriminant_pos F) (principalComplexPlaces_pos F hF) hh hc).2 F X hX

theorem principal_poisson
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (X : ℝ) (hX : 0 < X) :
    let data := principalHeckeData F hF
    (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
      weight (principalDiscriminant F) (principalComplexPlaces F) h
        ((Ideal.absNorm I : ℝ) / X)) =
      kappa data * (X : ℂ) * mellin h (1 / 2) / 2 -
        (2 : ℂ) ^ (principalComplexPlaces F - 1) * kappa data * mellin h 1 +
      (X : ℂ) * ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
        reflectedTransform (principalDiscriminant F) (principalComplexPlaces F) h
          (X * (Ideal.absNorm I : ℝ)) := by
  exact SquarePoisson.square_log_poisson F hF h hh hc X hX

def coprimeOrigin (data : PrincipalHeckeData F) (h : ℝ → ℂ) (m : Ideal (𝓞 F)) : ℂ :=
  -(2 : ℂ) ^ (principalComplexPlaces F - 1) * kappa data * mellin h 1 *
    ∑ d ∈ idealDivisors m, (UniqueFactorizationMonoid.moebius d : ℂ)

theorem coprime_poisson
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (X : ℝ) (hX : 0 < X) (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) :
    let data := principalHeckeData F hF
    (∑' I : Ideal (𝓞 F), if I ≠ ⊥ ∧ I ⊔ m = ⊤ then
      weight (principalDiscriminant F) (principalComplexPlaces F) h
        ((Ideal.absNorm I : ℝ) / X) else 0) =
      kappa data * (X : ℂ) * mellin h (1 / 2) / 2 *
        (∑ d ∈ idealDivisors m,
          (UniqueFactorizationMonoid.moebius d : ℂ) / (Ideal.absNorm d : ℂ)) +
      coprimeOrigin data h m +
      ∑ d ∈ idealDivisors m, (UniqueFactorizationMonoid.moebius d : ℂ) *
        ((X : ℂ) / (Ideal.absNorm d : ℂ)) *
        ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
          reflectedTransform (principalDiscriminant F) (principalComplexPlaces F) h
            (X * (Ideal.absNorm I : ℝ) / (Ideal.absNorm d : ℝ)) := by
  let data := principalHeckeData F hF
  let g := weight (principalDiscriminant F) (principalComplexPlaces F) h
  let k := reflectedTransform (principalDiscriminant F) (principalComplexPlaces F) h
  let A := kappa data * mellin h (1 / 2) / 2
  let R := -(2 : ℂ) ^ (principalComplexPlaces F - 1) * kappa data * mellin h 1
  have hsums (Y : ℝ) (hY : 0 < Y) :
      Summable (fun I : Ideal (𝓞 F) => if I = ⊥ then (0 : ℝ) else
        ‖g ((Ideal.absNorm I : ℝ) / Y)‖) :=
    (principal_summable data hF h hh hc Y hY).1
  have hp (Y : ℝ) (hY : 0 < Y) :
      (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else g ((Ideal.absNorm I : ℝ) / Y)) =
      A * (Y : ℂ) + R + (Y : ℂ) *
        ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else k (Y * (Ideal.absNorm I : ℝ)) := by
    have hpo := principal_poisson F hF h hh hc Y hY
    dsimp [g, k, data, A, R] at *
    convert hpo using 1 <;> ring
  have hmob := (SquarePoisson.finite_mobius_poisson
    F g k A R hsums hp X hX m hm).1
  dsimp [A, R, g, k, data] at hmob
  convert hmob using 1 <;> simp only [coprimeOrigin] <;> ring

end DedekindZetaZeroFree.LargeSieve.SquareSecondPass

end

end

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.ReflectedSquareEulerJets
section







section

noncomputable section
namespace DedekindZetaZeroFree.LargeSieve.ReflectedSquareDerivatives

def inverseWeight (D : ℝ) (r : ℕ) (W : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 0 < x then mellinInv 2 (reflectedSquareSpectrum D r W) x else 0

end DedekindZetaZeroFree.LargeSieve.ReflectedSquareDerivatives

end

end

section

noncomputable section
open scoped Classical ContDiff
namespace DedekindZetaZeroFree.LargeSieve.ReflectedSquareDerivatives

theorem identify_inverseWeight
    (D : ℝ) (r : ℕ) (W : ℝ → ℂ) (a b : ℝ)
    (hD : 0 < D) (hr : 1 ≤ r) (hW : ContDiff ℝ ∞ W)
    (hsupp : Function.support W ⊆ Set.Icc a b) (ha : 0 < a) (hab : a < b) :
    SquareSecondPass.reflectedTransform D r W = inverseWeight D r W := by
  have hc : HasCompactSupport W :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  have hlines : ∀ (c d x : ℝ), 0 < c → c < 3 → 0 < d → d < 3 → 0 < x →
      mellinInv c (reflectedSquareSpectrum D r W) x =
        mellinInv d (reflectedSquareSpectrum D r W) x := by
    apply (Vendor.LogReflection.strip_inverse_api
      (reflectedSquareSpectrum D r W) 0 3 ?_ ?_).1
    · intro s hs _
      exact (reflectedSquareSpectrum_differentiableOn D r W a b hD hr hW hsupp ha hab).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
    · intro u v hu huv _ n
      obtain ⟨C, hC, hbound⟩ :=
        reflectedSquareSpectrum_rapid_bound D r W a b u v n hD hr hW hsupp ha hab hu huv
      exact ⟨C, hC.le, fun σ t hσ hσ' _ => hbound σ ⟨hσ, hσ'⟩ t⟩
  have hline (x : ℝ) (hx : 0 < x) :
      mellinInv (3 / 2) (SquareSecondPass.reflectedSpectrum D r W) x =
        mellinInv (3 / 2) (reflectedSquareSpectrum D r W) x := by
    unfold mellinInv
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards [MeasureTheory.Measure.ae_ne (MeasureTheory.volume : MeasureTheory.Measure ℝ) 0]
      with t ht
    have hsi : (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I).im ≠ 0 := by
      simpa using ht
    have hreg := reflectedSquareSpectrum_eq_of_im_ne_zero D r W a b hD hr hW hsupp ha hab
      (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) (by norm_num [Complex.add_re, Complex.mul_re]) hsi
    have hid : SquareSecondPass.reflectedSpectrum D r W
        (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      squareReflectionFactor D r (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        squareMellinSpectrum D r W (1 - (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
      simp only [SquareSecondPass.reflectedSpectrum, SquareSecondPass.spectrum,
        squareReflectionFactor, squareMellinSpectrum]
      ring
    rw [hreg, hid]
  funext x
  by_cases hx : 0 < x
  · simp only [SquareSecondPass.reflectedTransform, inverseWeight, if_pos hx]
    exact (hline x hx).trans (hlines (3 / 2) 2 x (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hx)
  · simp [SquareSecondPass.reflectedTransform, inverseWeight, hx]

end DedekindZetaZeroFree.LargeSieve.ReflectedSquareDerivatives

end

end

section

noncomputable section
open scoped Classical ContDiff
namespace DedekindZetaZeroFree.LargeSieve.ReflectedSquareDerivatives

private lemma rapid (D : ℝ) (r : ℕ) (W : ℝ → ℂ) (a b : ℝ)
    (hD : 0 < D) (hr : 1 ≤ r) (hW : ContDiff ℝ ∞ W)
    (hsupp : Function.support W ⊆ Set.Icc a b) (ha : 0 < a) (hab : a < b)
    (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, u ≤ σ → σ ≤ v → 1 ≤ |t| →
      (1 + |t|) ^ n * ‖reflectedSquareSpectrum D r W ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ :=
    reflectedSquareSpectrum_rapid_bound D r W a b u v n hD hr hW hsupp ha hab hu huv
  exact ⟨C, hC.le, fun σ t hσ hσv _ => hbound σ ⟨hσ, hσv⟩ t⟩

private lemma weighted_integrable (D : ℝ) (r : ℕ) (W : ℝ → ℂ) (a b : ℝ)
    (hD : 0 < D) (hr : 1 ≤ r) (hW : ContDiff ℝ ∞ W)
    (hsupp : Function.support W ⊆ Set.Icc a b) (ha : 0 < a) (hab : a < b)
    (c : ℝ) (hc : 0 < c) (j : ℕ) :
    MeasureTheory.Integrable (fun t : ℝ =>
      (-((c : ℂ) + (t : ℂ) * Complex.I)) ^ j *
        reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I)) := by
  let K : ℂ → ℂ := fun s => (-s) ^ j * reflectedSquareSpectrum D r W s
  have hhol : ∀ s : ℂ, (0 : ℝ) < s.re → s.re < c + 1 →
      DifferentiableAt ℂ K s := by
    intro s hs _
    exact (differentiableAt_id.neg.pow j).mul
      ((reflectedSquareSpectrum_differentiableOn D r W a b hD hr hW hsupp ha hab s hs).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs))
  have hrapid : ∀ u v : ℝ, (0 : ℝ) < u → u ≤ v → v < c + 1 → ∀ N : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, u ≤ σ → σ ≤ v → 1 ≤ |t| →
        (1 + |t|) ^ N * ‖K ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
    intro u v hu huv _ N
    obtain ⟨C, hC, hbound⟩ := rapid D r W a b hD hr hW hsupp ha hab u v hu huv (N + j)
    refine ⟨(1 + |v|) ^ j * C, mul_nonneg (by positivity) hC, ?_⟩
    intro σ t hσ hσv ht
    have hσpos : 0 ≤ σ := (hu.trans_le hσ).le
    have hs : ‖((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (1 + |v|) * (1 + |t|) := by
      calc
        _ ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |σ| + |t| := by simp
        _ ≤ (1 + |v|) * (1 + |t|) := by
          rw [abs_of_nonneg hσpos]
          have hvpos : 0 ≤ v := (hσpos.trans hσv)
          rw [abs_of_nonneg hvpos]
          nlinarith [abs_nonneg t, mul_nonneg hvpos (abs_nonneg t)]
    have hpow : (1 + |t|) ^ (N + j) = (1 + |t|) ^ N * (1 + |t|) ^ j := pow_add _ _ _
    have hB := hbound σ t hσ hσv ht
    simp only [K, norm_mul, norm_pow, norm_neg] at *
    calc
      (1 + |t|) ^ N * (‖((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ j *
          ‖reflectedSquareSpectrum D r W ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ (1 + |v|) ^ j * ((1 + |t|) ^ (N + j) *
            ‖reflectedSquareSpectrum D r W ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
          rw [hpow]
          have hh := pow_le_pow_left₀ (norm_nonneg _) hs j
          rw [mul_pow] at hh
          have hh' := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hh
              (norm_nonneg (reflectedSquareSpectrum D r W ((σ : ℂ) + (t : ℂ) * Complex.I))))
            (pow_nonneg (show (0 : ℝ) ≤ 1 + |t| by positivity) N)
          convert hh' using 1 <;> ring
      _ ≤ (1 + |v|) ^ j * C := mul_le_mul_of_nonneg_left hB (by positivity)
  exact (DedekindZetaZeroFree.LargeSieve.Vendor.LogReflection.strip_integrability K 0 (c + 1)
    hhol hrapid c hc (by linarith)).1

theorem inverseWeight_regularity
    (D : ℝ) (r : ℕ) (W : ℝ → ℂ) (a b : ℝ)
    (hD : 0 < D) (hr : 1 ≤ r) (hW : ContDiff ℝ ∞ W)
    (hsupp : Function.support W ⊆ Set.Icc a b) (ha : 0 < a) (hab : a < b) :
    ContDiffOn ℝ ∞ (inverseWeight D r W) (Set.Ioi 0) ∧
      ∀ (j : ℕ) (c x : ℝ), 0 < c → 0 < x →
        Vendor.EulerIter j (inverseWeight D r W) x =
          mellinInv c (fun s : ℂ => (-s) ^ j * reflectedSquareSpectrum D r W s) x := by
  let K := reflectedSquareSpectrum D r W
  have hint : ∀ c : ℝ, 0 < c → ∀ j : ℕ, MeasureTheory.Integrable
      (fun t : ℝ => (-((c : ℂ) + (t : ℂ) * Complex.I)) ^ j *
        K ((c : ℂ) + (t : ℂ) * Complex.I)) :=
    fun c hc j => weighted_integrable D r W a b hD hr hW hsupp ha hab c hc j
  have hshift : ∀ c d x : ℝ, 0 < c → 0 < d → 0 < x → mellinInv c K x = mellinInv d K x := by
    intro c d x hc hd hx
    let B := max c d + 1
    have hB : c < B ∧ d < B := by dsimp [B]; constructor <;> linarith [le_max_left c d, le_max_right c d]
    exact (DedekindZetaZeroFree.LargeSieve.Vendor.LogReflection.strip_inverse_api K 0 B
      (fun s hs _ => (reflectedSquareSpectrum_differentiableOn D r W a b hD hr hW hsupp ha hab s hs).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs))
      (fun u v hu huv _ N => rapid D r W a b hD hr hW hsupp ha hab u v hu huv N)).1
      c d x hc hB.1 hd hB.2 hx
  constructor
  · have h := Vendor.InverseSpectrumEuler.contDiffOn_weighted 2 K (hint 2 (by norm_num)) 0
    exact h.congr fun x hx => by simp [inverseWeight, K, Set.mem_Ioi.mp hx]
  · intro j c x hc hx
    have hjet : ∀ j : ℕ, ∀ y : ℝ, 0 < y →
        Vendor.EulerIter j (inverseWeight D r W) y = Vendor.EulerIter j (mellinInv c K) y := by
      intro k
      induction k with
      | zero =>
        intro y hy
        simpa [Vendor.EulerIter, inverseWeight, hy, K] using hshift 2 c y (by norm_num) hc hy
      | succ k ih =>
        intro y hy
        rw [Vendor.EulerIter_succ_of_pos k _ y hy, Vendor.EulerIter_succ_of_pos k _ y hy]
        have he : Vendor.EulerIter k (inverseWeight D r W) =ᶠ[nhds y]
            Vendor.EulerIter k (mellinInv c K) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hy) (fun z hz => ih z hz)
        rw [he.deriv_eq]
    exact (hjet j x hx).trans
      (Vendor.InverseSpectrumEuler.EulerIter_eq_mellinInv c K (hint c hc) j x hx)

end DedekindZetaZeroFree.LargeSieve.ReflectedSquareDerivatives

end

end

section

noncomputable section
open scoped Classical ContDiff
open MeasureTheory
namespace DedekindZetaZeroFree.LargeSieve.ReflectedSquareDerivatives

private lemma uniform_complex_norm_ofReal (r : ℝ) : ‖(r : ℂ)‖ = |r| := by
  rw [Complex.norm_def, Complex.normSq_ofReal, ← sq, Real.sqrt_sq_eq_abs]

private lemma uniform_norm_add_mul_I_le (c t v : ℝ) (hc0 : 0 ≤ c) (hcv : c ≤ v) (hv0 : 0 ≤ v) :
    ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ≤ (v + 1) * (1 + |t|) := by
  calc ‖(c : ℂ) + (t : ℂ) * Complex.I‖
      ≤ ‖(c : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |c| + |t| := by
        rw [uniform_complex_norm_ofReal, norm_mul, uniform_complex_norm_ofReal,
          Complex.norm_I, mul_one]
    _ = c + |t| := by rw [abs_of_nonneg hc0]
    _ ≤ v + |t| := by linarith
    _ ≤ (v + 1) * (1 + |t|) := by nlinarith [abs_nonneg t, hv0]

private lemma uniform_abs_rpow_neg_two_le (t : ℝ) :
    (1 + |t|) ^ (-2 : ℝ) ≤ 2 * (1 + t ^ 2)⁻¹ := by
  rw [Real.rpow_neg (by positivity), Real.rpow_two, ← one_div, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [abs_nonneg t, sq_abs t, sq_nonneg t]

private lemma uniform_integrable_one_add_abs_rpow_neg_two :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) := by
  simpa using (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp))

private lemma uniform_integral_one_add_abs_rpow_neg_two_le :
    ∫ t : ℝ, (1 + |t|) ^ (-2 : ℝ) ≤ 2 * Real.pi := by
  have h := integral_mono_of_nonneg (μ := volume)
    (Filter.Eventually.of_forall (fun t => Real.rpow_nonneg (by positivity) _))
    (integrable_inv_one_add_sq.const_mul 2)
    (Filter.Eventually.of_forall (fun t => uniform_abs_rpow_neg_two_le t))
  rwa [integral_const_mul, integral_univ_inv_one_add_sq] at h

private lemma uniform_rpow_pow_mul_inv (u : ℝ) (hu : 0 < u) (j : ℕ) :
    u ^ j * (u ^ (j + 2))⁻¹ = u ^ (-2 : ℝ) := by
  rw [← Real.rpow_natCast u j, ← Real.rpow_natCast u (j + 2), ← Real.rpow_neg hu.le,
    ← Real.rpow_add hu]
  push_cast
  ring_nf

private lemma uniform_jet_mul_bound (u : ℝ) (hu : 0 < u) (j : ℕ) (X Y : ℝ)
    (hXY : u ^ (j + 2) * Y ≤ X) :
    u ^ j * Y ≤ X * u ^ (-2 : ℝ) := by
  have hu2 : (0 : ℝ) < u ^ (j + 2) := by positivity
  have hY : Y ≤ X * (u ^ (j + 2))⁻¹ := by
    rw [le_mul_inv_iff₀ hu2, mul_comm]; exact hXY
  calc u ^ j * Y ≤ u ^ j * (X * (u ^ (j + 2))⁻¹) :=
        mul_le_mul_of_nonneg_left hY (by positivity)
    _ = X * (u ^ j * (u ^ (j + 2))⁻¹) := by ring
    _ = X * u ^ (-2 : ℝ) := by rw [uniform_rpow_pow_mul_inv u hu j]

private lemma uniform_norm_mellinInv_le (c x A : ℝ) (g : ℂ → ℂ) (hx : 0 < x) (hA : 0 ≤ A)
    (hbound : ∀ t : ℝ, ‖g (c + (t : ℂ) * Complex.I)‖ ≤ A * (1 + |t|) ^ (-2 : ℝ)) :
    ‖mellinInv c g x‖ ≤ A * x ^ (-c) := by
  set F : ℝ → ℂ := fun t => (x : ℂ) ^ (-(c + (t : ℂ) * Complex.I)) * g (c + (t : ℂ) * Complex.I)
    with hF
  have hFn : ∀ t, ‖F t‖ = x ^ (-c) * ‖g (c + (t : ℂ) * Complex.I)‖ := by
    intro t
    rw [hF, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    congr 1
    simp [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re]
  have hmaj_int : Integrable (fun t : ℝ => x ^ (-c) * A * (1 + |t|) ^ (-2 : ℝ)) := by
    have h := (uniform_integrable_one_add_abs_rpow_neg_two.const_mul (x ^ (-c) * A))
    simpa [mul_assoc] using h
  have hle : ∫ t, ‖F t‖ ≤ ∫ t, x ^ (-c) * A * (1 + |t|) ^ (-2 : ℝ) := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => norm_nonneg (F t))) hmaj_int
    apply Filter.Eventually.of_forall
    intro t
    change ‖F t‖ ≤ x ^ (-c) * A * (1 + |t|) ^ (-2 : ℝ)
    rw [hFn t]
    have hxc : 0 ≤ x ^ (-c) := Real.rpow_nonneg hx.le _
    calc x ^ (-c) * ‖g (c + (t : ℂ) * Complex.I)‖
        ≤ x ^ (-c) * (A * (1 + |t|) ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left (hbound t) hxc
      _ = x ^ (-c) * A * (1 + |t|) ^ (-2 : ℝ) := by ring
  have hIeq : ∫ t, x ^ (-c) * A * (1 + |t|) ^ (-2 : ℝ)
      = x ^ (-c) * A * ∫ t, (1 + |t|) ^ (-2 : ℝ) := by
    rw [← integral_const_mul]
  have hscal : ‖(1 / (2 * Real.pi) : ℝ)‖ = 1 / (2 * Real.pi) := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hInv : mellinInv c g x = (1 / (2 * Real.pi)) • ∫ t, F t := by
    rw [mellinInv]
    congr 1
  rw [hInv, norm_smul, hscal]
  calc (1 / (2 * Real.pi)) * ‖∫ t, F t‖
      ≤ (1 / (2 * Real.pi)) * ∫ t, ‖F t‖ := by
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm F) (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * (x ^ (-c) * A * ∫ t, (1 + |t|) ^ (-2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← hIeq]; exact hle
    _ ≤ (1 / (2 * Real.pi)) * (x ^ (-c) * A * (2 * Real.pi)) := by
        apply mul_le_mul_of_nonneg_left
        · exact mul_le_mul_of_nonneg_left uniform_integral_one_add_abs_rpow_neg_two_le
            (mul_nonneg (Real.rpow_nonneg hx.le _) hA)
        · positivity
    _ = A * x ^ (-c) := by field_simp

theorem inverseWeight_uniform_euler_jet
    (D : ℝ) (r : ℕ) (a b : ℝ) (j n : ℕ) (δ : ℝ)
    (hD : 0 < D) (hr : 1 ≤ r) (ha : 0 < a) (hab : a < b) (hδ : 0 < δ) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ (W : ℝ → ℂ), ContDiff ℝ ∞ W → Function.support W ⊆ Set.Icc a b →
        ∀ q ≤ j,
          (∀ x : ℝ, 0 < x → x ≤ 1 →
            ‖Vendor.EulerIter q (inverseWeight D r W) x‖ ≤
              C * Vendor.S b N W * Real.rpow x (-δ)) ∧
          (∀ x : ℝ, 1 ≤ x →
            ‖Vendor.EulerIter q (inverseWeight D r W) x‖ ≤
              C * Vendor.S b N W * Real.rpow x (-(n : ℝ))) := by
  set u : ℝ := min δ ((n : ℝ) + 1) with hu_def
  set v : ℝ := max δ ((n : ℝ) + 1) with hv_def
  have hu : 0 < u := by rw [hu_def]; exact lt_min hδ (by positivity)
  have huv : u ≤ v := by rw [hu_def, hv_def]; exact min_le_max
  have hv0 : 0 ≤ v := le_of_lt (lt_of_lt_of_le hu huv)
  obtain ⟨N, C0, hC0, hrap⟩ :=
    reflectedSquareSpectrum_uniform_rapid_bound D r a b u v (j + 2) hD hr ha hab hu huv
  refine ⟨N, C0 * (v + 1) ^ j, by positivity, ?_⟩
  intro W hW hsupp q hq
  have hS : 0 ≤ Vendor.S b N W := Vendor.S_nonneg b (by linarith) N W hW
  have hδmem : δ ∈ Set.Icc u v :=
    ⟨by rw [hu_def]; exact min_le_left _ _, by rw [hv_def]; exact le_max_left _ _⟩
  have hmem : ((n : ℝ) + 1) ∈ Set.Icc u v :=
    ⟨by rw [hu_def]; exact min_le_right _ _, by rw [hv_def]; exact le_max_right _ _⟩
  have hA : 0 ≤ C0 * Vendor.S b N W * (v + 1) ^ j :=
    mul_nonneg (mul_nonneg (le_of_lt hC0) hS) (by positivity)
  have step : ∀ c ∈ Set.Icc u v, ∀ x : ℝ, 0 < x →
      ‖Vendor.EulerIter q (inverseWeight D r W) x‖
        ≤ C0 * (v + 1) ^ j * Vendor.S b N W * x ^ (-c) := by
    intro c hc x hx
    have hcpos : 0 < c := lt_of_lt_of_le hu hc.1
    have hcv : c ≤ v := hc.2
    rw [(inverseWeight_regularity D r W a b hD hr hW hsupp ha hab).2 q c x hcpos hx]
    have hbnd : ∀ t : ℝ,
        ‖(-(((c : ℂ) + (t : ℂ) * Complex.I))) ^ q
            * reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (C0 * Vendor.S b N W * (v + 1) ^ j) * (1 + |t|) ^ (-2 : ℝ) := by
      intro t
      have hrp := hrap W hW hsupp c hc t
      have hs : ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ≤ (v + 1) * (1 + |t|) :=
        uniform_norm_add_mul_I_le c t v (le_of_lt hcpos) hcv hv0
      have hu : 0 < 1 + |t| := by positivity
      have hnorm :
          ‖(-(((c : ℂ) + (t : ℂ) * Complex.I))) ^ q
              * reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I)‖
            = ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ^ q
              * ‖reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
        rw [norm_mul, norm_pow, norm_neg]
      rw [hnorm]
      have h1 : ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ^ q
              * ‖reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (v + 1) ^ j
              * ((1 + |t|) ^ j * ‖reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I)‖) := by
        have hsp : ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ^ q ≤ (v + 1) ^ j * (1 + |t|) ^ j := by
          rw [← mul_pow]
          exact (pow_le_pow_left₀ (norm_nonneg _) hs q).trans
              (pow_le_pow_right₀ (by nlinarith [abs_nonneg t]) hq)
        calc ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ^ q
              * ‖reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I)‖
            ≤ ((v + 1) ^ j * (1 + |t|) ^ j)
                * ‖reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I)‖ :=
              mul_le_mul_of_nonneg_right hsp (norm_nonneg _)
          _ = (v + 1) ^ j
                * ((1 + |t|) ^ j * ‖reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I)‖) := by ring
      have h2 : (1 + |t|) ^ j * ‖reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (C0 * Vendor.S b N W) * (1 + |t|) ^ (-2 : ℝ) :=
        uniform_jet_mul_bound (1 + |t|) hu j (C0 * Vendor.S b N W)
          ‖reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I)‖ hrp
      calc ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ^ q
              * ‖reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (v + 1) ^ j
              * ((1 + |t|) ^ j * ‖reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I)‖) := h1
        _ ≤ (v + 1) ^ j * ((C0 * Vendor.S b N W) * (1 + |t|) ^ (-2 : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (C0 * Vendor.S b N W * (v + 1) ^ j) * (1 + |t|) ^ (-2 : ℝ) := by ring
    have hmain := uniform_norm_mellinInv_le c x (C0 * Vendor.S b N W * (v + 1) ^ j)
      (fun s => (-s) ^ q * reflectedSquareSpectrum D r W s) hx hA hbnd
    calc ‖mellinInv c (fun s => (-s) ^ q * reflectedSquareSpectrum D r W s) x‖
        ≤ (C0 * Vendor.S b N W * (v + 1) ^ j) * x ^ (-c) := hmain
      _ = C0 * (v + 1) ^ j * Vendor.S b N W * x ^ (-c) := by ring
  refine ⟨?_, ?_⟩
  · intro x hx0 hx1
    simpa using step δ hδmem x hx0
  · intro x hx1
    have hlt : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx1
    calc ‖Vendor.EulerIter q (inverseWeight D r W) x‖
        ≤ C0 * (v + 1) ^ j * Vendor.S b N W * x ^ (-(((n : ℝ) + 1))) :=
          step ((n : ℝ) + 1) hmem x hlt
      _ ≤ C0 * (v + 1) ^ j * Vendor.S b N W * x ^ (-(n : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)

end DedekindZetaZeroFree.LargeSieve.ReflectedSquareDerivatives

end

end

section

noncomputable section

open scoped Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve

theorem EulerIter_reflectedSquareTransform_eq_mellinInv
    (D : ℝ) (r : ℕ) (W : ℝ → ℂ) (a b : ℝ)
    (hD : 0 < D) (hr : 1 ≤ r) (hW : ContDiff ℝ ∞ W)
    (hsupp : Function.support W ⊆ Set.Icc a b) (ha : 0 < a) (hab : a < b)
    (j : ℕ) (c x : ℝ) (hc : 0 < c) (hx : 0 < x) :
    Vendor.EulerIter j (SquareSecondPass.reflectedTransform D r W) x =
      mellinInv c (fun s : ℂ => (-s) ^ j * reflectedSquareSpectrum D r W s) x := by
  rw [ReflectedSquareDerivatives.identify_inverseWeight D r W a b hD hr hW hsupp ha hab]
  exact (ReflectedSquareDerivatives.inverseWeight_regularity D r W a b
    hD hr hW hsupp ha hab).2 j c x hc hx

theorem reflectedSquareTransform_contDiffOn
    (D : ℝ) (r : ℕ) (W : ℝ → ℂ) (a b : ℝ)
    (hD : 0 < D) (hr : 1 ≤ r) (hW : ContDiff ℝ ∞ W)
    (hsupp : Function.support W ⊆ Set.Icc a b) (ha : 0 < a) (hab : a < b) :
    ContDiffOn ℝ ∞ (SquareSecondPass.reflectedTransform D r W) (Set.Ioi 0) := by
  rw [ReflectedSquareDerivatives.identify_inverseWeight D r W a b hD hr hW hsupp ha hab]
  exact (ReflectedSquareDerivatives.inverseWeight_regularity D r W a b
    hD hr hW hsupp ha hab).1

theorem reflectedSquareTransform_euler_two_ended_bound
    (D : ℝ) (r : ℕ) (W : ℝ → ℂ) (a b : ℝ)
    (hD : 0 < D) (hr : 1 ≤ r) (hW : ContDiff ℝ ∞ W)
    (hsupp : Function.support W ⊆ Set.Icc a b) (ha : 0 < a) (hab : a < b)
    (j n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ x : ℝ, 0 < x → x ≤ 1 →
        ‖Vendor.EulerIter j (SquareSecondPass.reflectedTransform D r W) x‖ ≤
          C * Real.rpow x (-δ)) ∧
      (∀ x : ℝ, 1 ≤ x →
        ‖Vendor.EulerIter j (SquareSecondPass.reflectedTransform D r W) x‖ ≤
          C * Real.rpow x (-(n : ℝ))) := by
  obtain ⟨N, C, hC, hjet⟩ :=
    ReflectedSquareDerivatives.inverseWeight_uniform_euler_jet D r a b j n δ
      hD hr ha hab hδ
  rw [ReflectedSquareDerivatives.identify_inverseWeight D r W a b hD hr hW hsupp ha hab]
  refine ⟨max (C * Vendor.S b N W) 0 + 1, by positivity, ?_, ?_⟩
  · intro x hx hx1
    calc ‖Vendor.EulerIter j (ReflectedSquareDerivatives.inverseWeight D r W) x‖
        ≤ C * Vendor.S b N W * Real.rpow x (-δ) := (hjet W hW hsupp j le_rfl).1 x hx hx1
      _ ≤ (max (C * Vendor.S b N W) 0 + 1) * Real.rpow x (-δ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx.le _)
        have := le_max_left (C * Vendor.S b N W) 0
        linarith
  · intro x hx1
    calc ‖Vendor.EulerIter j (ReflectedSquareDerivatives.inverseWeight D r W) x‖
        ≤ C * Vendor.S b N W * Real.rpow x (-(n : ℝ)) := (hjet W hW hsupp j le_rfl).2 x hx1
      _ ≤ (max (C * Vendor.S b N W) 0 + 1) * Real.rpow x (-(n : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
        have := le_max_left (C * Vendor.S b N W) 0
        linarith

end DedekindZetaZeroFree.LargeSieve

end

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.AdmissibleIdealRanges
section






namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

noncomputable def idealAdmissibleFinset (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (X : ℝ) : Finset (Ideal (𝓞 F)) :=
  (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F X).filter (fun I => Squarefree I ∧ I ⊔ c = ⊤)

noncomputable def paperShell (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (T : ℝ) : Finset (Ideal (𝓞 F)) :=
  (idealAdmissibleFinset F c (2 * T)).filter (fun I => T < (Ideal.absNorm I : ℝ))

theorem mem_idealAdmissibleFinset (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (X : ℝ) (I : Ideal (𝓞 F)) :
    I ∈ idealAdmissibleFinset F c X ↔
      Squarefree I ∧ I ⊔ c = ⊤ ∧ (Ideal.absNorm I : ℝ) ≤ X := by
  rw [idealAdmissibleFinset, Finset.mem_filter, DedekindZetaZeroFree.LargeSieve.mem_boundedNormIdeals]
  tauto

theorem mem_paperShell (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (T : ℝ) (I : Ideal (𝓞 F)) :
    I ∈ paperShell F c T ↔
      Squarefree I ∧ I ⊔ c = ⊤ ∧ T < (Ideal.absNorm I : ℝ) ∧
        (Ideal.absNorm I : ℝ) ≤ 2 * T := by
  rw [paperShell, Finset.mem_filter, mem_idealAdmissibleFinset]
  tauto

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.QuadraticFormsAndSieveExponents
section






noncomputable section

open scoped NumberField Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve.Sieve

structure SieveWeight (W : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ W
  nonneg : ∀ t : ℝ, 0 ≤ W t
  one_le : ∀ t : ℝ, t ∈ Set.Icc (1 : ℝ) 2 → 1 ≤ W t
  zero_outside : ∀ t : ℝ, t ∉ Set.Icc (1 / 2 : ℝ) (5 / 2) → W t = 0

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}

def energy (F : Type) [Field F] [NumberField F] (c : Ideal (𝓞 F))
    (N : ℝ) (lam : Ideal (𝓞 F) → ℂ) : ℝ :=
  ∑ b ∈ paperShell F c N, ‖lam b‖ ^ 2

def rowSum (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (N : ℝ) (lam : Ideal (𝓞 F) → ℂ) (a : Ideal (𝓞 F)) : ℂ :=
  ∑ b ∈ paperShell F c N, lam b * (Q.χ b) a

def Q1 (F : Type) [Field F] [NumberField F] (c : Ideal (𝓞 F))
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (M N : ℝ) (lam : Ideal (𝓞 F) → ℂ) : ℝ :=
  ∑ a ∈ paperShell F c M, ‖rowSum Q N lam a‖ ^ 2

def smoothedRows (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (M : ℝ) : Finset (Ideal (𝓞 F)) :=
  (boundedNormIdeals F ((5 / 2) * M)).filter
    (fun a => a ≠ ⊥ ∧ Squarefree a ∧ a ⊔ c = ⊤)

def Q1w (F : Type) [Field F] [NumberField F] (c : Ideal (𝓞 F))
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (M N : ℝ) (lam : Ideal (𝓞 F) → ℂ) : ℝ :=
  ∑ a ∈ smoothedRows F c M,
    W ((Ideal.absNorm a : ℝ) / M) * ‖rowSum Q N lam a‖ ^ 2

def B1 (F : Type) [Field F] [NumberField F] (c : Ideal (𝓞 F))
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c) (M N : ℝ) : ℝ :=
  sSup ({0} ∪ {x : ℝ | ∃ lam : Ideal (𝓞 F) → ℂ,
    energy F c N lam ≤ 1 ∧ x = Q1 F c Q M N lam})

def squarefreeKernel (a : Ideal (𝓞 F)) : Ideal (𝓞 F) :=
  if a = ⊥ then ⊤ else
    ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors a).toFinset.filter
      (fun p => (UniqueFactorizationMonoid.normalizedFactors a).count p % 2 = 1), p

def s (a : Ideal (𝓞 F)) : ℝ := (Ideal.absNorm (squarefreeKernel a) : ℝ)

def kernelRows (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (M K : ℝ) : Finset (Ideal (𝓞 F)) :=
  (boundedNormIdeals F ((5 / 2) * M)).filter
    (fun a => a ≠ ⊥ ∧ a ⊔ c = ⊤ ∧ K < s a)

def Q2 (F : Type) [Field F] [NumberField F] (c : Ideal (𝓞 F))
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (M N K : ℝ) (lam : Ideal (𝓞 F) → ℂ) : ℝ :=
  ∑ a ∈ kernelRows F c M K,
    W ((Ideal.absNorm a : ℝ) / M) * ‖rowSum Q N lam a‖ ^ 2

def B2 (F : Type) [Field F] [NumberField F] (c : Ideal (𝓞 F))
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (M N K : ℝ) : ℝ :=
  sSup ({0} ∪ {x : ℝ | ∃ lam : Ideal (𝓞 F) → ℂ,
    energy F c N lam ≤ 1 ∧ x = Q2 F c Q W M N K lam})

def T3 (F : Type) [Field F] [NumberField F] (c : Ideal (𝓞 F))
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (M N K : ℝ) (d : Ideal (𝓞 F)) (g : Q.G)
    (lam : Ideal (𝓞 F) → ℂ) : ℂ :=
  ∑ b1 ∈ paperShell F c N, ∑ b2 ∈ paperShell F c N,
    if b1 ⊔ b2 = d ∧ Q.cls b1 = g ∧ Q.cls b2 = g then
      lam b1 * (starRingEnd ℂ) (lam b2) *
        (∑ a ∈ kernelRows F c M K,
          (W ((Ideal.absNorm a : ℝ) / M) : ℂ) *
            (Q.χ b1) a * (starRingEnd ℂ) ((Q.χ b2) a))
    else 0

def B3 (F : Type) [Field F] [NumberField F] (c : Ideal (𝓞 F))
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (M N K : ℝ) (d : Ideal (𝓞 F)) : ℝ :=
  sSup ({0} ∪ {x : ℝ | ∃ (g : Q.G) (lam : Ideal (𝓞 F) → ℂ),
    energy F c N lam ≤ 1 ∧ x = ‖T3 F c Q W M N K d g lam‖})

def HasSieveExponent (F : Type) [Field F] [NumberField F] (c : Ideal (𝓞 F))
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
      B1 F c Q M N ≤ C * Real.rpow (M * N) ε * (M + Real.rpow N α)

end DedekindZetaZeroFree.LargeSieve.Sieve

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.AdmissibleRangeBoundaryCases
section






namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

theorem bot_not_mem_idealAdmissibleFinset (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (X : ℝ) :
    (⊥ : Ideal (𝓞 F)) ∉ idealAdmissibleFinset F c X := by
  rw [mem_idealAdmissibleFinset]
  rintro ⟨hsf, -⟩
  exact not_squarefree_zero (R := Ideal (𝓞 F)) (by simpa [Ideal.zero_eq_bot] using hsf)

theorem top_mem_idealAdmissibleFinset_iff (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (X : ℝ) :
    (⊤ : Ideal (𝓞 F)) ∈ idealAdmissibleFinset F c X ↔ 1 ≤ X := by
  rw [mem_idealAdmissibleFinset]
  constructor
  · rintro ⟨-, -, h⟩
    simpa using h
  · intro h
    exact ⟨by simpa [Ideal.one_eq_top] using squarefree_one (R := Ideal (𝓞 F)),
      top_sup_eq c, by simpa using h⟩

theorem one_le_absNorm_of_mem_idealAdmissibleFinset
    (F : Type) [Field F] [NumberField F] (c : Ideal (𝓞 F)) (X : ℝ)
    (I : Ideal (𝓞 F)) (hI : I ∈ idealAdmissibleFinset F c X) :
    1 ≤ (Ideal.absNorm I : ℝ) := by
  rw [mem_idealAdmissibleFinset] at hI
  have hne : I ≠ ⊥ := by
    simpa [Ideal.zero_eq_bot] using hI.1.ne_zero
  have hpos : 0 < Ideal.absNorm I :=
    Nat.pos_of_ne_zero fun h => hne (Ideal.absNorm_eq_zero_iff.mp h)
  exact_mod_cast hpos

theorem idealAdmissibleFinset_eq_empty_of_lt_one
    (F : Type) [Field F] [NumberField F] (c : Ideal (𝓞 F)) (X : ℝ)
    (hX : X < 1) : idealAdmissibleFinset F c X = ∅ := by
  ext I
  simp
  intro hI
  have h1 := one_le_absNorm_of_mem_idealAdmissibleFinset F c X I hI
  rw [mem_idealAdmissibleFinset] at hI
  linarith [hI.2.2]

theorem idealAdmissibleFinset_eq_singleton_of_one_le_of_lt_two
    (F : Type) [Field F] [NumberField F] (c : Ideal (𝓞 F)) (X : ℝ)
    (hX : 1 ≤ X) (hX2 : X < 2) : idealAdmissibleFinset F c X = {⊤} := by
  rw [Finset.eq_singleton_iff_unique_mem]
  constructor
  · rwa [top_mem_idealAdmissibleFinset_iff]
  · intro I hI
    have h1 := one_le_absNorm_of_mem_idealAdmissibleFinset F c X I hI
    rw [mem_idealAdmissibleFinset] at hI
    have h2 : (Ideal.absNorm I : ℝ) < 2 := lt_of_le_of_lt hI.2.2 hX2
    have h2n : Ideal.absNorm I < 2 := by exact_mod_cast h2
    have h1n : (1 : ℕ) ≤ Ideal.absNorm I := by exact_mod_cast h1
    have h5 : Ideal.absNorm I = 1 := by omega
    exact Ideal.absNorm_eq_one_iff.mp h5

theorem idealAdmissibleFinset_bot (F : Type) [Field F] [NumberField F] (X : ℝ) :
    idealAdmissibleFinset F ⊥ X = if 1 ≤ X then {⊤} else ∅ := by
  by_cases hX : 1 ≤ X
  · rw [if_pos hX]
    rw [Finset.eq_singleton_iff_unique_mem]
    constructor
    · rwa [top_mem_idealAdmissibleFinset_iff]
    · intro I hI
      rw [mem_idealAdmissibleFinset] at hI
      simpa using hI.2.1
  · rw [if_neg hX]
    ext I
    simp
    intro hI
    rw [mem_idealAdmissibleFinset] at hI
    have hItop : I = ⊤ := by simpa using hI.2.1
    rw [hItop] at hI
    exact hX (by simpa using hI.2.2)

theorem paperShell_bot_eq_empty (F : Type) [Field F] [NumberField F]
    (T : ℝ) (hT : 1 ≤ T) : paperShell F ⊥ T = ∅ := by
  rw [paperShell, idealAdmissibleFinset_bot, if_pos (by linarith : (1 : ℝ) ≤ 2 * T),
    Finset.filter_singleton]
  simp only [Ideal.absNorm_top, Nat.cast_one, if_neg (not_lt.mpr hT)]

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.DyadicNormBlocks
section






namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

noncomputable def idealDyadicBlock (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) : ℕ → Finset (Ideal (𝓞 F))
  | 0 => {⊤}
  | k + 1 => paperShell F c ((2 : ℝ) ^ k)

def dyadicScale : ℕ → ℝ
  | 0 => 1
  | k + 1 => (2 : ℝ) ^ k

noncomputable def clippedDyadicBlock (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (X : ℝ) (j : ℕ) : Finset (Ideal (𝓞 F)) :=
  idealDyadicBlock F c j ∩ idealAdmissibleFinset F c X

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.DyadicNormPartition
section







namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

private lemma absNorm_le_two_pow_of_mem_idealDyadicBlock
    (F : Type) [Field F] [NumberField F] (c : Ideal (𝓞 F))
    {j : ℕ} {I : Ideal (𝓞 F)} (h : I ∈ idealDyadicBlock F c j) :
    (Ideal.absNorm I : ℝ) ≤ (2 : ℝ) ^ j := by
  rcases j with _ | k
  · change I ∈ ({⊤} : Finset (Ideal (𝓞 F))) at h
    rw [Finset.mem_singleton] at h
    subst h
    simp
  · change I ∈ paperShell F c ((2 : ℝ) ^ k) at h
    obtain ⟨_, _, _, hup⟩ := (mem_paperShell F c ((2 : ℝ) ^ k) I).mp h
    rw [pow_succ']
    exact hup

private lemma absNorm_eq_one_of_mem_idealDyadicBlock_zero
    (F : Type) [Field F] [NumberField F] (c : Ideal (𝓞 F))
    {I : Ideal (𝓞 F)} (h : I ∈ idealDyadicBlock F c 0) :
    Ideal.absNorm I = 1 := by
  change I ∈ ({⊤} : Finset (Ideal (𝓞 F))) at h
  rw [Finset.mem_singleton] at h
  subst h
  simp

private lemma two_pow_pred_lt_absNorm_of_mem_idealDyadicBlock
    (F : Type) [Field F] [NumberField F] (c : Ideal (𝓞 F))
    {j : ℕ} (hj : j ≠ 0) {I : Ideal (𝓞 F)} (h : I ∈ idealDyadicBlock F c j) :
    (2 : ℝ) ^ (j - 1) < (Ideal.absNorm I : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  change I ∈ paperShell F c ((2 : ℝ) ^ k) at h
  obtain ⟨_, _, hlow, _⟩ := (mem_paperShell F c ((2 : ℝ) ^ k) I).mp h
  simpa using hlow

private lemma exists_dyadicBlock_of_mem_idealAdmissibleFinset
    (F : Type) [Field F] [NumberField F] (c : Ideal (𝓞 F)) (X : ℝ) (hX : 1 ≤ X)
    {I : Ideal (𝓞 F)} (hI : I ∈ idealAdmissibleFinset F c X) :
    ∃ j ≤ DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength X, I ∈ idealDyadicBlock F c j := by
  obtain ⟨hsf, hcop, hnorm⟩ := (mem_idealAdmissibleFinset F c X I).mp hI
  have hne : I ≠ ⊥ := hsf.ne_zero
  have hnat : Ideal.absNorm I ≠ 0 := fun h => hne (Ideal.absNorm_eq_zero_iff.mp h)
  have hpos : (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := by
    have : 1 ≤ Ideal.absNorm I := Nat.one_le_iff_ne_zero.mpr hnat
    exact_mod_cast this
  have hex : ∃ j : ℕ, (Ideal.absNorm I : ℝ) ≤ (2 : ℝ) ^ j :=
    ⟨DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength X,
      le_trans hnorm (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength_cover X)⟩
  have hmain : ∃ j : ℕ, (Ideal.absNorm I : ℝ) ≤ (2 : ℝ) ^ j ∧
      j ≤ DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength X ∧
      ∀ m < j, ¬ ((Ideal.absNorm I : ℝ) ≤ (2 : ℝ) ^ m) := by
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_, fun m hm => Nat.find_min hex hm⟩
    by_contra h
    exact Nat.find_min hex (Nat.lt_of_not_ge h)
      (le_trans hnorm (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength_cover X))
  obtain ⟨j, hspec, hjL, hjmin⟩ := hmain
  refine ⟨j, hjL, ?_⟩
  rcases j with _ | k
  · have hone : (Ideal.absNorm I : ℝ) = 1 := le_antisymm (by simpa using hspec) hpos
    have hnat1 : Ideal.absNorm I = 1 := by exact_mod_cast hone
    have htop : I = ⊤ := Ideal.absNorm_eq_one_iff.mp hnat1
    rw [htop]
    change (⊤ : Ideal (𝓞 F)) ∈ ({⊤} : Finset (Ideal (𝓞 F)))
    simp
  · have hlow : (2 : ℝ) ^ k < (Ideal.absNorm I : ℝ) :=
      lt_of_not_ge (hjmin k (Nat.lt_succ_self k))
    have hup : (Ideal.absNorm I : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
      rw [pow_succ'] at hspec
      exact hspec
    change I ∈ paperShell F c ((2 : ℝ) ^ k)
    exact (mem_paperShell F c ((2 : ℝ) ^ k) I).mpr ⟨hsf, hcop, hlow, hup⟩

theorem biUnion_clippedDyadicBlock (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (X : ℝ) (hX : 1 ≤ X) :
    (Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength X + 1)).biUnion
      (clippedDyadicBlock F c X) = idealAdmissibleFinset F c X := by
  apply Finset.Subset.antisymm
  · intro I hI
    rw [Finset.mem_biUnion] at hI
    obtain ⟨j, _, hIj⟩ := hI
    simp only [clippedDyadicBlock, Finset.mem_inter] at hIj
    exact hIj.2
  · intro I hI
    obtain ⟨j, hjL, hblk⟩ := exists_dyadicBlock_of_mem_idealAdmissibleFinset F c X hX hI
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjL), ?_⟩
    simp only [clippedDyadicBlock, Finset.mem_inter]
    exact ⟨hblk, hI⟩

theorem pairwiseDisjoint_clippedDyadicBlock (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (X : ℝ) (hX : 1 ≤ X) :
    Set.PairwiseDisjoint
      (↑(Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength X + 1)) : Set ℕ)
      (clippedDyadicBlock F c X) := by
  intro a _ b _ hab
  change Disjoint (clippedDyadicBlock F c X a) (clippedDyadicBlock F c X b)
  rw [Finset.disjoint_left]
  intro I hIa hIb
  simp only [clippedDyadicBlock, Finset.mem_inter] at hIa hIb
  obtain ⟨ha, _⟩ := hIa
  obtain ⟨hb, _⟩ := hIb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · subst ha0
      have h1 : Ideal.absNorm I = 1 := absNorm_eq_one_of_mem_idealDyadicBlock_zero F c ha
      have hbne : b ≠ 0 := by omega
      have h2 := two_pow_pred_lt_absNorm_of_mem_idealDyadicBlock F c hbne hb
      rw [h1] at h2
      have h2' : (2 : ℝ) ^ (b - 1) < 1 := by simpa using h2
      have hge : (1 : ℝ) ≤ (2 : ℝ) ^ (b - 1) := one_le_pow₀ (by norm_num)
      linarith
    · have hle : (Ideal.absNorm I : ℝ) ≤ (2 : ℝ) ^ a :=
        absNorm_le_two_pow_of_mem_idealDyadicBlock F c ha
      have hbne : b ≠ 0 := by omega
      have h2 := two_pow_pred_lt_absNorm_of_mem_idealDyadicBlock F c hbne hb
      have hp : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (b - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  · rcases Nat.eq_zero_or_pos b with hb0 | hbpos
    · subst hb0
      have h1 : Ideal.absNorm I = 1 := absNorm_eq_one_of_mem_idealDyadicBlock_zero F c hb
      have hane : a ≠ 0 := by omega
      have h2 := two_pow_pred_lt_absNorm_of_mem_idealDyadicBlock F c hane ha
      rw [h1] at h2
      have h2' : (2 : ℝ) ^ (a - 1) < 1 := by simpa using h2
      have hge : (1 : ℝ) ≤ (2 : ℝ) ^ (a - 1) := one_le_pow₀ (by norm_num)
      linarith
    · have hle : (Ideal.absNorm I : ℝ) ≤ (2 : ℝ) ^ b :=
        absNorm_le_two_pow_of_mem_idealDyadicBlock F c hb
      have hane : a ≠ 0 := by omega
      have h2 := two_pow_pred_lt_absNorm_of_mem_idealDyadicBlock F c hane ha
      have hp : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (a - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith

theorem dyadicScale_bounds (X : ℝ) (hX : 1 ≤ X) :
    ∀ j ∈ Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength X + 1),
      1 ≤ dyadicScale j ∧ dyadicScale j ≤ X := by
  intro j hj
  rw [Finset.mem_range] at hj
  rcases j with _ | k
  · refine ⟨le_refl 1, ?_⟩
    simpa [dyadicScale] using hX
  · have hk : k < DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength X := by omega
    have hlt : (2 : ℝ) ^ k < X := DedekindZetaZeroFree.LargeSieve.Vendor.pow_lt_of_lt_dyadicLength hX hk
    refine ⟨?_, le_of_lt hlt⟩
    show (1 : ℝ) ≤ (2 : ℝ) ^ k
    exact one_le_pow₀ (by norm_num)

theorem clippedDyadicBlock_subset_idealDyadicBlock
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (X : ℝ) (j : ℕ) :
    clippedDyadicBlock F c X j ⊆ idealDyadicBlock F c j := by
  intro I hI
  simp only [clippedDyadicBlock, Finset.mem_inter] at hI
  exact hI.1

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.BoundaryTerms.CutoffDifferencesAndDensityRows
section










noncomputable section
open scoped NumberField Classical NNReal
namespace DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryBound
variable {F : Type} [Field F] [NumberField F]
variable {c : Ideal (𝓞 F)}

def idealSize (F : Type) [Field F] [NumberField F] : Ideal (𝓞 F) →* (ℝ≥0) where
  toFun a := (Ideal.absNorm a : ℝ≥0)
  map_one' := by simp
  map_mul' a b := by simp

def pairCharacter (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (u v : Ideal (𝓞 F)) : Ideal (𝓞 F) →* ℂ where
  toFun a := (Q.χ u) a * star ((Q.χ v) a)
  map_one' := by
    simp only [Ideal.one_eq_top, (Q.χ u).map_top', (Q.χ v).map_top', star_one, mul_one]
  map_mul' a b := by
    simp only [(Q.χ u).map_mul', (Q.χ v).map_mul', star_mul]
    ring

def cutoffBase (q d : Ideal (𝓞 F)) (K : ℝ) : Finset (Ideal (𝓞 F)) :=
  idealAdmissibleFinset F (q * d) K

def quotientColumns (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (q d : Ideal (𝓞 F)) (N : ℝ) (g : Q.G) : Finset (Ideal (𝓞 F)) :=
  (idealAdmissibleFinset F q (2 * N / (Ideal.absNorm d : ℝ))).filter
    (fun u => u ⊔ d = ⊤ ∧ d * u ∈ paperShell F c N ∧ Q.cls (d * u) = g)

def cutoffDifference (q d : Ideal (𝓞 F)) (K : ℝ)
    (χ : Ideal (𝓞 F) →* ℂ) : ℂ :=
  let H := cutoffBase q d K
  Vendor.CutoffDifference.divisorCutoffSum (idealSize F) χ K H d *
      Vendor.CutoffDifference.moebiusDivisorSum (idealSize F) χ d -
    Vendor.CutoffDifference.baseCutoffSum (idealSize F) χ K H *
      (Vendor.CutoffDifference.density (idealSize F) d : ℂ)

def cancelledMainTerms (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (W : ℝ → ℝ) (kappa : ℂ)
    (M N K : ℝ) (d : Ideal (𝓞 F)) (g : Q.G)
    (lam : Ideal (𝓞 F) → ℂ) : ℂ :=
  kappa * (Real.sqrt M : ℂ) *
    ((∫ t in Set.Ioi (0 : ℝ), W (t ^ 2)) : ℂ) *
    ∑ u ∈ quotientColumns Q q d N g, ∑ v ∈ quotientColumns Q q d N g,
      if u ⊔ v = ⊤ ∧ u * v ≠ ⊤ then
        lam (d * u) * star (lam (d * v)) *
          (Vendor.CutoffDifference.density (idealSize F) (q * u * v) : ℂ) *
          cutoffDifference q d K (pairCharacter Q u v)
      else 0

def shellPrefixEnvelope (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (X Y : ℝ) : ℝ :=
  ((Vendor.dyadicLength (2 * Y) + 1 : ℕ) : ℝ) *
    (1 + X + Y +
      ∑ i ∈ Finset.range (Vendor.dyadicLength X),
        ∑ j ∈ Finset.range (Vendor.dyadicLength (2 * Y)),
          B1 F c Q ((2 : ℝ) ^ j) ((2 : ℝ) ^ i))

def densityRow (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (q d : Ideal (𝓞 F)) (N : ℝ) (g : Q.G)
    (lam : Ideal (𝓞 F) → ℂ) (b : Ideal (𝓞 F)) : ℂ :=
  ∑ u ∈ quotientColumns Q q d N g, ∑ v ∈ quotientColumns Q q d N g,
    if u ⊔ v = ⊤ ∧ u * v ≠ ⊤ then
      lam (d * u) * star (lam (d * v)) *
        (Vendor.CutoffDifference.density (idealSize F) (q * u * v) : ℂ) *
        pairCharacter Q u v b
    else 0

def collectedBoundary (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (q d : Ideal (𝓞 F)) (N K : ℝ) (g : Q.G)
    (lam : Ideal (𝓞 F) → ℂ) : ℂ :=
  ∑ b ∈ Vendor.CutoffDifference.boundaryElements (cutoffBase q d K) d,
    (Vendor.CutoffDifference.boundaryCoefficient (idealSize F) K
      (cutoffBase q d K) d b : ℂ) /
      (Real.sqrt (Ideal.absNorm b : ℝ) : ℂ) * densityRow Q q d N g lam b

def squarefreeRows (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (q d : Ideal (𝓞 F)) (X N : ℝ) (g : Q.G)
    (lam : Ideal (𝓞 F) → ℂ) : ℝ :=
  ∑ t ∈ Vendor.CutoffDifference.divisors d,
    ∑ a ∈ idealAdmissibleFinset F q X,
      ‖densityRow Q q d N g lam (a * t ^ 2)‖

end DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryBound

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.DyadicUnitBlockBounds
section







namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]

private theorem sum_norm_sq_le_card_mul (S : Finset (Ideal (𝓞 F)))
    (f : Ideal (𝓞 F) → ℂ) :
    ‖∑ i ∈ S, f i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ S, f i‖ ≤ ∑ i ∈ S, ‖f i‖ := norm_sum_le _ _
  have h2 : (∑ i ∈ S, ‖f i‖) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖f i‖ ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
    simpa using this
  calc ‖∑ i ∈ S, f i‖ ^ 2 ≤ (∑ i ∈ S, ‖f i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

private theorem squarefree_top_ideal : Squarefree (⊤ : Ideal (𝓞 F)) := by
  have h : (⊤ : Ideal (𝓞 F)) = 1 := Ideal.one_eq_top.symm
  rw [h]
  exact squarefree_one

private theorem unit_row_bound (c : Ideal (𝓞 F))
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c) (S : Finset (Ideal (𝓞 F)))
    (lam : Ideal (𝓞 F) → ℂ) :
    (∑ _a ∈ ({⊤} : Finset (Ideal (𝓞 F))),
      ‖∑ b ∈ S, lam b * (Q.χ b) _a‖ ^ 2) ≤
      (S.card : ℝ) * ∑ b ∈ S, ‖lam b‖ ^ 2 := by
  rw [Finset.sum_singleton]
  have h : (∑ b ∈ S, lam b * (Q.χ b) ⊤) = ∑ b ∈ S, lam b := by
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [show (Q.χ b) ⊤ = 1 from (Q.χ b).map_top', mul_one]
  rw [h]
  exact sum_norm_sq_le_card_mul S lam

private theorem unit_column_bound (c : Ideal (𝓞 F))
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c) (S : Finset (Ideal (𝓞 F)))
    (lam : Ideal (𝓞 F) → ℂ) :
    (∑ a ∈ S, ‖∑ _b ∈ ({⊤} : Finset (Ideal (𝓞 F))), lam _b * (Q.χ _b) a‖ ^ 2) ≤
      (S.card : ℝ) * ‖lam ⊤‖ ^ 2 := by
  have hbound : ∀ a ∈ S,
      ‖∑ _b ∈ ({⊤} : Finset (Ideal (𝓞 F))), lam _b * (Q.χ _b) a‖ ^ 2 ≤ ‖lam ⊤‖ ^ 2 := by
    intro a _
    rw [Finset.sum_singleton, norm_mul, mul_pow]
    have h1 : ‖(Q.χ ⊤) a‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (quadraticFamily_norm_le_one Q squarefree_top_ideal (by simp) a)
    calc ‖lam ⊤‖ ^ 2 * ‖(Q.χ ⊤) a‖ ^ 2 ≤ ‖lam ⊤‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = ‖lam ⊤‖ ^ 2 := mul_one _
  calc (∑ a ∈ S, ‖∑ _b ∈ ({⊤} : Finset (Ideal (𝓞 F))), lam _b * (Q.χ _b) a‖ ^ 2)
      ≤ ∑ _a ∈ S, ‖lam ⊤‖ ^ 2 := Finset.sum_le_sum hbound
    _ = (S.card : ℝ) * ‖lam ⊤‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]

private theorem dyadicBlock_card_le (c : Ideal (𝓞 F)) (A : ℝ) (hA : 1 ≤ A)
    (hcount : ∀ X : ℝ, 1 ≤ X → ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F X).card : ℝ) ≤ A * X)
    (j : ℕ) :
    ((idealDyadicBlock F c j).card : ℝ) ≤ A * (2 * dyadicScale j) := by
  match j with
  | 0 =>
    simp only [idealDyadicBlock, dyadicScale, Finset.card_singleton, Nat.cast_one]
    nlinarith
  | k + 1 =>
    simp only [idealDyadicBlock, dyadicScale]
    have h2 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
      have h : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      linarith
    have hle : (paperShell F c ((2 : ℝ) ^ k)).card ≤
        (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F (2 * 2 ^ k)).card := by
      refine Finset.card_le_card ?_
      intro I hI
      rw [paperShell, idealAdmissibleFinset] at hI
      simp only [Finset.mem_filter] at hI
      exact hI.1.1
    calc ((paperShell F c ((2 : ℝ) ^ k)).card : ℝ)
        ≤ ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F (2 * 2 ^ k)).card : ℝ) := by exact_mod_cast hle
      _ ≤ A * (2 * 2 ^ k) := hcount _ h2

private theorem unit_error_factor (C A δ s t : ℝ) (hC : 0 ≤ C) (hA : 1 ≤ A)
    (hδ : 0 ≤ δ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    A * (2 * s) ≤ (C + 2 * A + 1) * (s * t) ^ δ * (s + t) := by
  have hK : 0 ≤ C + 2 * A + 1 := by linarith
  have hK2 : 2 * A ≤ C + 2 * A + 1 := by linarith
  have hs0 : 0 ≤ s := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hst : (1 : ℝ) ≤ s * t := by nlinarith
  have hpow : (1 : ℝ) ≤ (s * t) ^ δ := Real.one_le_rpow hst hδ
  have hpow0 : 0 ≤ (s * t) ^ δ := by linarith
  have hsum : s ≤ s + t := by linarith
  calc A * (2 * s) = 2 * A * s := by ring
    _ ≤ (C + 2 * A + 1) * s := mul_le_mul_of_nonneg_right hK2 hs0
    _ ≤ (C + 2 * A + 1) * ((s * t) ^ δ * s) := by
        have h1 : s ≤ (s * t) ^ δ * s := by
          calc s = 1 * s := (one_mul s).symm
            _ ≤ (s * t) ^ δ * s := mul_le_mul_of_nonneg_right hpow hs0
        exact mul_le_mul_of_nonneg_left h1 hK
    _ ≤ (C + 2 * A + 1) * ((s * t) ^ δ * (s + t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hpow0) hK
    _ = (C + 2 * A + 1) * (s * t) ^ δ * (s + t) := by ring

private theorem shell_constant_le (C A δ m n E : ℝ) (hC : 0 ≤ C) (hA : 1 ≤ A)
    (hδ : 0 ≤ δ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hE : 0 ≤ E) :
    C * (m * n) ^ δ * (m + n) * E ≤ (C + 2 * A + 1) * (m * n) ^ δ * (m + n) * E := by
  have hK : C ≤ C + 2 * A + 1 := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hmn0 : 0 ≤ m * n := mul_nonneg hm0 hn0
  have hpow0 : 0 ≤ (m * n) ^ δ := Real.rpow_nonneg hmn0 δ
  have hsum0 : 0 ≤ m + n := by linarith
  have h1 : C * (m * n) ^ δ ≤ (C + 2 * A + 1) * (m * n) ^ δ :=
    mul_le_mul_of_nonneg_right hK hpow0
  have h2 : C * (m * n) ^ δ * (m + n) ≤ (C + 2 * A + 1) * (m * n) ^ δ * (m + n) :=
    mul_le_mul_of_nonneg_right h1 hsum0
  exact mul_le_mul_of_nonneg_right h2 hE

private theorem both_unit_arith (C A δ E : ℝ) (hC : 0 ≤ C) (hA : 1 ≤ A) (hE : 0 ≤ E) :
    E ≤ (C + 2 * A + 1) * (1 * 1) ^ δ * (1 + 1) * E := by
  have h1 : (1 : ℝ) ≤ (C + 2 * A + 1) * (1 * 1) ^ δ * (1 + 1) := by
    have hp : (1 * 1 : ℝ) ^ δ = 1 := by rw [one_mul, Real.one_rpow]
    rw [hp]
    nlinarith
  calc E = 1 * E := (one_mul E).symm
    _ ≤ (C + 2 * A + 1) * (1 * 1) ^ δ * (1 + 1) * E := mul_le_mul_of_nonneg_right h1 hE

theorem unit_block_extension_constant_nonneg
    (C A : ℝ) (hC : 0 ≤ C) (hA : 1 ≤ A) :
    0 ≤ C + 2 * A + 1 := by
  linarith

theorem unit_block_extension
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (𝓕 : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (δ : ℝ) (hδ : 0 ≤ δ) (C : ℝ) (hC : 0 ≤ C) (A : ℝ) (hA : 1 ≤ A)
    (hcount : ∀ X : ℝ, 1 ≤ X →
      ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F X).card : ℝ) ≤ A * X)
    (hshell : ∀ M N : ℝ, 1 ≤ M → 1 ≤ N → ∀ lam : Ideal (𝓞 F) → ℂ,
      (∑ a ∈ paperShell F c M,
        ‖∑ b ∈ paperShell F c N, lam b * (𝓕.χ b) a‖ ^ 2) ≤
      C * (M * N) ^ δ * (M + N) *
        ∑ b ∈ paperShell F c N, ‖lam b‖ ^ 2) :
    ∀ i j : ℕ, ∀ lam : Ideal (𝓞 F) → ℂ,
      (∑ a ∈ idealDyadicBlock F c i,
        ‖∑ b ∈ idealDyadicBlock F c j, lam b * (𝓕.χ b) a‖ ^ 2) ≤
      (C + 2 * A + 1) * (dyadicScale i * dyadicScale j) ^ δ *
        (dyadicScale i + dyadicScale j) *
        ∑ b ∈ idealDyadicBlock F c j, ‖lam b‖ ^ 2 := by
  intro i j lam
  rcases i with _ | k
  · rcases j with _ | l
    ·
      simp only [idealDyadicBlock, dyadicScale, Finset.sum_singleton]
      rw [show (𝓕.χ ⊤) ⊤ = 1 from (𝓕.χ ⊤).map_top', mul_one]
      exact both_unit_arith C A δ _ hC hA (sq_nonneg _)
    ·
      simp only [idealDyadicBlock, dyadicScale]
      have hE : 0 ≤ ∑ b ∈ paperShell F c ((2 : ℝ) ^ l), ‖lam b‖ ^ 2 :=
        Finset.sum_nonneg (fun b _ => sq_nonneg _)
      have hcard := dyadicBlock_card_le c A hA hcount (l + 1)
      simp only [idealDyadicBlock, dyadicScale] at hcard
      have hfac := unit_error_factor C A δ ((2 : ℝ) ^ l) 1 hC hA hδ
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by norm_num)
      refine le_trans (unit_row_bound c 𝓕 (paperShell F c ((2 : ℝ) ^ l)) lam) ?_
      refine le_trans (mul_le_mul_of_nonneg_right hcard hE) ?_
      refine le_trans (mul_le_mul_of_nonneg_right hfac hE) ?_
      exact le_of_eq (by rw [mul_one, one_mul, add_comm (1 : ℝ) ((2 : ℝ) ^ l)])
  · rcases j with _ | l
    ·
      simp only [idealDyadicBlock, dyadicScale]
      have hE : 0 ≤ ‖lam ⊤‖ ^ 2 := sq_nonneg _
      have hcard := dyadicBlock_card_le c A hA hcount (k + 1)
      simp only [idealDyadicBlock, dyadicScale] at hcard
      have hfac := unit_error_factor C A δ ((2 : ℝ) ^ k) 1 hC hA hδ
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by norm_num)
      refine le_trans (unit_column_bound c 𝓕 (paperShell F c ((2 : ℝ) ^ k)) lam) ?_
      refine le_trans (mul_le_mul_of_nonneg_right hcard hE) ?_
      refine le_trans (mul_le_mul_of_nonneg_right hfac hE) ?_
      exact le_of_eq (by rw [Finset.sum_singleton])
    ·
      simp only [idealDyadicBlock, dyadicScale, one_mul, mul_one]
      refine le_trans (hshell ((2 : ℝ) ^ k) ((2 : ℝ) ^ l)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) lam) ?_
      exact shell_constant_le C A δ ((2 : ℝ) ^ k) ((2 : ℝ) ^ l) _
        hC hA hδ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        (Finset.sum_nonneg (fun b _ => sq_nonneg _))

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.GlobalEstimatesFromShells
section









namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

theorem global_from_shell_bounds
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (𝓕 : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (A : ℝ) (hA : 1 ≤ A)
    (hcount : ∀ X : ℝ, 1 ≤ X →
      ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F X).card : ℝ) ≤ A * X)
    (hshell : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ M N : ℝ, 1 ≤ M → 1 ≤ N → ∀ lam : Ideal (𝓞 F) → ℂ,
        (∑ a ∈ paperShell F c M,
          ‖∑ b ∈ paperShell F c N, lam b * (𝓕.χ b) a‖ ^ 2) ≤
        C * (M * N) ^ δ * (M + N) *
          ∑ b ∈ paperShell F c N, ‖lam b‖ ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 ≤ D ∧
      ∀ M N : ℝ, 1 ≤ M → 1 ≤ N → ∀ lam : Ideal (𝓞 F) → ℂ,
        (∑ a ∈ idealAdmissibleFinset F c M,
          ‖∑ b ∈ idealAdmissibleFinset F c N, lam b * (𝓕.χ b) a‖ ^ 2) ≤
        D * (M * N) ^ ε * (M + N) *
          ∑ b ∈ idealAdmissibleFinset F c N, ‖lam b‖ ^ 2 := by
  intro ε hε
  have hη : 0 < ε / 2 := by linarith
  have hηle : 0 ≤ ε / 2 := hη.le
  obtain ⟨C, hC, hshellC⟩ := hshell (ε / 2) hη
  have hC' : 0 ≤ C + 2 * A + 1 := unit_block_extension_constant_nonneg C A hC hA
  set k : ℝ := 2 + 1 / ((ε / 2) * Real.log 2) with hkdef
  have hk : 0 < k := by rw [hkdef]; exact DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength_small_power_constant_pos hη
  refine ⟨(C + 2 * A + 1) * k ^ 2, mul_nonneg hC' (sq_nonneg k), ?_⟩
  intro M N hM hN lam
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hMN0 : 0 < M * N := mul_pos hM0 hN0
  have hub := unit_block_extension F c 𝓕 (ε / 2) hηle C hC A hA hcount hshellC
  have henergy_nn : 0 ≤ ∑ b ∈ idealAdmissibleFinset F c N, ‖lam b‖ ^ 2 :=
    Finset.sum_nonneg fun b _ => sq_nonneg _
  have hBbig_nn : 0 ≤ (C + 2 * A + 1) * ((M * N) ^ (ε / 2)) * (M + N) :=
    mul_nonneg (mul_nonneg hC' (Real.rpow_nonneg hMN0.le _)) (by linarith)
  have hblock : ∀ i ∈ Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength M + 1),
      ∀ j ∈ Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength N + 1),
      ∑ a ∈ clippedDyadicBlock F c M i,
        ‖∑ b ∈ clippedDyadicBlock F c N j, lam b * (𝓕.χ b) a‖ ^ 2 ≤
      ((C + 2 * A + 1) * ((M * N) ^ (ε / 2)) * (M + N)) *
        ∑ b ∈ clippedDyadicBlock F c N j, ‖lam b‖ ^ 2 := by
    intro i hi j hj
    obtain ⟨hmi1, hmiM⟩ := dyadicScale_bounds M hM i hi
    obtain ⟨hnj1, hnjN⟩ := dyadicScale_bounds N hN j hj
    have hmi0 : 0 ≤ dyadicScale i := by linarith
    have hnj0 : 0 ≤ dyadicScale j := by linarith
    have hB'nn : 0 ≤ (C + 2 * A + 1) * (dyadicScale i * dyadicScale j) ^ (ε / 2) *
        (dyadicScale i + dyadicScale j) :=
      mul_nonneg (mul_nonneg hC' (Real.rpow_nonneg (mul_nonneg hmi0 hnj0) _))
        (by linarith)
    have hsub := DedekindZetaZeroFree.LargeSieve.Vendor.finite_subrange_bound
      (idealDyadicBlock F c i) (clippedDyadicBlock F c M i)
      (idealDyadicBlock F c j) (clippedDyadicBlock F c N j)
      (clippedDyadicBlock_subset_idealDyadicBlock F c M i)
      (clippedDyadicBlock_subset_idealDyadicBlock F c N j)
      (fun b a => (𝓕.χ b) a)
      ((C + 2 * A + 1) * (dyadicScale i * dyadicScale j) ^ (ε / 2) *
        (dyadicScale i + dyadicScale j)) hB'nn (hub i j)
    have hBle : (C + 2 * A + 1) * (dyadicScale i * dyadicScale j) ^ (ε / 2) *
        (dyadicScale i + dyadicScale j) ≤
        (C + 2 * A + 1) * ((M * N) ^ (ε / 2)) * (M + N) := by
      have hmn : dyadicScale i * dyadicScale j ≤ M * N :=
        mul_le_mul hmiM hnjN hnj0 hM0.le
      have hpow : (dyadicScale i * dyadicScale j) ^ (ε / 2) ≤ (M * N) ^ (ε / 2) :=
        Real.rpow_le_rpow (mul_nonneg hmi0 hnj0) hmn hηle
      have hsum : dyadicScale i + dyadicScale j ≤ M + N := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hC') hsum (by linarith)
        (mul_nonneg hC' (Real.rpow_nonneg hMN0.le _))
    exact le_trans (hsub lam)
      (mul_le_mul_of_nonneg_right hBle (Finset.sum_nonneg fun b _ => sq_nonneg _))
  have hpart := DedekindZetaZeroFree.LargeSieve.Vendor.finite_partition_quadratic_bound
    (idealAdmissibleFinset F c M) (idealAdmissibleFinset F c N)
    (Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength M + 1))
    (Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength N + 1))
    (clippedDyadicBlock F c M) (clippedDyadicBlock F c N)
    (biUnion_clippedDyadicBlock F c M hM).symm (biUnion_clippedDyadicBlock F c N hN).symm
    (pairwiseDisjoint_clippedDyadicBlock F c M hM)
    (pairwiseDisjoint_clippedDyadicBlock F c N hN)
    (fun b a => (𝓕.χ b) a) lam
    ((C + 2 * A + 1) * ((M * N) ^ (ε / 2)) * (M + N)) hBbig_nn hblock
  have hcM : ((Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength M + 1)).card : ℝ) ≤
      k * M ^ (ε / 2) := by
    rw [Finset.card_range, hkdef]
    push_cast
    exact DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength_small_power hη hM
  have hcN : ((Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength N + 1)).card : ℝ) ≤
      k * N ^ (ε / 2) := by
    rw [Finset.card_range, hkdef]
    push_cast
    exact DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength_small_power hη hN
  have hcard : ((Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength M + 1)).card : ℝ) *
      ((Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength N + 1)).card : ℝ) ≤
      k ^ 2 * (M * N) ^ (ε / 2) := by
    have h1 : ((Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength M + 1)).card : ℝ) *
        ((Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength N + 1)).card : ℝ) ≤
        (k * M ^ (ε / 2)) * (k * N ^ (ε / 2)) :=
      mul_le_mul hcM hcN (Nat.cast_nonneg _) (mul_nonneg hk.le (Real.rpow_nonneg hM0.le _))
    have h2 : (k * M ^ (ε / 2)) * (k * N ^ (ε / 2)) = k ^ 2 * (M * N) ^ (ε / 2) := by
      rw [Real.mul_rpow hM0.le hN0.le]
      ring
    exact h1.trans h2.le
  have hfinal : ((Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength M + 1)).card : ℝ) *
      ((Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength N + 1)).card : ℝ) *
      ((C + 2 * A + 1) * ((M * N) ^ (ε / 2)) * (M + N)) ≤
      (C + 2 * A + 1) * k ^ 2 * (M * N) ^ ε * (M + N) := by
    have h1 := mul_le_mul_of_nonneg_right hcard hBbig_nn
    have h2 : k ^ 2 * (M * N) ^ (ε / 2) *
        ((C + 2 * A + 1) * ((M * N) ^ (ε / 2)) * (M + N)) =
        (C + 2 * A + 1) * k ^ 2 * ((M * N) ^ (ε / 2) * (M * N) ^ (ε / 2)) *
          (M + N) := by
      ring
    have h3 : (M * N) ^ (ε / 2) * (M * N) ^ (ε / 2) = (M * N) ^ ε := by
      rw [← Real.rpow_add hMN0 (ε / 2) (ε / 2)]
      congr 1
      ring
    calc ((Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength M + 1)).card : ℝ) *
          ((Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength N + 1)).card : ℝ) *
          ((C + 2 * A + 1) * ((M * N) ^ (ε / 2)) * (M + N))
        ≤ k ^ 2 * (M * N) ^ (ε / 2) *
            ((C + 2 * A + 1) * ((M * N) ^ (ε / 2)) * (M + N)) := h1
      _ = (C + 2 * A + 1) * k ^ 2 * ((M * N) ^ (ε / 2) * (M * N) ^ (ε / 2)) *
            (M + N) := h2
      _ = (C + 2 * A + 1) * k ^ 2 * (M * N) ^ ε * (M + N) := by rw [h3]
  calc ∑ a ∈ idealAdmissibleFinset F c M,
        ‖∑ b ∈ idealAdmissibleFinset F c N, lam b * (𝓕.χ b) a‖ ^ 2
      ≤ ((Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength M + 1)).card : ℝ) *
          ((Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength N + 1)).card : ℝ) *
          ((C + 2 * A + 1) * ((M * N) ^ (ε / 2)) * (M + N)) *
          ∑ b ∈ idealAdmissibleFinset F c N, ‖lam b‖ ^ 2 := hpart
    _ ≤ (C + 2 * A + 1) * k ^ 2 * (M * N) ^ ε * (M + N) *
          ∑ b ∈ idealAdmissibleFinset F c N, ‖lam b‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hfinal henergy_nn

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.Analysis.FinitePartitionQuadraticBounds
section






namespace DedekindZetaZeroFree.LargeSieve.Sieve.SplitPrefixEnvelope

open scoped Classical

theorem finite_partition_quadratic_bound
    {ι κ A B : Type*} [DecidableEq A] [DecidableEq B]
    (I : Finset ι) (J : Finset κ) (R : Finset A) (S : Finset B)
    (RB : ι → Finset A) (SB : κ → Finset B)
    (hR : I.biUnion RB = R) (hS : J.biUnion SB = S)
    (hRd : Set.PairwiseDisjoint (↑I : Set ι) RB)
    (hSd : Set.PairwiseDisjoint (↑J : Set κ) SB)
    (K : B → A → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hloc : ∀ i ∈ I, ∀ j ∈ J, ∀ lam : B → ℂ,
      ∑ a ∈ RB i, ‖∑ b ∈ SB j, lam b * K b a‖ ^ 2 ≤
        L * ∑ b ∈ SB j, ‖lam b‖ ^ 2) (lam : B → ℂ) :
    ∑ a ∈ R, ‖∑ b ∈ S, lam b * K b a‖ ^ 2 ≤
      (I.card : ℝ) * (J.card : ℝ) * L * ∑ b ∈ S, ‖lam b‖ ^ 2 := by
  classical

  have hcolsum : ∀ a, (∑ b ∈ S, lam b * K b a) = ∑ j ∈ J, ∑ b ∈ SB j, lam b * K b a := by
    intro a
    rw [← hS, Finset.sum_biUnion hSd]

  have hpoint : ∀ a ∈ R, ‖∑ b ∈ S, lam b * K b a‖ ^ 2 ≤
      (J.card : ℝ) * ∑ j ∈ J, ‖∑ b ∈ SB j, lam b * K b a‖ ^ 2 := by
    intro a _
    rw [hcolsum a]
    calc ‖∑ j ∈ J, ∑ b ∈ SB j, lam b * K b a‖ ^ 2
        ≤ (∑ j ∈ J, ‖∑ b ∈ SB j, lam b * K b a‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le J _) 2
      _ ≤ (J.card : ℝ) * ∑ j ∈ J, ‖∑ b ∈ SB j, lam b * K b a‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq

  have hfactor : (∑ i ∈ I, ∑ a ∈ RB i,
        (J.card : ℝ) * ∑ j ∈ J, ‖∑ b ∈ SB j, lam b * K b a‖ ^ 2)
      = (J.card : ℝ) * ∑ i ∈ I, ∑ a ∈ RB i,
          ∑ j ∈ J, ‖∑ b ∈ SB j, lam b * K b a‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]

  have hcollapse : (∑ i ∈ I, ∑ j ∈ J, L * (∑ b ∈ SB j, ‖lam b‖ ^ 2))
      = (I.card : ℝ) * (L * ∑ b ∈ S, ‖lam b‖ ^ 2) := by
    have hY : (∑ j ∈ J, ∑ b ∈ SB j, ‖lam b‖ ^ 2) = ∑ b ∈ S, ‖lam b‖ ^ 2 := by
      rw [← hS]
      exact (Finset.sum_biUnion hSd).symm
    calc ∑ i ∈ I, ∑ j ∈ J, L * (∑ b ∈ SB j, ‖lam b‖ ^ 2)
        = ∑ i ∈ I, L * (∑ j ∈ J, ∑ b ∈ SB j, ‖lam b‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ =>
            (Finset.mul_sum J (fun j => ∑ b ∈ SB j, ‖lam b‖ ^ 2) L).symm
      _ = (I.card : ℝ) * (L * (∑ j ∈ J, ∑ b ∈ SB j, ‖lam b‖ ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (I.card : ℝ) * (L * ∑ b ∈ S, ‖lam b‖ ^ 2) := by rw [hY]
  calc ∑ a ∈ R, ‖∑ b ∈ S, lam b * K b a‖ ^ 2
      = ∑ i ∈ I, ∑ a ∈ RB i, ‖∑ b ∈ S, lam b * K b a‖ ^ 2 := by
        rw [← hR, Finset.sum_biUnion hRd]
    _ ≤ ∑ i ∈ I, ∑ a ∈ RB i,
          (J.card : ℝ) * ∑ j ∈ J, ‖∑ b ∈ SB j, lam b * K b a‖ ^ 2 := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun a ha => ?_
        exact hpoint a (by rw [← hR]; exact Finset.mem_biUnion.mpr ⟨i, hi, ha⟩)
    _ = (J.card : ℝ) * ∑ i ∈ I, ∑ a ∈ RB i,
          ∑ j ∈ J, ‖∑ b ∈ SB j, lam b * K b a‖ ^ 2 := hfactor
    _ = (J.card : ℝ) * ∑ i ∈ I, ∑ j ∈ J, ∑ a ∈ RB i,
          ‖∑ b ∈ SB j, lam b * K b a‖ ^ 2 := by
        congr 1
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ (J.card : ℝ) * ∑ i ∈ I, ∑ j ∈ J, L * (∑ b ∈ SB j, ‖lam b‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hloc i hi j hj lam
    _ = (J.card : ℝ) * ((I.card : ℝ) * (L * ∑ b ∈ S, ‖lam b‖ ^ 2)) := by
        rw [hcollapse]
    _ = (I.card : ℝ) * (J.card : ℝ) * L * (∑ b ∈ S, ‖lam b‖ ^ 2) := by ring

end DedekindZetaZeroFree.LargeSieve.Sieve.SplitPrefixEnvelope

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.NonzeroMultiplesEquivalence
section






namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

@[simp]
theorem nonzero_bottom_multiples_eq_empty (F : Type*) [Field F] [NumberField F] :
    {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ (⊥ : Ideal (𝓞 F)) ∣ I} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro I ⟨hI, hdvd⟩
  exact hI (zero_dvd_iff.mp hdvd)

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.CoprimeAndFiniteScaledSummation
section








section

noncomputable section
open scoped NumberField Classical ContDiff BigOperators

namespace DedekindZetaZeroFree.LargeSieve.PoissonCoprimeExact

theorem finite_scaled_principalPoisson
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hcompact : HasCompactSupport h)
    (X : ℝ) (hX : 0 < X) (D : Finset (Ideal (𝓞 F)))
    (hD : ∀ d ∈ D, d ≠ ⊥) (a : Ideal (𝓞 F) → ℂ) :
    let T : ℝ → ℂ := fun x => if 0 < x then
      mellinInv 2 (fun s =>
        (principalDiscriminant F : ℂ) ^ (s - 1 / 2) *
        Complex.Gammaℂ s ^ principalComplexPlaces F *
        (Complex.Gammaℂ (1 - s))⁻¹ ^ (principalComplexPlaces F - 1) *
        Vendor.originMellinQ h (1 - s)) x else 0
    let α := principalPoleCoefficient F hF
    let κ := α / ((Real.sqrt (principalDiscriminant F) : ℂ) *
      Complex.Gammaℂ 1 ^ principalComplexPlaces F)
    let z0 : ℂ := if principalComplexPlaces F = 1 then -α / 2 else 0
    (∑ d ∈ D, a d *
      (∑ᶠ I : Ideal (𝓞 F), if I = ⊥ then 0 else
        h ((Ideal.absNorm I : ℝ) / (X / (Ideal.absNorm d : ℝ))))) =
      κ * (X : ℂ) * Vendor.originMellinH h 1 *
        (∑ d ∈ D, a d / (Ideal.absNorm d : ℂ)) +
      z0 * h 0 * (∑ d ∈ D, a d) +
      ∑ d ∈ D, a d * ((X : ℂ) / (Ideal.absNorm d : ℂ)) *
        (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
          T (X * (Ideal.absNorm I : ℝ) / (Ideal.absNorm d : ℝ))) := by
  dsimp only
  set T : ℝ → ℂ := (fun x => if 0 < x then
      mellinInv 2 (fun s =>
        (principalDiscriminant F : ℂ) ^ (s - 1 / 2) *
        Complex.Gammaℂ s ^ principalComplexPlaces F *
        (Complex.Gammaℂ (1 - s))⁻¹ ^ (principalComplexPlaces F - 1) *
        Vendor.originMellinQ h (1 - s)) x else 0)
  set α := principalPoleCoefficient F hF with hα
  set κ := α / ((Real.sqrt (principalDiscriminant F) : ℂ) *
      Complex.Gammaℂ 1 ^ principalComplexPlaces F) with hκ
  set z0 : ℂ := (if principalComplexPlaces F = 1 then -α / 2 else 0) with hz0
  have key : ∀ d ∈ D,
      a d * (∑ᶠ I : Ideal (𝓞 F), if I = ⊥ then 0 else
        h ((Ideal.absNorm I : ℝ) / (X / (Ideal.absNorm d : ℝ)))) =
      κ * (X : ℂ) * Vendor.originMellinH h 1 * (a d / (Ideal.absNorm d : ℂ)) +
      z0 * h 0 * a d +
      a d * ((X : ℂ) / (Ideal.absNorm d : ℂ)) *
        (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
          T (X * (Ideal.absNorm I : ℝ) / (Ideal.absNorm d : ℝ))) := by
    intro d hd
    have hdpos : (0 : ℝ) < (Ideal.absNorm d : ℝ) := by
      have hne : Ideal.absNorm d ≠ 0 := by
        rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hD d hd
      exact_mod_cast Nat.pos_of_ne_zero hne
    have hpp := principalPoisson F hF h hh hcompact
      (X / (Ideal.absNorm d : ℝ)) (div_pos hX hdpos)
    dsimp only at hpp
    obtain ⟨-, -, hmain⟩ := hpp
    rw [← hα] at hmain
    have h1 : ((X / (Ideal.absNorm d : ℝ) : ℝ) : ℂ) =
        (X : ℂ) / (Ideal.absNorm d : ℂ) := by push_cast; ring
    have h2 : ∀ I : Ideal (𝓞 F),
        (X / (Ideal.absNorm d : ℝ)) * (Ideal.absNorm I : ℝ) =
          X * (Ideal.absNorm I : ℝ) / (Ideal.absNorm d : ℝ) := by
      intro I; ring
    have htsum : (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
          (if 0 < (X / (Ideal.absNorm d : ℝ)) * (Ideal.absNorm I : ℝ) then
            mellinInv 2 (fun s =>
              (principalDiscriminant F : ℂ) ^ (s - 1 / 2) *
              Complex.Gammaℂ s ^ principalComplexPlaces F *
              (Complex.Gammaℂ (1 - s))⁻¹ ^ (principalComplexPlaces F - 1) *
              Vendor.originMellinQ h (1 - s))
              ((X / (Ideal.absNorm d : ℝ)) * (Ideal.absNorm I : ℝ)) else 0)) =
        (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
          T (X * (Ideal.absNorm I : ℝ) / (Ideal.absNorm d : ℝ))) := by
      apply tsum_congr; intro I
      by_cases hI : I = ⊥
      · simp [hI]
      · simp only [if_neg hI]; rw [h2 I]
    rw [htsum, h1] at hmain
    have hmul := congrArg (fun z : ℂ => a d * z) hmain
    rw [mul_add, mul_sub] at hmul
    rw [hmul]
    rw [hz0, hκ]
    by_cases hr : principalComplexPlaces F = 1
    · simp only [if_pos hr]; ring
    · simp only [if_neg hr]; ring
  rw [Finset.sum_congr rfl key]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

end DedekindZetaZeroFree.LargeSieve.PoissonCoprimeExact

end

end

section

noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.PoissonCoprimeExact

private theorem finsum_ite_eq_finsum_subtype {α : Type*} {M : Type*} [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (g : α → M) :
    (∑ᶠ a : α, if p a then g a else 0) = ∑ᶠ a : Subtype p, g a := by
  rw [finsum_subtype_eq_finsum_cond (f := g) (p := p)]
  apply finsum_congr
  intro i
  by_cases hp : p i
  · rw [if_pos hp]
    exact (finsum_eq_single (fun _ : p i => g i) hp
      (fun x hx => absurd (Subsingleton.elim x hp) hx)).symm
  · rw [if_neg hp]
    haveI : IsEmpty (p i) := ⟨fun x => hp x⟩
    exact (finsum_of_isEmpty (fun _ : p i => g i)).symm

theorem multiplesFinsum_eq_scaledPrincipal
    {F : Type*} [Field F] [NumberField F]
    (h : ℝ → ℂ) (hcompact : HasCompactSupport h)
    (X : ℝ) (hX : 0 < X) (d : Ideal (𝓞 F)) (hd : d ≠ ⊥) :
    (∑ᶠ I : Ideal (𝓞 F), if I ≠ ⊥ ∧ d ∣ I then
      h ((Ideal.absNorm I : ℝ) / X) else 0) =
    ∑ᶠ I : Ideal (𝓞 F), if I = ⊥ then 0 else
      h ((Ideal.absNorm I : ℝ) / (X / (Ideal.absNorm d : ℝ))) := by
  classical

  let e : {J : Ideal (𝓞 F) // J ≠ ⊥} → {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ d ∣ I} :=
    fun J => ⟨d * J.val, mul_ne_zero hd J.2, ⟨J.val, rfl⟩⟩
  have he : Function.Bijective e := by
    constructor
    · intro J₁ J₂ hJ
      refine Subtype.ext (mul_left_cancel₀ hd ?_)
      exact congrArg Subtype.val hJ
    · intro I
      obtain ⟨J, hJ⟩ := I.2.2
      refine ⟨⟨J, fun hbot => I.2.1 ?_⟩, Subtype.ext hJ.symm⟩
      rw [hJ, hbot, Ideal.mul_bot]

  have heq : ∀ J : {J : Ideal (𝓞 F) // J ≠ ⊥},
      h ((Ideal.absNorm J.val : ℝ) / (X / (Ideal.absNorm d : ℝ))) =
        h ((Ideal.absNorm (e J).val : ℝ) / X) := by
    intro J
    congr 1
    show (Ideal.absNorm J.val : ℝ) / (X / (Ideal.absNorm d : ℝ)) =
      (Ideal.absNorm (d * J.val) : ℝ) / X
    have hdN : (Ideal.absNorm d : ℝ) ≠ 0 := by
      have : Ideal.absNorm d ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
      exact_mod_cast this
    rw [map_mul, Nat.cast_mul]
    field_simp
  have key : (∑ᶠ J : {J : Ideal (𝓞 F) // J ≠ ⊥},
        h ((Ideal.absNorm J.val : ℝ) / (X / (Ideal.absNorm d : ℝ)))) =
      ∑ᶠ I : {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ d ∣ I},
        h ((Ideal.absNorm I.val : ℝ) / X) :=
    finsum_eq_of_bijective e he heq
  rw [finsum_ite_eq_finsum_subtype (fun I : Ideal (𝓞 F) => I ≠ ⊥ ∧ d ∣ I)
    (fun I => h ((Ideal.absNorm I : ℝ) / X))]
  rw [show (∑ᶠ I : Ideal (𝓞 F), if I = ⊥ then 0 else
        h ((Ideal.absNorm I : ℝ) / (X / (Ideal.absNorm d : ℝ)))) =
      ∑ᶠ I : Ideal (𝓞 F), if I ≠ ⊥ then
        h ((Ideal.absNorm I : ℝ) / (X / (Ideal.absNorm d : ℝ))) else 0 from by
    apply finsum_congr
    intro I
    by_cases hI : I = ⊥ <;> simp [hI]]
  rw [finsum_ite_eq_finsum_subtype (fun I : Ideal (𝓞 F) => I ≠ ⊥)
    (fun I => h ((Ideal.absNorm I : ℝ) / (X / (Ideal.absNorm d : ℝ))))]
  exact key.symm

end DedekindZetaZeroFree.LargeSieve.PoissonCoprimeExact

end

end

section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped NumberField Classical ContDiff BigOperators

namespace DedekindZetaZeroFree.LargeSieve

theorem poissonCoprimeExact
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hcompact : HasCompactSupport h)
    (X : ℝ) (hX : 0 < X) (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) :
    let T : ℝ → ℂ := fun x => if 0 < x then
      mellinInv 2 (fun s =>
        (principalDiscriminant F : ℂ) ^ (s - 1 / 2) *
        Complex.Gammaℂ s ^ principalComplexPlaces F *
        (Complex.Gammaℂ (1 - s))⁻¹ ^ (principalComplexPlaces F - 1) *
        Vendor.originMellinQ h (1 - s)) x else 0
    let α := principalPoleCoefficient F hF
    let κ := α / ((Real.sqrt (principalDiscriminant F) : ℂ) *
      Complex.Gammaℂ 1 ^ principalComplexPlaces F)
    let z0 : ℂ := if principalComplexPlaces F = 1 then -α / 2 else 0
    let P : ℂ := ∑ d ∈ idealDivisors m,
      (UniqueFactorizationMonoid.moebius d : ℂ) / (Ideal.absNorm d : ℂ)
    (∑ᶠ I : Ideal (𝓞 F),
      if I ≠ ⊥ ∧ I ⊔ m = ⊤ then h ((Ideal.absNorm I : ℝ) / X) else 0) =
      κ * (X : ℂ) * Vendor.originMellinH h 1 * P +
      z0 * h 0 * (∑ d ∈ idealDivisors m,
        (UniqueFactorizationMonoid.moebius d : ℂ)) +
      ∑ d ∈ idealDivisors m,
        (UniqueFactorizationMonoid.moebius d : ℂ) *
          ((X : ℂ) / (Ideal.absNorm d : ℂ)) *
          (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
            T (X * (Ideal.absNorm I : ℝ) / (Ideal.absNorm d : ℝ))) := by
  have hg : Function.HasFiniteSupport (fun I : Ideal (𝓞 F) =>
      if I = ⊥ then (0 : ℂ) else h ((Ideal.absNorm I : ℝ) / X)) := by
    have heq : idealMellinWeight (fun _ : Ideal (𝓞 F) => (1 : ℂ)) h X =
        (fun I => if I = ⊥ then (0 : ℂ) else h ((Ideal.absNorm I : ℝ) / X)) := by
      funext I
      simp [idealMellinWeight]
    rw [← heq]
    exact idealMellinWeight_hasFiniteSupport (F := F) (fun _ => (1 : ℂ)) hcompact hX
  change (∑ᶠ I : Ideal (𝓞 F),
      if I ≠ ⊥ ∧ I ⊔ m = ⊤ then h ((Ideal.absNorm I : ℝ) / X) else 0) = _
  rw [PoissonCoprimeExact.coprimeFinsum_eq_moebiusMultiples
    (fun I => h ((Ideal.absNorm I : ℝ) / X)) hg m hm]
  calc
    _ = ∑ d ∈ idealDivisors m, (UniqueFactorizationMonoid.moebius d : ℂ) *
        (∑ᶠ I : Ideal (𝓞 F), if I = ⊥ then 0 else
          h ((Ideal.absNorm I : ℝ) / (X / (Ideal.absNorm d : ℝ)))) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [PoissonCoprimeExact.multiplesFinsum_eq_scaledPrincipal
        h hcompact X hX d (ne_bot_of_mem_idealDivisors hd)]
    _ = _ := PoissonCoprimeExact.finite_scaled_principalPoisson
       F hF h hh hcompact X hX (idealDivisors m)
      (fun _ hd => ne_bot_of_mem_idealDivisors hd)
      (fun d => (UniqueFactorizationMonoid.moebius d : ℂ))

end DedekindZetaZeroFree.LargeSieve

end

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.ReflectedEulerDeletion
section







/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped NumberField Classical ContDiff BigOperators Topology
open Filter

namespace DedekindZetaZeroFree.LargeSieve

def idealEulerDeletion {F : Type} [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (_hm : m ≠ ⊥) (s : ℂ) : ℂ :=
  ∑ d ∈ idealDivisors m,
    (UniqueFactorizationMonoid.moebius d : ℂ) * (Ideal.absNorm d : ℂ) ^ (-s)

variable {F : Type} [Field F] [NumberField F]

open UniqueFactorizationMonoid

private lemma subset_prod_factors (m : Ideal (𝓞 F)) (t : Finset (Ideal (𝓞 F)))
    (ht : t ⊆ (UniqueFactorizationMonoid.normalizedFactors m).toFinset) :
    UniqueFactorizationMonoid.normalizedFactors (∏ p ∈ t, p) = t.val := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
  exact UniqueFactorizationMonoid.normalizedFactors_prod_eq_self_of_subset (fun p hp =>
    Multiset.mem_toFinset.mp (ht (Finset.mem_val.mp hp)))
private lemma subset_prod_ne_zero (m : Ideal (𝓞 F)) (t : Finset (Ideal (𝓞 F)))
    (ht : t ⊆ (UniqueFactorizationMonoid.normalizedFactors m).toFinset) : (∏ p ∈ t, p) ≠ ⊥ := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
  exact prod_ne_zero_of_subset_normalizedFactors (fun p hp =>
    Multiset.mem_toFinset.mp (ht (Finset.mem_val.mp hp)))
private lemma norm_prod_cpow (t : Finset (Ideal (𝓞 F))) (z : ℂ) :
    (Ideal.absNorm (∏ p ∈ t, p) : ℂ) ^ z =
      ∏ p ∈ t, (Ideal.absNorm p : ℂ) ^ z := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert p t hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, map_mul, Nat.cast_mul]
    rw [← ih]
    simpa only [Complex.ofReal_natCast] using
      (Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg (Ideal.absNorm p))
        (Nat.cast_nonneg (Ideal.absNorm (∏ q ∈ t, q))) z)

theorem idealEulerDeletion_eq_prod (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (s : ℂ) :
    idealEulerDeletion m hm s =
      ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors m).toFinset,
        (1 - (Ideal.absNorm p : ℂ) ^ (-s)) := by
  let P := (normalizedFactors m).toFinset
  have hprod := Finset.prod_sub (fun _ : Ideal (𝓞 F) => (1 : ℂ))
    (fun p => (Ideal.absNorm p : ℂ) ^ (-s)) P
  simp only [Finset.prod_const_one, mul_one] at hprod
  rw [hprod]
  unfold idealEulerDeletion
  have hrestrict : (∑ d ∈ (idealDivisors m).filter Squarefree,
      (moebius d : ℂ) * (Ideal.absNorm d : ℂ) ^ (-s)) =
      ∑ d ∈ idealDivisors m, (moebius d : ℂ) * (Ideal.absNorm d : ℂ) ^ (-s) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hn
    have hns : ¬ Squarefree d := by simpa [hd] using hn
    simp [moebius_of_not_squarefree hns]
  rw [← hrestrict]
  symm
  apply Finset.sum_bij (fun t _ => ∏ p ∈ t, p)
  · intro t ht
    have hsub : t ⊆ P := Finset.mem_powerset.mp ht
    have hfac := subset_prod_factors m t hsub
    have hne := subset_prod_ne_zero m t hsub
    refine Finset.mem_filter.mpr ⟨(mem_idealDivisors hm).mpr ?_, ?_⟩
    · rw [dvd_iff_normalizedFactors_le_normalizedFactors hne hm, hfac]
      exact (Multiset.le_iff_subset t.nodup).mpr (fun p hp =>
        Multiset.mem_toFinset.mp (hsub (Finset.mem_val.mp hp)))
    · rw [squarefree_iff_nodup_normalizedFactors hne, hfac]
      exact t.nodup
  · intro t ht u hu heq
    have ht' := subset_prod_factors m t (Finset.mem_powerset.mp ht)
    have hu' := subset_prod_factors m u (Finset.mem_powerset.mp hu)
    apply Finset.val_injective
    rw [← ht', ← hu', heq]
  · intro d hd
    obtain ⟨hd, hsf⟩ := Finset.mem_filter.mp hd
    have hd0 := ne_bot_of_mem_idealDivisors hd
    have hn := (squarefree_iff_nodup_normalizedFactors hd0).mp hsf
    refine ⟨(normalizedFactors d).toFinset, ?_, ?_⟩
    · apply Finset.mem_powerset.mpr
      intro p hp
      apply Multiset.mem_toFinset.mpr
      exact Multiset.mem_of_le
        ((dvd_iff_normalizedFactors_le_normalizedFactors hd0 hm).mp
          ((mem_idealDivisors hm).mp hd)) (Multiset.mem_toFinset.mp hp)
    · rw [Finset.prod_eq_multiset_prod, Multiset.map_id', Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr hn]
      exact Ideal.prod_normalizedFactors_eq_self hd0
  · intro t ht
    have hsub : t ⊆ P := Finset.mem_powerset.mp ht
    have hfac := subset_prod_factors m t hsub
    have hne := subset_prod_ne_zero m t hsub
    have hsf : Squarefree (∏ p ∈ t, p) := by
      rw [squarefree_iff_nodup_normalizedFactors hne, hfac]
      exact t.nodup
    rw [hsf.moebius_eq, factors_eq_normalizedFactors, hfac, Int.cast_pow,
      Int.cast_neg, Int.cast_one, norm_prod_cpow]
    rfl

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.PrimeFactorDivisorBounds
section






namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

open UniqueFactorizationMonoid

theorem idealDivisorCount_le_normalizedFactors_box
    {F : Type*} [Field F] [NumberField F]
    (A : Ideal (𝓞 F)) (hA : A ≠ ⊥) :
    let m := UniqueFactorizationMonoid.normalizedFactors A
    let S := m.toFinset
    (idealDivisorCount A : ℝ) ≤ ∏ P ∈ S, ((m.count P : ℝ) + 1) := by
  classical
  dsimp only
  set m := UniqueFactorizationMonoid.normalizedFactors A with hm
  set S := m.toFinset with hS
  have hSmem : ∀ P : Ideal (𝓞 F), P ∈ S ↔ 0 < m.count P := by
    intro P
    rw [hS, Multiset.mem_toFinset, Multiset.count_pos]
  have hmemA : ∀ D : Ideal (𝓞 F), D ∈ idealDivisors A → D ∣ A := by
    intro D hD
    rw [idealDivisors, if_neg hA] at hD
    exact (Finset.mem_filter.mp hD).2
  have hne : ∀ D : Ideal (𝓞 F), D ∈ idealDivisors A → D ≠ ⊥ := by
    intro D hD hDb
    have hdvd : Ideal.absNorm D ∣ Ideal.absNorm A := map_dvd Ideal.absNorm (hmemA D hD)
    rw [hDb, Ideal.absNorm_bot] at hdvd
    exact (Ideal.absNorm_eq_zero_iff.not.mpr hA) (Nat.zero_dvd.mp hdvd)
  have hle : ∀ D : Ideal (𝓞 F), D ∈ idealDivisors A →
      UniqueFactorizationMonoid.normalizedFactors D ≤ m := by
    intro D hD
    rw [hm]
    exact (dvd_iff_normalizedFactors_le_normalizedFactors (hne D hD) hA).mp (hmemA D hD)

  have hcoord : ∀ D : Ideal (𝓞 F), D ∈ idealDivisors A →
      ∀ P : {x : Ideal (𝓞 F) // x ∈ S},
        (UniqueFactorizationMonoid.normalizedFactors D).count P.val ≤ m.count P.val := by
    intro D hD P
    exact Multiset.le_iff_count.mp (hle D hD) P.val
  let box := (P : {x : Ideal (𝓞 F) // x ∈ S}) → Fin (m.count P.val + 1)
  let f : {D : Ideal (𝓞 F) // D ∈ idealDivisors A} →
      {x : box // x ∈ (Finset.univ : Finset box)} :=
    fun D => ⟨fun P => ⟨(UniqueFactorizationMonoid.normalizedFactors D.val).count P.val,
        Nat.lt_succ_of_le (hcoord D.val D.property P)⟩, Finset.mem_univ _⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨D₁, hD₁⟩ ⟨D₂, hD₂⟩ heq
    simp only [Subtype.mk.injEq]
    have hpt : ∀ P : {x : Ideal (𝓞 F) // x ∈ S},
        (UniqueFactorizationMonoid.normalizedFactors D₁).count P.val =
          (UniqueFactorizationMonoid.normalizedFactors D₂).count P.val := by
      intro P
      have h2 := congrArg (fun (g : {x : box // x ∈ (Finset.univ : Finset box)}) =>
        (g.val P).val) heq
      simpa [f] using h2
    have hext : UniqueFactorizationMonoid.normalizedFactors D₁ =
        UniqueFactorizationMonoid.normalizedFactors D₂ := by
      rw [Multiset.ext]
      intro P
      by_cases hP : P ∈ S
      · exact hpt ⟨P, hP⟩
      · have h1 : m.count P = 0 := by
          by_contra h
          exact hP ((hSmem P).mpr (Nat.pos_of_ne_zero h))
        have hc₁ := Multiset.le_iff_count.mp (hle D₁ hD₁) P
        have hc₂ := Multiset.le_iff_count.mp (hle D₂ hD₂) P
        rw [h1] at hc₁ hc₂
        rw [Nat.eq_zero_of_le_zero hc₁, Nat.eq_zero_of_le_zero hc₂]
    rw [← Ideal.prod_normalizedFactors_eq_self (hne D₁ hD₁),
      ← Ideal.prod_normalizedFactors_eq_self (hne D₂ hD₂), hext]
  have hcard : idealDivisorCount A ≤ ∏ P ∈ S, (m.count P + 1) := by
    have h1 : (idealDivisors A).card ≤ (Finset.univ : Finset box).card :=
      Finset.card_le_card_of_injective (s := idealDivisors A) (t := Finset.univ) hf_inj
    rw [idealDivisorCount]
    calc (idealDivisors A).card ≤ (Finset.univ : Finset box).card := h1
      _ = Fintype.card box := Finset.card_univ
      _ = ∏ P : {x : Ideal (𝓞 F) // x ∈ S}, (m.count P.val + 1) := by
            rw [Fintype.card_pi]; simp
      _ = ∏ P ∈ S, (m.count P + 1) :=
            (Finset.prod_subtype S (fun x => Iff.rfl) (fun P => m.count P + 1)).symm
  exact_mod_cast hcard

theorem absNorm_eq_prod_normalizedFactors_counts
    {F : Type*} [Field F] [NumberField F]
    (A : Ideal (𝓞 F)) (hA : A ≠ ⊥) :
    let m := UniqueFactorizationMonoid.normalizedFactors A
    let S := m.toFinset
    Ideal.absNorm A = ∏ P ∈ S, Ideal.absNorm P ^ m.count P := by
  classical
  dsimp only
  have h1 : Ideal.absNorm (UniqueFactorizationMonoid.normalizedFactors A).prod =
      ((UniqueFactorizationMonoid.normalizedFactors A).map Ideal.absNorm).prod :=
    map_multiset_prod (f := (Ideal.absNorm : Ideal (𝓞 F) →*₀ ℕ)) _
  calc Ideal.absNorm A
      = Ideal.absNorm (UniqueFactorizationMonoid.normalizedFactors A).prod := by
          rw [Ideal.prod_normalizedFactors_eq_self hA]
    _ = ((UniqueFactorizationMonoid.normalizedFactors A).map Ideal.absNorm).prod := h1
    _ = ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors A).toFinset,
          Ideal.absNorm P ^ (UniqueFactorizationMonoid.normalizedFactors A).count P :=
          Finset.prod_multiset_map_count _ _

theorem two_le_absNorm_of_mem_normalizedFactors
    {F : Type*} [Field F] [NumberField F]
    (A : Ideal (𝓞 F)) (hA : A ≠ ⊥) :
    let m := UniqueFactorizationMonoid.normalizedFactors A
    let S := m.toFinset
    ∀ P ∈ S, 2 ≤ Ideal.absNorm P := by
  classical
  dsimp only
  intro P hP
  have hPrime : Prime P := prime_of_normalized_factor _ (Multiset.mem_toFinset.mp hP)
  rw [Nat.two_le_iff]
  exact ⟨fun h => hPrime.ne_zero (Ideal.absNorm_eq_zero_iff.mp h),
    fun h => hPrime.not_unit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h))⟩

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.DivisorEpsilonBounds
section







namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

theorem ideal_divisor_count_le_rpow
    (F : Type*) [Field F] [NumberField F] (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A : Ideal (𝓞 F),
      (idealDivisorCount A : ℝ) ≤ C * (Ideal.absNorm A : ℝ) ^ ε := by
  obtain ⟨B, hB1, hB⟩ := DedekindZetaZeroFree.LargeSieve.Vendor.exists_local_exponential_bound ε hε
  have hB0 : (0 : ℝ) ≤ B := le_trans zero_le_one hB1
  set T : ℝ := (2 : ℝ) ^ (1 / ε) with hT
  have hTpos : 0 < T := by rw [hT]; exact Real.rpow_pos_of_pos (by norm_num) _
  set L : ℕ := (boundedNormIdeals F T).card with hL
  have hBL1 : 1 ≤ B ^ L := one_le_pow₀ hB1
  refine ⟨B ^ L, hBL1, fun A => ?_⟩
  by_cases hA : A = ⊥
  · rw [hA]
    simp only [idealDivisorCount, idealDivisors_bot, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (le_trans zero_le_one hBL1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let m := UniqueFactorizationMonoid.normalizedFactors A
  let S := m.toFinset
  have hbox : (idealDivisorCount A : ℝ) ≤ ∏ P ∈ S, ((m.count P : ℝ) + 1) :=
    idealDivisorCount_le_normalizedFactors_box A hA
  have hnorm : Ideal.absNorm A = ∏ P ∈ S, Ideal.absNorm P ^ m.count P :=
    absNorm_eq_prod_normalizedFactors_counts A hA
  have htwo : ∀ P ∈ S, (2 : ℝ) ≤ (Ideal.absNorm P : ℝ) := by
    intro P hP
    have h := two_le_absNorm_of_mem_normalizedFactors A hA
    exact_mod_cast (h P hP : (2 : ℕ) ≤ Ideal.absNorm P)
  have hfac_small : ∀ P ∈ S, (Ideal.absNorm P : ℝ) ≤ T →
      ((m.count P : ℝ) + 1) ≤ B * ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε := by
    intro P hP _
    have h2 := htwo P hP
    have hstep : (2 : ℝ) ^ (ε * (m.count P : ℝ)) ≤
        ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε := by
      rw [mul_comm ε (m.count P : ℝ),
        ← Real.rpow_mul (Nat.cast_nonneg (Ideal.absNorm P))]
      exact Real.rpow_le_rpow (by norm_num) h2 (mul_nonneg (Nat.cast_nonneg _) hε.le)
    exact (hB (m.count P)).trans (mul_le_mul_of_nonneg_left hstep hB0)
  have hfac_large : ∀ P ∈ S, T < (Ideal.absNorm P : ℝ) →
      ((m.count P : ℝ) + 1) ≤ ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε := by
    intro P hP hPT
    have h2 := htwo P hP
    have hTeps : T ^ ε = 2 := by
      rw [hT, ← Real.rpow_mul (show (0 : ℝ) ≤ 2 by norm_num)]
      rw [show 1 / ε * ε = 1 by field_simp, Real.rpow_one]
    have hpow : (2 : ℝ) ≤ (Ideal.absNorm P : ℝ) ^ ε := by
      have hlt : T ^ ε < (Ideal.absNorm P : ℝ) ^ ε :=
        Real.rpow_lt_rpow hTpos.le hPT hε
      rw [hTeps] at hlt
      exact hlt.le
    have hle := DedekindZetaZeroFree.LargeSieve.Vendor.local_exponential_bound_of_two_le_rpow ε (Ideal.absNorm P : ℝ)
      (le_trans (by norm_num) h2) hpow (m.count P)
    calc ((m.count P : ℝ) + 1) ≤ (Ideal.absNorm P : ℝ) ^ (ε * (m.count P : ℝ)) := hle
      _ = ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε := by
          rw [mul_comm ε (m.count P : ℝ),
            Real.rpow_mul (Nat.cast_nonneg (Ideal.absNorm P))]
  have hg_nonneg : ∀ P, (0 : ℝ) ≤ ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε :=
    fun P => Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
  have hdecomp : (∏ P ∈ S, ((m.count P : ℝ) + 1)) =
      (∏ P ∈ S.filter (fun P => (Ideal.absNorm P : ℝ) ≤ T), ((m.count P : ℝ) + 1)) *
      (∏ P ∈ S.filter (fun P => ¬ (Ideal.absNorm P : ℝ) ≤ T), ((m.count P : ℝ) + 1)) :=
    (Finset.prod_filter_mul_prod_filter_not S (fun P => (Ideal.absNorm P : ℝ) ≤ T)
      (fun P => ((m.count P : ℝ) + 1))).symm
  have hsmall :
      (∏ P ∈ S.filter (fun P => (Ideal.absNorm P : ℝ) ≤ T), ((m.count P : ℝ) + 1)) ≤
      B ^ L * (∏ P ∈ S.filter (fun P => (Ideal.absNorm P : ℝ) ≤ T),
        ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε) := by
    have h1 : (∏ P ∈ S.filter (fun P => (Ideal.absNorm P : ℝ) ≤ T), ((m.count P : ℝ) + 1)) ≤
        ∏ P ∈ S.filter (fun P => (Ideal.absNorm P : ℝ) ≤ T),
          B * ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε :=
      Finset.prod_le_prod₀ (fun P _ => by positivity) (fun P hP => by
        rw [Finset.mem_filter] at hP
        exact hfac_small P hP.1 hP.2)
    calc (∏ P ∈ S.filter (fun P => (Ideal.absNorm P : ℝ) ≤ T), ((m.count P : ℝ) + 1))
        ≤ ∏ P ∈ S.filter (fun P => (Ideal.absNorm P : ℝ) ≤ T),
            B * ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε := h1
      _ = (∏ P ∈ S.filter (fun P => (Ideal.absNorm P : ℝ) ≤ T), B) *
            (∏ P ∈ S.filter (fun P => (Ideal.absNorm P : ℝ) ≤ T),
              ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε) :=
            Finset.prod_mul_distrib
      _ = B ^ (S.filter (fun P => (Ideal.absNorm P : ℝ) ≤ T)).card *
            (∏ P ∈ S.filter (fun P => (Ideal.absNorm P : ℝ) ≤ T),
              ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε) := by
            rw [Finset.prod_const]
      _ ≤ B ^ L * (∏ P ∈ S.filter (fun P => (Ideal.absNorm P : ℝ) ≤ T),
              ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε) := by
            apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun P _ => hg_nonneg P))
            exact pow_le_pow_right₀ hB1 (Finset.card_le_card (fun P hP => by
              rw [Finset.mem_filter] at hP
              rw [mem_boundedNormIdeals]
              exact hP.2))
  have hlarge :
      (∏ P ∈ S.filter (fun P => ¬ (Ideal.absNorm P : ℝ) ≤ T), ((m.count P : ℝ) + 1)) ≤
      ∏ P ∈ S.filter (fun P => ¬ (Ideal.absNorm P : ℝ) ≤ T),
        ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε :=
    Finset.prod_le_prod₀ (fun P _ => by positivity) (fun P hP => by
      rw [Finset.mem_filter] at hP
      exact hfac_large P hP.1 (lt_of_not_ge hP.2))
  have hprod : (∏ P ∈ S, ((m.count P : ℝ) + 1)) ≤
      B ^ L * (∏ P ∈ S, ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε) := by
    rw [hdecomp]
    calc (∏ P ∈ S.filter (fun P => (Ideal.absNorm P : ℝ) ≤ T), ((m.count P : ℝ) + 1)) *
          (∏ P ∈ S.filter (fun P => ¬ (Ideal.absNorm P : ℝ) ≤ T), ((m.count P : ℝ) + 1))
        ≤ (B ^ L * (∏ P ∈ S.filter (fun P => (Ideal.absNorm P : ℝ) ≤ T),
              ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε)) *
          (∏ P ∈ S.filter (fun P => ¬ (Ideal.absNorm P : ℝ) ≤ T),
              ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε) :=
          mul_le_mul hsmall hlarge
            (Finset.prod_nonneg (fun P _ => by positivity))
            (mul_nonneg (pow_nonneg hB0 _) (Finset.prod_nonneg (fun P _ => hg_nonneg P)))
      _ = B ^ L * ((∏ P ∈ S.filter (fun P => (Ideal.absNorm P : ℝ) ≤ T),
              ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε) *
          (∏ P ∈ S.filter (fun P => ¬ (Ideal.absNorm P : ℝ) ≤ T),
              ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε)) := by ring
      _ = B ^ L * (∏ P ∈ S, ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε) := by
          rw [Finset.prod_filter_mul_prod_filter_not S (fun P => (Ideal.absNorm P : ℝ) ≤ T)
            (fun P => ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε)]
  have hnormprod : (∏ P ∈ S, ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ))) = (Ideal.absNorm A : ℝ) := by
    rw [hnorm, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun P _ => ?_)
    rw [Nat.cast_pow, Real.rpow_natCast]
  calc (idealDivisorCount A : ℝ) ≤ ∏ P ∈ S, ((m.count P : ℝ) + 1) := hbox
    _ ≤ B ^ L * (∏ P ∈ S, ((Ideal.absNorm P : ℝ) ^ (m.count P : ℝ)) ^ ε) := hprod
    _ = B ^ L * (Ideal.absNorm A : ℝ) ^ ε := by
        rw [Real.finsetProd_rpow S (fun P => (Ideal.absNorm P : ℝ) ^ (m.count P : ℝ))
          (fun P _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) ε, hnormprod]

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.SquarefreeKernelNorm
section






noncomputable section

open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Sieve

variable {F : Type} [Field F] [NumberField F] {a : Ideal (𝓞 F)}

theorem squarefreeKernel_eq_self (ha : Squarefree a) : squarefreeKernel a = a := by
  have ha0 : a ≠ ⊥ := ha.ne_zero
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors a).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors ha0).1 ha
  have hfilter :
      (UniqueFactorizationMonoid.normalizedFactors a).toFinset.filter
          (fun p => (UniqueFactorizationMonoid.normalizedFactors a).count p % 2 = 1)
        = (UniqueFactorizationMonoid.normalizedFactors a).toFinset := by
    apply Finset.filter_true_of_mem
    intro p hp
    have hp' : p ∈ UniqueFactorizationMonoid.normalizedFactors a :=
      Multiset.mem_toFinset.1 hp
    have h1 : (UniqueFactorizationMonoid.normalizedFactors a).count p = 1 :=
      Multiset.count_eq_one_of_mem hnodup hp'
    rw [h1]
  rw [squarefreeKernel, if_neg ha0, hfilter, Finset.prod_eq_multiset_prod]
  rw [Multiset.map_id', Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnodup]
  exact Ideal.prod_normalizedFactors_eq_self ha0

theorem s_eq_absNorm_of_squarefree (ha : Squarefree a) :
    s a = (Ideal.absNorm a : ℝ) := by
  rw [s, squarefreeKernel_eq_self ha]

end DedekindZetaZeroFree.LargeSieve.Sieve

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.OperatorNormBounds
section








noncomputable section

open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Sieve

private lemma row_bound {ι : Type*} (L : Finset ι) (A x : ι → ℂ) :
    ‖∑ i ∈ L, x i * A i‖ ^ 2 ≤ (∑ i ∈ L, ‖x i‖ ^ 2) * ∑ i ∈ L, ‖A i‖ ^ 2 := by
  calc
    _ ≤ (∑ i ∈ L, ‖x i * A i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = (∑ i ∈ L, ‖x i‖ * ‖A i‖) ^ 2 := by simp only [norm_mul]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq L _ _
private lemma weighted_bound {ι ρ : Type*} (L : Finset ι) (R : Finset ρ)
    (w : ρ → ℝ) (A : ρ → ι → ℂ) (x : ι → ℂ) :
    (∑ r ∈ R, w r * ‖∑ i ∈ L, x i * A r i‖ ^ 2) ≤
      (∑ r ∈ R, |w r| * ∑ i ∈ L, ‖A r i‖ ^ 2) * (∑ i ∈ L, ‖x i‖ ^ 2) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro r hr
  calc
    _ ≤ |w r| * ‖∑ i ∈ L, x i * A r i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    _ ≤ |w r| * ((∑ i ∈ L, ‖x i‖ ^ 2) * ∑ i ∈ L, ‖A r i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (row_bound L _ _) (abs_nonneg _)
    _ = _ := by ring
private lemma weighted_scale {ι ρ : Type*} (L : Finset ι) (R : Finset ρ)
    (w : ρ → ℝ) (A : ρ → ι → ℂ) (x : ι → ℂ) (t : ℝ) :
    (∑ r ∈ R, w r * ‖∑ i ∈ L, ((t : ℂ) * x i) * A r i‖ ^ 2) =
      t ^ 2 * (∑ r ∈ R, w r * ‖∑ i ∈ L, x i * A r i‖ ^ 2) := by
  simp only [mul_assoc, ← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring
private lemma homogeneous_domination {ι : Type*} (E H : (ι → ℂ) → ℝ)
    (hE : ∀ x, 0 ≤ E x)
    (hEs : ∀ x (t : ℝ), E (fun i => (t : ℂ) * x i) = t ^ 2 * E x)
    (hHs : ∀ x (t : ℝ), H (fun i => (t : ℂ) * x i) = t ^ 2 * H x)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, H x ≤ C * E x) (x : ι → ℂ) :
    H x ≤ sSup ({0} ∪ {y : ℝ | ∃ z, E z ≤ 1 ∧ y = H z}) * E x := by
  let S : Set ℝ := {0} ∪ {y : ℝ | ∃ z, E z ≤ 1 ∧ y = H z}
  have hS : BddAbove S := by
    refine ⟨C, ?_⟩
    rintro y (hy | ⟨z, hz, rfl⟩)
    · have : y = 0 := hy
      subst y
      exact hC
    · exact (hbound z).trans (mul_le_of_le_one_right hC hz)
  by_cases he : E x = 0
  · simpa [he] using hbound x
  have hepos : 0 < E x := lt_of_le_of_ne (hE x) (Ne.symm he)
  let t : ℝ := (Real.sqrt (E x))⁻¹
  have ht : t ^ 2 * E x = 1 := by
    dsimp [t]
    rw [inv_pow, Real.sq_sqrt (hE x), inv_mul_cancel₀ he]
  have hm : H (fun i => (t : ℂ) * x i) ≤ sSup S := by
    apply le_csSup hS
    exact Or.inr ⟨_, (hEs x t).trans_le (by rw [ht]), rfl⟩
  have hm' := mul_le_mul_of_nonneg_right hm (hE x)
  rw [hHs] at hm'
  simpa only [mul_assoc, ht, mul_left_comm, mul_one] using hm'
private lemma weighted_domination {ι ρ : Type*} (L : Finset ι) (R : Finset ρ)
    (w : ρ → ℝ) (A : ρ → ι → ℂ) (x : ι → ℂ) :
    let E := fun z : ι → ℂ => ∑ i ∈ L, ‖z i‖ ^ 2
    let H := fun z : ι → ℂ => ∑ r ∈ R, w r * ‖∑ i ∈ L, z i * A r i‖ ^ 2
    H x ≤ sSup ({0} ∪ {y : ℝ | ∃ z, E z ≤ 1 ∧ y = H z}) * E x := by
  dsimp only
  refine homogeneous_domination (fun z => ∑ i ∈ L, ‖z i‖ ^ 2)
    (fun z => ∑ r ∈ R, w r * ‖∑ i ∈ L, z i * A r i‖ ^ 2) ?_ ?_ ?_
    (∑ r ∈ R, |w r| * ∑ i ∈ L, ‖A r i‖ ^ 2) ?_ ?_ x
  · intro z; positivity
  · intro z t
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Finset.mul_sum]
  · exact weighted_scale L R w A
  · positivity
  · exact weighted_bound L R w A

private lemma pair_bound {ι : Type*} (L : Finset ι) (x : ι → ℂ) {i j : ι}
    (hi : i ∈ L) (hj : j ∈ L) : ‖x i‖ * ‖x j‖ ≤ ∑ k ∈ L, ‖x k‖ ^ 2 := by
  have hE : 0 ≤ ∑ k ∈ L, ‖x k‖ ^ 2 := by positivity
  have hi' := Finset.single_le_sum (fun k _ => sq_nonneg ‖x k‖) hi
  have hj' := Finset.single_le_sum (fun k _ => sq_nonneg ‖x k‖) hj
  nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)]
private lemma bilinear_bound {ι : Type*} (L : Finset ι) (P : ι → ι → Prop)
    [DecidableRel P] (A : ι → ι → ℂ) (x : ι → ℂ) :
    ‖∑ i ∈ L, ∑ j ∈ L, if P i j then x i * (starRingEnd ℂ) (x j) * A i j else 0‖ ≤
      (∑ i ∈ L, ∑ j ∈ L, ‖A i j‖) * (∑ k ∈ L, ‖x k‖ ^ 2) := by
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  split_ifs
  · simp only [norm_mul, starRingEnd_apply, norm_star]
    calc
      _ ≤ (∑ k ∈ L, ‖x k‖ ^ 2) * ‖A i j‖ :=
        mul_le_mul_of_nonneg_right (pair_bound L x hi hj) (norm_nonneg _)
      _ = _ := mul_comm _ _
  · simp only [norm_zero]
    positivity
private lemma bilinear_scale {ι : Type*} (L : Finset ι) (P : ι → ι → Prop)
    [DecidableRel P] (A : ι → ι → ℂ) (x : ι → ℂ) (t : ℝ) :
    ‖∑ i ∈ L, ∑ j ∈ L, if P i j then ((t : ℂ) * x i) *
      (starRingEnd ℂ) ((t : ℂ) * x j) * A i j else 0‖ =
    t ^ 2 * ‖∑ i ∈ L, ∑ j ∈ L, if P i j then x i * (starRingEnd ℂ) (x j) * A i j else 0‖ := by
  have ht : (starRingEnd ℂ) (t : ℂ) = (t : ℂ) := by
    exact Complex.conj_ofReal t
  have hh : (∑ i ∈ L, ∑ j ∈ L, if P i j then ((t : ℂ) * x i) *
      (starRingEnd ℂ) ((t : ℂ) * x j) * A i j else 0) =
      (t : ℂ) ^ 2 * (∑ i ∈ L, ∑ j ∈ L, if P i j then x i * (starRingEnd ℂ) (x j) * A i j else 0) := by
    simp only [map_mul, ht, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> ring
  rw [hh, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma indexed_domination {ι γ : Type*} (E : (ι → ℂ) → ℝ) (H : γ → (ι → ℂ) → ℝ)
    (hE : ∀ x, 0 ≤ E x)
    (hEs : ∀ x (t : ℝ), E (fun i => (t : ℂ) * x i) = t ^ 2 * E x)
    (hHs : ∀ g x (t : ℝ), H g (fun i => (t : ℂ) * x i) = t ^ 2 * H g x)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ g x, H g x ≤ C * E x) (g : γ) (x : ι → ℂ) :
    H g x ≤ sSup ({0} ∪ {y : ℝ | ∃ (g : γ) (z : ι → ℂ), E z ≤ 1 ∧ y = H g z}) * E x := by
  let S : Set ℝ := {0} ∪ {y : ℝ | ∃ (g : γ) (z : ι → ℂ), E z ≤ 1 ∧ y = H g z}
  have hS : BddAbove S := by
    refine ⟨C, ?_⟩
    rintro y (hy | ⟨j, z, hz, rfl⟩)
    · have : y = 0 := hy
      subst y
      exact hC
    · exact (hbound j z).trans (mul_le_of_le_one_right hC hz)
  by_cases he : E x = 0
  · simpa [he] using hbound g x
  have hepos : 0 < E x := lt_of_le_of_ne (hE x) (Ne.symm he)
  let t : ℝ := (Real.sqrt (E x))⁻¹
  have ht : t ^ 2 * E x = 1 := by
    dsimp [t]
    rw [inv_pow, Real.sq_sqrt (hE x), inv_mul_cancel₀ he]
  have hm : H g (fun i => (t : ℂ) * x i) ≤ sSup S := by
    apply le_csSup hS
    exact Or.inr ⟨g, _, (hEs x t).trans_le (by rw [ht]), rfl⟩
  have hm' := mul_le_mul_of_nonneg_right hm (hE x)
  rw [hHs] at hm'
  simpa only [mul_assoc, ht, mul_left_comm, mul_one] using hm'

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)

theorem B1_nonneg (M N : ℝ) :
    0 ≤ B1 F c Q M N := by
  exact Real.sSup_nonneg' ⟨0, Or.inl rfl, le_rfl⟩

theorem B2_nonneg (W : ℝ → ℝ) (M N K : ℝ) :
    0 ≤ B2 F c Q W M N K := by
  exact Real.sSup_nonneg' ⟨0, Or.inl rfl, le_rfl⟩

theorem B3_nonneg (W : ℝ → ℝ) (M N K : ℝ) (d : Ideal (𝓞 F)) :
    0 ≤ B3 F c Q W M N K d := by
  exact Real.sSup_nonneg' ⟨0, Or.inl rfl, le_rfl⟩

theorem Q1_le_B1_mul_energy (M N : ℝ) (lam : Ideal (𝓞 F) → ℂ) :
    Q1 F c Q M N lam ≤ B1 F c Q M N * energy F c N lam := by
  simpa only [Q1, B1, energy, rowSum, one_mul] using
    weighted_domination (paperShell F c N) (paperShell F c M) (fun _ => 1)
      (fun a b => (Q.χ b) a) lam

theorem Q2_le_B2_mul_energy (W : ℝ → ℝ) (M N K : ℝ)
    (lam : Ideal (𝓞 F) → ℂ) :
    Q2 F c Q W M N K lam ≤ B2 F c Q W M N K * energy F c N lam := by
  exact weighted_domination (paperShell F c N) (kernelRows F c M K)
    (fun a => W ((Ideal.absNorm a : ℝ) / M)) (fun a b => (Q.χ b) a) lam

theorem norm_T3_le_B3_mul_energy (W : ℝ → ℝ) (M N K : ℝ)
    (d : Ideal (𝓞 F)) (g : Q.G) (lam : Ideal (𝓞 F) → ℂ) :
    ‖T3 F c Q W M N K d g lam‖ ≤
      B3 F c Q W M N K d * energy F c N lam := by
  let A := fun b1 b2 : Ideal (𝓞 F) =>
    ∑ a ∈ kernelRows F c M K, (W ((Ideal.absNorm a : ℝ) / M) : ℂ) *
      (Q.χ b1) a * (starRingEnd ℂ) ((Q.χ b2) a)
  refine indexed_domination (energy F c N) (fun g lam => ‖T3 F c Q W M N K d g lam‖)
    ?_ ?_ ?_ (∑ b1 ∈ paperShell F c N, ∑ b2 ∈ paperShell F c N, ‖A b1 b2‖) ?_ ?_ g lam
  · intro x; unfold energy; positivity
  · intro x t
    simp only [energy, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Finset.mul_sum]
  · intro j x t
    exact bilinear_scale (paperShell F c N)
      (fun b1 b2 => b1 ⊔ b2 = d ∧ Q.cls b1 = j ∧ Q.cls b2 = j) A x t
  · positivity
  · intro j x
    exact bilinear_bound (paperShell F c N)
      (fun b1 b2 => b1 ⊔ b2 = d ∧ Q.cls b1 = j ∧ Q.cls b2 = j) A x

theorem B1_le_B2 (W : ℝ → ℝ) (hW : SieveWeight W)
    (M N K : ℝ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hK : 0 < K) (hKM : K < M) :
    B1 F c Q M N ≤ B2 F c Q W M N K := by
  have hM0 : 0 < M := by linarith
  have hsub : paperShell F c M ⊆ kernelRows F c M K := by
    intro a ha
    have hh := (mem_paperShell F c M a).mp ha
    apply Finset.mem_filter.mpr
    refine ⟨mem_boundedNormIdeals.mpr (by linarith [hh.2.2.2]), ?_, hh.2.1, ?_⟩
    · intro he
      simp [he, Ideal.absNorm_bot] at hh
      linarith [hh.2.2.1]
    · rw [s_eq_absNorm_of_squarefree hh.1]
      linarith [hh.2.2.1]
  have hform : ∀ x, Q1 F c Q M N x ≤ Q2 F c Q W M N K x := by
    intro x
    calc
      _ ≤ ∑ a ∈ paperShell F c M, W ((Ideal.absNorm a : ℝ) / M) *
          ‖rowSum Q N x a‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro a ha
        have hh := (mem_paperShell F c M a).mp ha
        have hw : 1 ≤ W ((Ideal.absNorm a : ℝ) / M) := by
          apply hW.one_le
          exact ⟨(le_div_iff₀ hM0).mpr (by linarith [hh.2.2.1]),
            (div_le_iff₀ hM0).mpr hh.2.2.2⟩
        exact le_mul_of_one_le_left (sq_nonneg _) hw
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun a ha _ => mul_nonneg (hW.nonneg _) (sq_nonneg _))
  apply csSup_le
  · exact ⟨0, Or.inl rfl⟩
  · rintro z (hz | ⟨x, hx, rfl⟩)
    · have : z = 0 := hz
      subst z
      exact B2_nonneg Q W M N K
    · exact (hform x).trans ((Q2_le_B2_mul_energy Q W M N K x).trans
        (mul_le_of_le_one_right (B2_nonneg Q W M N K) hx))

theorem B2_trivial_bound (F : Type) [Field F] [NumberField F]
    (W : ℝ → ℝ) (hW : SieveWeight W) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
        (M N K : ℝ), 1 ≤ M → 1 ≤ N → 0 < K →
          B2 F c Q W M N K ≤ C * M * N := by
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hW.smooth.continuous.continuousOn
    (K := Set.Icc (1 / 2 : ℝ) (5 / 2))
  let U := max 0 B
  have hU : 0 ≤ U := le_max_left _ _
  have hWU : ∀ t, W t ≤ U := by
    intro t
    by_cases ht : t ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
    · exact (hB (Set.mem_image_of_mem W ht)).trans (le_max_right _ _)
    · rw [hW.zero_outside t ht]; exact hU
  obtain ⟨A, hA, hcount, hfin⟩ := exists_ideal_count_bound_finset F
  refine ⟨max 1 (5 * U * A ^ 2), le_max_left _ _, ?_⟩
  intro c Q M N K hM hN hK
  have hM0 : 0 ≤ M := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hrows : ((kernelRows F c M K).card : ℝ) ≤ A * ((5 / 2) * M) := by
    apply hfin _ (by linarith) _
    intro a ha
    exact mem_boundedNormIdeals.mp (Finset.mem_filter.mp ha).1
  have hcols : ((paperShell F c N).card : ℝ) ≤ A * (2 * N) := by
    apply hfin _ (by linarith) _
    intro a ha
    exact (mem_paperShell F c N a).mp ha |>.2.2.2
  have hrow : ∀ (x : Ideal (𝓞 F) → ℂ) a,
      ‖rowSum Q N x a‖ ^ 2 ≤ (paperShell F c N).card * energy F c N x := by
    intro x a
    have hn : ‖rowSum Q N x a‖ ≤ ∑ b ∈ paperShell F c N, ‖x b‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro b hb
      rw [norm_mul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      have hh := (mem_paperShell F c N b).mp hb
      exact quadraticFamily_norm_le_one Q hh.1 hh.2.1 a
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans sq_sum_le_card_mul_sum_sq
  have hform : ∀ x, energy F c N x ≤ 1 → Q2 F c Q W M N K x ≤
      U * (kernelRows F c M K).card * (paperShell F c N).card := by
    intro x hx
    have hE : 0 ≤ energy F c N x := by unfold energy; positivity
    calc
      _ ≤ ∑ a ∈ kernelRows F c M K,
          U * ((paperShell F c N).card * energy F c N x) := by
        apply Finset.sum_le_sum
        intro a ha
        exact mul_le_mul (hWU _) (hrow x a) (sq_nonneg _) hU
      _ ≤ ∑ _a ∈ kernelRows F c M K, U * (paperShell F c N).card := by
        apply Finset.sum_le_sum
        intro a ha
        rw [← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) hx
      _ = _ := by simp; ring
  have hb : B2 F c Q W M N K ≤ U * (kernelRows F c M K).card * (paperShell F c N).card := by
    apply csSup_le
    · exact ⟨0, Or.inl rfl⟩
    · rintro z (hz | ⟨x, hx, rfl⟩)
      · have : z = 0 := hz; subst z; positivity
      · exact hform x hx
  calc
    _ ≤ U * (kernelRows F c M K).card * (paperShell F c N).card := hb
    _ ≤ U * (A * ((5 / 2) * M)) * (A * (2 * N)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrows hU) hcols (by positivity) (by positivity)
    _ = (5 * U * A ^ 2) * M * N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hM0) hN0

end DedekindZetaZeroFree.LargeSieve.Sieve

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.ReciprocityPrefixOperator
section












section
noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryPrefix

theorem matrix_form_eq {A B : Type*} [DecidableEq A] [DecidableEq B]
    (R : Finset A) (S : Finset B) (K : B → A → ℂ) (lam : B → ℂ) :
    (∑ a ∈ R, ‖∑ b ∈ S, lam b * K b a‖ ^ 2) =
      ‖(Matrix.toEuclideanLin (fun (a : R) (b : S) => K b a)).toContinuousLinearMap
        (WithLp.toLp 2 (fun b : S => lam b) : EuclideanSpace ℂ S)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_subtype (s := R) (p := fun a => a ∈ R) (fun _ => Iff.rfl)
    (f := fun a => ‖∑ b ∈ S, lam b * K b a‖ ^ 2)]
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  change (∑ b ∈ S, lam b * K b a) = ∑ b : S, K b a * lam b
  rw [Finset.sum_subtype (s := S) (p := fun b => b ∈ S) (fun _ => Iff.rfl)
    (f := fun b => lam b * K b a)]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem matrix_energy_eq {B : Type*} [DecidableEq B]
    (S : Finset B) (lam : B → ℂ) :
    (∑ b ∈ S, ‖lam b‖ ^ 2) =
      ‖(WithLp.toLp 2 (fun b : S => lam b) : EuclideanSpace ℂ S)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_subtype (s := S) (p := fun b => b ∈ S) (fun _ => Iff.rfl)
    (f := fun b => ‖lam b‖ ^ 2)]

theorem matrix_norm_bound {A B : Type*} [DecidableEq A] [DecidableEq B]
    (R : Finset A) (S : Finset B) (K : B → A → ℂ) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ lam : B → ℂ, ∑ a ∈ R, ‖∑ b ∈ S, lam b * K b a‖ ^ 2 ≤
      D * ∑ b ∈ S, ‖lam b‖ ^ 2) :
    ‖(Matrix.toEuclideanLin (fun (a : R) (b : S) => K b a)).toContinuousLinearMap‖ ^ 2 ≤ D := by
  let T := (Matrix.toEuclideanLin (fun (a : R) (b : S) => K b a)).toContinuousLinearMap
  have hT : ‖T‖ ≤ Real.sqrt D := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg D)
    intro v
    let lam : B → ℂ := fun b => if hb : b ∈ S then v ⟨b, hb⟩ else 0
    have hv : (WithLp.toLp 2 (fun b : S => lam b) : EuclideanSpace ℂ S) = v := by
      ext b
      simp [lam]
    have hh := h lam
    rw [matrix_form_eq, matrix_energy_eq, hv] at hh
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    simpa [T, mul_pow, Real.sq_sqrt hD] using hh
  have := pow_le_pow_left₀ (norm_nonneg T) hT 2
  simpa [T, Real.sq_sqrt hD] using this

end DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryPrefix

end

end

section
noncomputable section
open scoped Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryPrefix

theorem variable_partition_bound
    {α β ι κ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq ι] [DecidableEq κ]
    (R : Finset α) (C : Finset β) (P : Finset ι) (Q : Finset κ)
    (row : ι → Finset α) (col : κ → Finset β)
    (hR : R = P.biUnion row) (hC : C = Q.biUnion col)
    (hrow : Set.PairwiseDisjoint (↑P : Set ι) row)
    (hcol : Set.PairwiseDisjoint (↑Q : Set κ) col)
    (K : β → α → ℂ) (lam : β → ℂ) (B : ι → κ → ℝ) (hB : ∀ i ∈ P, ∀ j ∈ Q, 0 ≤ B i j)
    (hblock : ∀ i ∈ P, ∀ j ∈ Q,
      ∑ a ∈ row i, ‖∑ b ∈ col j, lam b * K b a‖ ^ 2 ≤
        B i j * (∑ b ∈ col j, ‖lam b‖ ^ 2)) :
    ∑ a ∈ R, ‖∑ b ∈ C, lam b * K b a‖ ^ 2 ≤
      (Q.card : ℝ) * (∑ i ∈ P, ∑ j ∈ Q, B i j) * (∑ b ∈ C, ‖lam b‖ ^ 2) := by
  classical

  have hcolsum : ∀ a, (∑ b ∈ C, lam b * K b a) = ∑ j ∈ Q, ∑ b ∈ col j, lam b * K b a := by
    intro a
    rw [hC, Finset.sum_biUnion hcol]

  have hpoint : ∀ a ∈ R, ‖∑ b ∈ C, lam b * K b a‖ ^ 2 ≤
      (Q.card : ℝ) * ∑ j ∈ Q, ‖∑ b ∈ col j, lam b * K b a‖ ^ 2 := by
    intro a _
    rw [hcolsum a]
    calc ‖∑ j ∈ Q, ∑ b ∈ col j, lam b * K b a‖ ^ 2
        ≤ (∑ j ∈ Q, ‖∑ b ∈ col j, lam b * K b a‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Q _) 2
      _ ≤ (Q.card : ℝ) * ∑ j ∈ Q, ‖∑ b ∈ col j, lam b * K b a‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq

  have hfactor : (∑ i ∈ P, ∑ a ∈ row i,
        (Q.card : ℝ) * ∑ j ∈ Q, ‖∑ b ∈ col j, lam b * K b a‖ ^ 2)
      = (Q.card : ℝ) * ∑ i ∈ P, ∑ a ∈ row i,
          ∑ j ∈ Q, ‖∑ b ∈ col j, lam b * K b a‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hcollapse : (∑ i ∈ P, ∑ j ∈ Q, B i j * (∑ b ∈ col j, ‖lam b‖ ^ 2))
      ≤ (∑ i ∈ P, ∑ j ∈ Q, B i j) * (∑ b ∈ C, ‖lam b‖ ^ 2) := by
    simp only [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (hB i hi j hj)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro b hb
      rw [hC]
      exact Finset.mem_biUnion.mpr ⟨j, hj, hb⟩
    · intro b _ _; positivity
  calc ∑ a ∈ R, ‖∑ b ∈ C, lam b * K b a‖ ^ 2
      = ∑ i ∈ P, ∑ a ∈ row i, ‖∑ b ∈ C, lam b * K b a‖ ^ 2 := by
        rw [hR, Finset.sum_biUnion hrow]
    _ ≤ ∑ i ∈ P, ∑ a ∈ row i,
          (Q.card : ℝ) * ∑ j ∈ Q, ‖∑ b ∈ col j, lam b * K b a‖ ^ 2 := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun a ha => ?_
        exact hpoint a (by rw [hR]; exact Finset.mem_biUnion.mpr ⟨i, hi, ha⟩)
    _ = (Q.card : ℝ) * ∑ i ∈ P, ∑ a ∈ row i,
          ∑ j ∈ Q, ‖∑ b ∈ col j, lam b * K b a‖ ^ 2 := hfactor
    _ = (Q.card : ℝ) * ∑ i ∈ P, ∑ j ∈ Q, ∑ a ∈ row i,
          ‖∑ b ∈ col j, lam b * K b a‖ ^ 2 := by
        congr 1
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ (Q.card : ℝ) * ∑ i ∈ P, ∑ j ∈ Q, B i j * (∑ b ∈ col j, ‖lam b‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hblock i hi j hj
    _ ≤ (Q.card : ℝ) * ((∑ i ∈ P, ∑ j ∈ Q, B i j) * (∑ b ∈ C, ‖lam b‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcollapse (by positivity)
    _ = _ := by ring

end DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryPrefix

end

end

section
noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryPrefix

theorem phase_transpose_bound
    {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : NormalizedFamilyData Q)
    (R S : Finset (Ideal (𝓞 F)))
    (hR : ∀ a ∈ R, Squarefree a ∧ a ⊔ D.bad = ⊤)
    (hS : ∀ b ∈ S, Squarefree b ∧ b ⊔ D.bad = ⊤)
    (L : ℝ) (hL : 0 ≤ L)
    (hrev : ∀ z : Ideal (𝓞 F) → ℂ,
      (∑ b ∈ S, ‖∑ a ∈ R, z a * (Q.χ a) b‖ ^ 2) ≤
        L * ∑ a ∈ R, ‖z a‖ ^ 2) :
    ∀ z : Ideal (𝓞 F) → ℂ,
      (∑ a ∈ R, ‖∑ b ∈ S, z b * (Q.χ b) a‖ ^ 2) ≤
        (Nat.card Q.G : ℝ) ^ 2 * L * ∑ b ∈ S, ‖z b‖ ^ 2 := by
  letI : Group Q.G := Q.instGroup
  letI : Finite Q.G := Q.instFinite
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  have hrec := (DedekindZetaZeroFree.LargeSieve.algebra_normalized_reciprocity F c Q D.bad
    D.bad_ne_bot D.original_dvd_bad (fun a ha hac =>
      ⟨D.index_dvd_conductor a ha hac, D.conductor_dvd_index_bad a ha hac⟩)).2.1
  let A : Matrix R S ℂ := fun a b => (Q.χ b) a
  let A' : Matrix S R ℂ := fun b a => (Q.χ a) b
  have hn : ‖A'.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ L :=
    matrix_norm_bound S R (fun a b => (Q.χ a) b) L hL hrev
  have hp : ∀ g h : Q.G, ‖Q.C h g‖ ≤ 1 := by
    intro g h
    have h2 := congrArg norm (Q.C_sq h g)
    rw [norm_pow, norm_one] at h2
    nlinarith [norm_nonneg (Q.C h g)]
  have hd := Vendor.FiniteOperator.separated_phase_norm_le A A'
    (fun a => Q.cls a) (fun b => Q.cls b) (fun g h => Q.C h g) hp (by
      intro a b
      dsimp [A, A']
      rw [hrec b a (hS b b.2).1 (hS b b.2).2 (hR a a.2).1 (hR a a.2).2]
      ring)
  have hh := hd.trans (mul_le_mul_of_nonneg_left hn (sq_nonneg _))
  intro z
  rw [matrix_form_eq, matrix_energy_eq]
  let v : EuclideanSpace ℂ S := WithLp.toLp 2 (fun b : S => z b)
  calc
    ‖A.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 ≤
        (‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
    _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖v‖ ^ 2 := by ring
    _ ≤ _ := by
      simpa only [Nat.card_eq_fintype_card] using
        mul_le_mul_of_nonneg_right hh (sq_nonneg ‖v‖)

end DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryPrefix

end

end

section
noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryPrefix
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}

theorem norm_row_le_card_mul (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (S : Finset (Ideal (𝓞 F))) (lam : Ideal (𝓞 F) → ℂ)
    (hSsf : ∀ b ∈ S, Squarefree b ∧ b ⊔ c = ⊤) (a : Ideal (𝓞 F)) :
    ‖∑ b ∈ S, lam b * (Q.χ b) a‖ ^ 2 ≤ (S.card : ℝ) * ∑ b ∈ S, ‖lam b‖ ^ 2 := by
  have h : ‖∑ b ∈ S, lam b * (Q.χ b) a‖ ≤ ∑ b ∈ S, ‖lam b‖ := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun b hb => ?_))
    rw [norm_mul]
    calc ‖lam b‖ * ‖(Q.χ b) a‖ ≤ ‖lam b‖ * 1 :=
          mul_le_mul_of_nonneg_left (quadraticFamily_norm_le_one Q (hSsf b hb).1 (hSsf b hb).2 a)
            (norm_nonneg _)
      _ = ‖lam b‖ := by ring
  calc ‖∑ b ∈ S, lam b * (Q.χ b) a‖ ^ 2 ≤ (∑ b ∈ S, ‖lam b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ (S.card : ℝ) * ∑ b ∈ S, ‖lam b‖ ^ 2 := sq_sum_le_card_mul_sum_sq

theorem sum_sq_le_card_mul_energy (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (R S : Finset (Ideal (𝓞 F))) (lam : Ideal (𝓞 F) → ℂ)
    (hSsf : ∀ b ∈ S, Squarefree b ∧ b ⊔ c = ⊤) :
    ∑ a ∈ R, ‖∑ b ∈ S, lam b * (Q.χ b) a‖ ^ 2
      ≤ (R.card : ℝ) * (S.card : ℝ) * ∑ b ∈ S, ‖lam b‖ ^ 2 := by
  have hE0 : 0 ≤ ∑ b ∈ S, ‖lam b‖ ^ 2 := Finset.sum_nonneg (fun b _ => by positivity)
  calc ∑ a ∈ R, ‖∑ b ∈ S, lam b * (Q.χ b) a‖ ^ 2
      ≤ ∑ _a ∈ R, (S.card : ℝ) * ∑ b ∈ S, ‖lam b‖ ^ 2 :=
        Finset.sum_le_sum (fun a _ => norm_row_le_card_mul Q S lam hSsf a)
    _ = (R.card : ℝ) * ((S.card : ℝ) * ∑ b ∈ S, ‖lam b‖ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (R.card : ℝ) * (S.card : ℝ) * ∑ b ∈ S, ‖lam b‖ ^ 2 := by ring

theorem core_sup_original (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : NormalizedFamilyData Q) {a : Ideal (𝓞 F)} (ha : a ⊔ D.bad = ⊤) :
    a ⊔ c = ⊤ := by
  apply top_unique
  rw [← ha]
  exact sup_le_sup_left (Ideal.le_of_dvd D.original_dvd_bad) a

theorem core_shell_subset (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : NormalizedFamilyData Q) (T : ℝ) :
    paperShell F D.bad T ⊆ paperShell F c T := by
  intro a ha
  obtain ⟨hs, hc, hl, hu⟩ := (mem_paperShell F D.bad T a).mp ha
  exact (mem_paperShell F c T a).mpr ⟨hs, core_sup_original Q D hc, hl, hu⟩

theorem reverse_shell_bound (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : NormalizedFamilyData Q) (T U : ℝ)
    (R S : Finset (Ideal (𝓞 F)))
    (hR : R ⊆ paperShell F D.bad T) (hS : S ⊆ paperShell F D.bad U) :
    ∀ z : Ideal (𝓞 F) → ℂ,
      (∑ b ∈ S, ‖∑ a ∈ R, z a * (Q.χ a) b‖ ^ 2) ≤
        B1 F c Q U T * ∑ a ∈ R, ‖z a‖ ^ 2 := by
  apply Vendor.finite_subrange_bound (paperShell F c U) S
    (paperShell F c T) R
    (hS.trans (core_shell_subset Q D U)) (hR.trans (core_shell_subset Q D T))
    (fun a b => (Q.χ a) b) _ (B1_nonneg Q U T)
  intro z
  exact Q1_le_B1_mul_energy Q U T z

theorem transposed_shell_bound (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : NormalizedFamilyData Q) (T U : ℝ)
    (R S : Finset (Ideal (𝓞 F)))
    (hR : R ⊆ paperShell F D.bad T) (hS : S ⊆ paperShell F D.bad U) :
    ∀ z : Ideal (𝓞 F) → ℂ,
      (∑ a ∈ R, ‖∑ b ∈ S, z b * (Q.χ b) a‖ ^ 2) ≤
        (Nat.card Q.G : ℝ) ^ 2 * B1 F c Q U T * ∑ b ∈ S, ‖z b‖ ^ 2 := by
  apply phase_transpose_bound Q D R S
    (fun a ha => ⟨((mem_paperShell F D.bad T a).mp (hR ha)).1,
      ((mem_paperShell F D.bad T a).mp (hR ha)).2.1⟩)
    (fun b hb => ⟨((mem_paperShell F D.bad U b).mp (hS hb)).1,
      ((mem_paperShell F D.bad U b).mp (hS hb)).2.1⟩)
    _ (B1_nonneg Q U T) (reverse_shell_bound Q D T U R S hR hS)

end DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryPrefix

end

end

section
noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryPrefix
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}

private theorem intersect_partition {A : Type*} [DecidableEq A]
    (R : Finset A) (blocks : ℕ → Finset A) (P : Finset ℕ) (U : Finset A)
    (hU : P.biUnion blocks = U) (hR : R ⊆ U) :
    R = P.biUnion (fun i => R ∩ blocks i) := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · intro ha
    have := hR ha
    rw [← hU, Finset.mem_biUnion] at this
    obtain ⟨i, hi, hai⟩ := this
    exact ⟨i, hi, ha, hai⟩
  · rintro ⟨i, hi, ha, _⟩; exact ha

private theorem intersect_disjoint {A : Type*} [DecidableEq A]
    (R : Finset A) (blocks : ℕ → Finset A) (P : Finset ℕ)
    (h : Set.PairwiseDisjoint (↑P : Set ℕ) blocks) :
    Set.PairwiseDisjoint (↑P : Set ℕ) (fun i => R ∩ blocks i) := by
  intro i hi j hj hij
  exact (h hi hj hij).mono Finset.inter_subset_right Finset.inter_subset_right

def prefixBlock (q : Ideal (𝓞 F)) (X : ℝ) (R : Finset (Ideal (𝓞 F)))
    (i : ℕ) : Finset (Ideal (𝓞 F)) := R ∩ clippedDyadicBlock F q X i

private theorem prefixBlock_zero_card (q : Ideal (𝓞 F)) (X : ℝ)
    (R : Finset (Ideal (𝓞 F))) : (prefixBlock q X R 0).card ≤ 1 := by
  have h : prefixBlock q X R 0 ⊆ {⊤} := by
    intro a ha
    exact (Finset.mem_inter.mp (Finset.mem_inter.mp ha).2).1
  simpa using Finset.card_le_card h

def blockMajorant (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : NormalizedFamilyData Q) (X N : ℝ) (R S : Finset (Ideal (𝓞 F)))
    (i j : ℕ) : ℝ :=
  if i = 0 then ((prefixBlock D.bad (2 * N) S j).card : ℝ)
  else if j = 0 then ((prefixBlock D.bad X R i).card : ℝ)
  else (Nat.card Q.G : ℝ) ^ 2 * B1 F c Q ((2 : ℝ) ^ (j - 1)) ((2 : ℝ) ^ (i - 1))

theorem blockMajorant_nonneg (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : NormalizedFamilyData Q) (X N : ℝ) (R S : Finset (Ideal (𝓞 F)))
    (i j : ℕ) : 0 ≤ blockMajorant Q D X N R S i j := by
  unfold blockMajorant
  split_ifs <;> try positivity
  exact mul_nonneg (sq_nonneg _) (B1_nonneg Q _ _)

theorem prefixBlock_bound (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : NormalizedFamilyData Q) (X N : ℝ) (R S : Finset (Ideal (𝓞 F)))
    (hR : R ⊆ idealAdmissibleFinset F D.bad X)
    (hS : S ⊆ idealAdmissibleFinset F D.bad (2 * N)) (i j : ℕ)
    (z : Ideal (𝓞 F) → ℂ) :
    (∑ a ∈ prefixBlock D.bad X R i,
      ‖∑ b ∈ prefixBlock D.bad (2 * N) S j, z b * (Q.χ b) a‖ ^ 2) ≤
      blockMajorant Q D X N R S i j *
        ∑ b ∈ prefixBlock D.bad (2 * N) S j, ‖z b‖ ^ 2 := by
  have hs : ∀ b ∈ prefixBlock D.bad (2 * N) S j, Squarefree b ∧ b ⊔ c = ⊤ := by
    intro b hb
    have hh := (mem_idealAdmissibleFinset F D.bad (2 * N) b).mp
      (hS (Finset.mem_inter.mp hb).1)
    exact ⟨hh.1, core_sup_original Q D hh.2.1⟩
  have hc := sum_sq_le_card_mul_energy Q (prefixBlock D.bad X R i)
    (prefixBlock D.bad (2 * N) S j) z hs
  by_cases hi : i = 0
  · subst i
    simp only [blockMajorant, if_pos rfl]
    have h0 : ((prefixBlock D.bad X R 0).card : ℝ) ≤ 1 := by
      exact_mod_cast prefixBlock_zero_card D.bad X R
    exact hc.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) h0) (by positivity))
  by_cases hj : j = 0
  · subst j
    simp only [blockMajorant, if_neg hi, if_pos rfl]
    have h0 : ((prefixBlock D.bad (2 * N) S 0).card : ℝ) ≤ 1 := by
      exact_mod_cast prefixBlock_zero_card D.bad (2 * N) S
    exact hc.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) h0) (by positivity))
  obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  simp only [blockMajorant, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  apply transposed_shell_bound Q D ((2 : ℝ) ^ i') ((2 : ℝ) ^ j')
  · intro a ha
    exact (Finset.mem_inter.mp (Finset.mem_inter.mp ha).2).1
  · intro b hb
    exact (Finset.mem_inter.mp (Finset.mem_inter.mp hb).2).1

theorem sum_prefixBlock_card (q : Ideal (𝓞 F)) (X : ℝ) (hX : 1 ≤ X)
    (R : Finset (Ideal (𝓞 F))) (hR : R ⊆ idealAdmissibleFinset F q X) :
    (∑ i ∈ Finset.range (Vendor.dyadicLength X + 1),
      ((prefixBlock q X R i).card : ℝ)) = (R.card : ℝ) := by
  have hp := intersect_partition R (clippedDyadicBlock F q X)
    (Finset.range (Vendor.dyadicLength X + 1)) _
    (biUnion_clippedDyadicBlock F q X hX) hR
  have hd := intersect_disjoint R (clippedDyadicBlock F q X)
    (Finset.range (Vendor.dyadicLength X + 1))
    (pairwiseDisjoint_clippedDyadicBlock F q X hX)
  have hc := Finset.card_biUnion hd
  rw [← hp] at hc
  exact_mod_cast hc.symm

theorem sum_blockMajorant (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : NormalizedFamilyData Q) (X N : ℝ) (hX : 1 ≤ X) (hN : 1 ≤ N)
    (R S : Finset (Ideal (𝓞 F)))
    (hR : R ⊆ idealAdmissibleFinset F D.bad X)
    (hS : S ⊆ idealAdmissibleFinset F D.bad (2 * N)) :
    (∑ i ∈ Finset.range (Vendor.dyadicLength X + 1),
      ∑ j ∈ Finset.range (Vendor.dyadicLength (2 * N) + 1),
        blockMajorant Q D X N R S i j) ≤
      (R.card : ℝ) + (S.card : ℝ) +
        (Nat.card Q.G : ℝ) ^ 2 *
          (∑ i ∈ Finset.range (Vendor.dyadicLength X),
            ∑ j ∈ Finset.range (Vendor.dyadicLength (2 * N)),
              B1 F c Q ((2 : ℝ) ^ j) ((2 : ℝ) ^ i)) := by
  rw [Finset.sum_range_succ']
  have hrow0 : (∑ j ∈ Finset.range (Vendor.dyadicLength (2 * N) + 1),
      blockMajorant Q D X N R S 0 j) = (S.card : ℝ) := by
    simp only [blockMajorant, if_pos rfl]
    exact sum_prefixBlock_card D.bad (2 * N) (by linarith) S hS
  rw [hrow0]
  have hsum : (∑ i ∈ Finset.range (Vendor.dyadicLength X),
      ∑ j ∈ Finset.range (Vendor.dyadicLength (2 * N) + 1),
        blockMajorant Q D X N R S (i + 1) j) =
      (∑ i ∈ Finset.range (Vendor.dyadicLength X),
        ((prefixBlock D.bad X R (i + 1)).card : ℝ)) +
        (Nat.card Q.G : ℝ) ^ 2 *
          (∑ i ∈ Finset.range (Vendor.dyadicLength X),
            ∑ j ∈ Finset.range (Vendor.dyadicLength (2 * N)),
              B1 F c Q ((2 : ℝ) ^ j) ((2 : ℝ) ^ i)) := by
    simp_rw [Finset.sum_range_succ']
    simp only [blockMajorant, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      if_false, if_true, Nat.add_sub_cancel]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsum]
  have hr := sum_prefixBlock_card D.bad X hX R hR
  rw [Finset.sum_range_succ'] at hr
  have hle : (∑ i ∈ Finset.range (Vendor.dyadicLength X),
      ((prefixBlock D.bad X R (i + 1)).card : ℝ)) ≤ (R.card : ℝ) := by
    have : 0 ≤ ((prefixBlock D.bad X R 0).card : ℝ) := by positivity
    linarith
  linarith

theorem assembled_prefix_bound (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : NormalizedFamilyData Q) (X N : ℝ) (hX : 1 ≤ X) (hN : 1 ≤ N)
    (R S : Finset (Ideal (𝓞 F)))
    (hR : R ⊆ idealAdmissibleFinset F D.bad X)
    (hS : S ⊆ idealAdmissibleFinset F D.bad (2 * N))
    (z : Ideal (𝓞 F) → ℂ) :
    (∑ a ∈ R, ‖∑ b ∈ S, z b * (Q.χ b) a‖ ^ 2) ≤
      ((Vendor.dyadicLength (2 * N) + 1 : ℕ) : ℝ) *
        ((R.card : ℝ) + (S.card : ℝ) + (Nat.card Q.G : ℝ) ^ 2 *
          (∑ i ∈ Finset.range (Vendor.dyadicLength X),
            ∑ j ∈ Finset.range (Vendor.dyadicLength (2 * N)),
              B1 F c Q ((2 : ℝ) ^ j) ((2 : ℝ) ^ i))) *
        (∑ b ∈ S, ‖z b‖ ^ 2) := by
  have h2N : 1 ≤ 2 * N := by linarith
  have hpart := variable_partition_bound R S
    (Finset.range (Vendor.dyadicLength X + 1))
    (Finset.range (Vendor.dyadicLength (2 * N) + 1))
    (prefixBlock D.bad X R) (prefixBlock D.bad (2 * N) S)
    (intersect_partition R _ _ _ (biUnion_clippedDyadicBlock F D.bad X hX) hR)
    (intersect_partition S _ _ _ (biUnion_clippedDyadicBlock F D.bad (2 * N) h2N) hS)
    (intersect_disjoint R _ _ (pairwiseDisjoint_clippedDyadicBlock F D.bad X hX))
    (intersect_disjoint S _ _ (pairwiseDisjoint_clippedDyadicBlock F D.bad (2 * N) h2N))
    (fun b a => (Q.χ b) a) z (blockMajorant Q D X N R S)
    (fun i _ j _ => blockMajorant_nonneg Q D X N R S i j)
    (fun i _ j _ => prefixBlock_bound Q D X N R S hR hS i j z)
  simp only [Finset.card_range] at hpart
  exact hpart.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_blockMajorant Q D X N hX hN R S hR hS)
      (by positivity)) (by positivity))

end DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryPrefix

end

end

section

noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryPrefix

theorem core_prefix_operator_bound
    {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : NormalizedFamilyData Q) :
    ∃ H : ℝ, 0 < H ∧ ∀ X N : ℝ, 1 ≤ X → 1 ≤ N →
      ∀ R S : Finset (Ideal (𝓞 F)),
        R ⊆ idealAdmissibleFinset F D.bad X →
        S ⊆ idealAdmissibleFinset F D.bad (2 * N) →
        ∀ z : Ideal (𝓞 F) → ℂ,
          (∑ a ∈ R, ‖∑ u ∈ S, z u * (Q.χ u) a‖ ^ 2) ≤
            H * MainBoundaryBound.shellPrefixEnvelope F c Q X N *
              (∑ u ∈ S, ‖z u‖ ^ 2) := by
  obtain ⟨C, hC, _, hcount⟩ := DedekindZetaZeroFree.LargeSieve.exists_ideal_count_bound_finset F
  let H : ℝ := 2 * C + (Nat.card Q.G : ℝ) ^ 2
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨H, hH, ?_⟩
  intro X N hX hN R S hR hS z
  have hRc : (R.card : ℝ) ≤ C * X := hcount X hX R (fun a ha =>
    ((mem_idealAdmissibleFinset F D.bad X a).mp (hR ha)).2.2)
  have hSc : (S.card : ℝ) ≤ C * (2 * N) := hcount (2 * N) (by linarith) S (fun b hb =>
    ((mem_idealAdmissibleFinset F D.bad (2 * N) b).mp (hS hb)).2.2)
  let T : ℝ := ∑ i ∈ Finset.range (Vendor.dyadicLength X),
    ∑ j ∈ Finset.range (Vendor.dyadicLength (2 * N)),
      B1 F c Q ((2 : ℝ) ^ j) ((2 : ℝ) ^ i)
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => B1_nonneg Q _ _
  have hC0 : 0 ≤ C := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hinner : (R.card : ℝ) + (S.card : ℝ) + (Nat.card Q.G : ℝ) ^ 2 * T ≤
      H * (1 + X + N + T) := by
    have hRc' : (R.card : ℝ) ≤ (2 * C) * X := by nlinarith
    have hSc' : (S.card : ℝ) ≤ (2 * C) * N := by nlinarith
    have hH2 : 2 * C ≤ H := by dsimp [H]; nlinarith [sq_nonneg (Nat.card Q.G : ℝ)]
    have hHG : (Nat.card Q.G : ℝ) ^ 2 ≤ H := by dsimp [H]; linarith
    have hx := mul_le_mul_of_nonneg_right hH2 hX0
    have hn := mul_le_mul_of_nonneg_right hH2 hN0
    have ht := mul_le_mul_of_nonneg_right hHG hT
    nlinarith
  have hh := assembled_prefix_bound Q D X N hX hN R S hR hS z
  calc
    _ ≤ ((Vendor.dyadicLength (2 * N) + 1 : ℕ) : ℝ) *
        ((R.card : ℝ) + (S.card : ℝ) + (Nat.card Q.G : ℝ) ^ 2 * T) *
        (∑ b ∈ S, ‖z b‖ ^ 2) := hh
    _ ≤ ((Vendor.dyadicLength (2 * N) + 1 : ℕ) : ℝ) *
        (H * (1 + X + N + T)) * (∑ b ∈ S, ‖z b‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner (by positivity))
        (by positivity)
    _ = _ := by unfold MainBoundaryBound.shellPrefixEnvelope; dsimp [T]; ring

end DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryPrefix

end

end

end
