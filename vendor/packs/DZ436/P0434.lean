-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import DZ436.P0424
public import DZ436.P0397
public import DZ436.P0379
public import DZ436.P0413
public import DZ436.P0404
public import DZ436.P0372
public import DZ436.P0240
public import DZ436.P0292
public import DZ436.P0422
public import DZ436.P0228
public import DZ436.P0426
public import DZ436.P0296
public import DZ436.P0257
public import DZ436.P0319

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Analysis.FiniteWeightedGramBounds
section






/-
https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/DirichletL/QuadraticSieve/InitialBound.lean
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/OAI/NumberTheory/DirichletL/QuadraticSieve/InitialBound.lean.
Source: github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/DirichletL/QuadraticSieve/InitialBound.lean.
-/

namespace DedekindZetaZeroFree.LargeSieve.Vendor

open scoped NumberField Classical

private lemma mul_sum_sum_eq {ι : Type*} (a : ℂ) (f g : ι → ℂ) (s : Finset ι) :
    a * (∑ i ∈ s, f i) * (∑ i ∈ s, g i) = ∑ i ∈ s, ∑ j ∈ s, a * f i * g j := by
  have h1 : a * (∑ i ∈ s, f i) = ∑ i ∈ s, a * f i := Finset.mul_sum ..
  rw [h1, Finset.sum_mul_sum]

private lemma energy_gram_identity {α β : Type*} (R : Finset α) (S : Finset β)
    (w : α → ℝ) (k : β → α → ℂ) (lam : β → ℂ) :
    ((∑ a ∈ R, w a * ‖∑ b ∈ S, lam b * k b a‖ ^ 2 : ℝ) : ℂ) =
      ∑ b ∈ S, ∑ d ∈ S, (starRingEnd ℂ) (lam b) * lam d *
        (∑ a ∈ R, (w a : ℂ) * k d a * (starRingEnd ℂ) (k b a)) := by
  rw [Complex.ofReal_sum]
  trans ∑ a ∈ R, (w a : ℂ) * ((‖∑ b ∈ S, lam b * k b a‖ : ℂ)) ^ 2
  · exact Finset.sum_congr rfl (fun a _ => by rw [Complex.ofReal_mul, Complex.ofReal_pow])
  trans ∑ a ∈ R, ∑ b ∈ S, ∑ d ∈ S,
      (w a : ℂ) * ((starRingEnd ℂ) (lam b) * (starRingEnd ℂ) (k b a)) * (lam d * k d a)
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    have hconj : (starRingEnd ℂ) (∑ b ∈ S, lam b * k b a) =
        ∑ b ∈ S, (starRingEnd ℂ) (lam b) * (starRingEnd ℂ) (k b a) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun b _ => map_mul _ _ _)
    calc (w a : ℂ) * ((‖∑ b ∈ S, lam b * k b a‖ : ℂ)) ^ 2
        = (w a : ℂ) * (starRingEnd ℂ) (∑ b ∈ S, lam b * k b a) * (∑ b ∈ S, lam b * k b a) := by
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
          ring
      _ = (w a : ℂ) * (∑ b ∈ S, (starRingEnd ℂ) (lam b) * (starRingEnd ℂ) (k b a)) *
            (∑ d ∈ S, lam d * k d a) := by rw [hconj]
      _ = ∑ b ∈ S, ∑ d ∈ S,
            (w a : ℂ) * ((starRingEnd ℂ) (lam b) * (starRingEnd ℂ) (k b a)) * (lam d * k d a) :=
          mul_sum_sum_eq _ _ _ _
  · trans ∑ b ∈ S, ∑ d ∈ S, ∑ a ∈ R,
        (w a : ℂ) * ((starRingEnd ℂ) (lam b) * (starRingEnd ℂ) (k b a)) * (lam d * k d a)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun d _ => ?_))
      trans ∑ a ∈ R, ((starRingEnd ℂ) (lam b) * lam d) *
            ((w a : ℂ) * k d a * (starRingEnd ℂ) (k b a))
      · exact Finset.sum_congr rfl (fun a _ => by ring)
      · rw [← Finset.mul_sum]

private lemma gram_form_bound {β : Type*} (S : Finset β) (M : β → β → ℂ) (v : β → ℂ)
    (D H : ℝ) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hdiag : ∀ b ∈ S, ‖M b b‖ ≤ D)
    (hoff : ∀ b ∈ S, ∀ d ∈ S, b ≠ d → ‖M b d‖ ≤ H) :
    ‖∑ b ∈ S, ∑ d ∈ S, (starRingEnd ℂ) (v b) * v d * M d b‖ ≤
      (D + H * (S.card : ℝ)) * ∑ b ∈ S, ‖v b‖ ^ 2 := by
  have h1 : ‖∑ b ∈ S, ∑ d ∈ S, (starRingEnd ℂ) (v b) * v d * M d b‖
      ≤ ∑ b ∈ S, ∑ d ∈ S, ‖v b‖ * ‖v d‖ * ‖M d b‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b hb => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d hd => ?_))
    rw [norm_mul, norm_mul, Complex.norm_conj]
  have h2 : ∑ b ∈ S, ∑ d ∈ S, ‖v b‖ * ‖v d‖ * ‖M d b‖
      ≤ ∑ b ∈ S, ∑ d ∈ S, ‖v b‖ * ‖v d‖ * (if d = b then D else H) := by
    refine Finset.sum_le_sum (fun b hb => Finset.sum_le_sum (fun d hd => ?_))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases h : d = b
    · rw [h, if_pos rfl]; exact hdiag b hb
    · rw [if_neg h]; exact hoff d hd b hb h
  have hErase : ∑ b ∈ S, ∑ d ∈ S.erase b, ‖v b‖ * ‖v d‖ ≤ (∑ b ∈ S, ‖v b‖) ^ 2 := by
    have hsub : ∀ b ∈ S, ∑ d ∈ S.erase b, ‖v b‖ * ‖v d‖ ≤ ∑ d ∈ S, ‖v b‖ * ‖v d‖ := by
      intro b hb
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) ?_
      intro d hd _
      positivity
    calc ∑ b ∈ S, ∑ d ∈ S.erase b, ‖v b‖ * ‖v d‖
        ≤ ∑ b ∈ S, ∑ d ∈ S, ‖v b‖ * ‖v d‖ := Finset.sum_le_sum hsub
      _ = (∑ b ∈ S, ‖v b‖) ^ 2 := by rw [sq, ← Finset.sum_mul_sum]
  have hCS : (∑ b ∈ S, ‖v b‖) ^ 2 ≤ (S.card : ℝ) * ∑ b ∈ S, ‖v b‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun b => ‖v b‖) (fun _ => (1:ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
    linarith [h]
  have hsplit : ∀ b ∈ S, ∑ d ∈ S, ‖v b‖ * ‖v d‖ * (if d = b then D else H)
      = ‖v b‖ * ‖v b‖ * D + ∑ d ∈ S.erase b, ‖v b‖ * ‖v d‖ * H := by
    intro b hb
    rw [← Finset.sum_erase_add S (fun d => ‖v b‖ * ‖v d‖ * (if d = b then D else H)) hb]
    have hs : ∑ x ∈ S.erase b, ‖v b‖ * ‖v x‖ * (if x = b then D else H)
        = ∑ x ∈ S.erase b, ‖v b‖ * ‖v x‖ * H :=
      Finset.sum_congr rfl (fun d hd => by
        have hdb : d ≠ b := (Finset.mem_erase.mp hd).1
        simp [hdb])
    rw [hs, if_pos rfl]
    ring
  have hsum : ∑ b ∈ S, ∑ d ∈ S, ‖v b‖ * ‖v d‖ * (if d = b then D else H)
      = D * ∑ b ∈ S, ‖v b‖ ^ 2 + H * ∑ b ∈ S, ∑ d ∈ S.erase b, ‖v b‖ * ‖v d‖ := by
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_mul]
      have : ∑ b ∈ S, ‖v b‖ * ‖v b‖ = ∑ b ∈ S, ‖v b‖ ^ 2 :=
        Finset.sum_congr rfl (fun b _ => by ring)
      rw [this]; ring
    · have h : ∀ b ∈ S, ∑ d ∈ S.erase b, ‖v b‖ * ‖v d‖ * H
          = (∑ d ∈ S.erase b, ‖v b‖ * ‖v d‖) * H :=
        fun b _ => (Finset.sum_mul (S.erase b) (fun d => ‖v b‖ * ‖v d‖) H).symm
      rw [Finset.sum_congr rfl h, ← Finset.sum_mul, mul_comm]
  have h3 : ∑ b ∈ S, ∑ d ∈ S, ‖v b‖ * ‖v d‖ * (if d = b then D else H)
      ≤ (D + H * (S.card : ℝ)) * ∑ b ∈ S, ‖v b‖ ^ 2 := by
    calc ∑ b ∈ S, ∑ d ∈ S, ‖v b‖ * ‖v d‖ * (if d = b then D else H)
        = D * ∑ b ∈ S, ‖v b‖ ^ 2 + H * ∑ b ∈ S, ∑ d ∈ S.erase b, ‖v b‖ * ‖v d‖ := hsum
      _ ≤ D * ∑ b ∈ S, ‖v b‖ ^ 2 + H * (∑ b ∈ S, ‖v b‖) ^ 2 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hErase hH)
      _ ≤ D * ∑ b ∈ S, ‖v b‖ ^ 2 + H * ((S.card : ℝ) * ∑ b ∈ S, ‖v b‖ ^ 2) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hCS hH)
      _ = (D + H * (S.card : ℝ)) * ∑ b ∈ S, ‖v b‖ ^ 2 := by ring
  calc ‖∑ b ∈ S, ∑ d ∈ S, (starRingEnd ℂ) (v b) * v d * M d b‖
      ≤ ∑ b ∈ S, ∑ d ∈ S, ‖v b‖ * ‖v d‖ * ‖M d b‖ := h1
    _ ≤ ∑ b ∈ S, ∑ d ∈ S, ‖v b‖ * ‖v d‖ * (if d = b then D else H) := h2
    _ ≤ (D + H * (S.card : ℝ)) * ∑ b ∈ S, ‖v b‖ ^ 2 := h3

theorem finite_weighted_gram_bound {α β : Type*}
    (R : Finset α) (S : Finset β) (w : α → ℝ) (k : β → α → ℂ) (lam : β → ℂ)
    (D H : ℝ) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hw : ∀ a ∈ R, 0 ≤ w a)
    (hdiag : ∀ b ∈ S,
      ‖∑ a ∈ R, (w a : ℂ) * k b a * (starRingEnd ℂ) (k b a)‖ ≤ D)
    (hoff : ∀ b ∈ S, ∀ d ∈ S, b ≠ d →
      ‖∑ a ∈ R, (w a : ℂ) * k b a * (starRingEnd ℂ) (k d a)‖ ≤ H) :
    ∑ a ∈ R, w a * ‖∑ b ∈ S, lam b * k b a‖ ^ 2 ≤
      (D + H * (S.card : ℝ)) * ∑ b ∈ S, ‖lam b‖ ^ 2 := by
  have hE : ∑ a ∈ R, w a * ‖∑ b ∈ S, lam b * k b a‖ ^ 2 =
      (∑ b ∈ S, ∑ d ∈ S, (starRingEnd ℂ) (lam b) * lam d *
        (∑ a ∈ R, (w a : ℂ) * k d a * (starRingEnd ℂ) (k b a))).re := by
    rw [← energy_gram_identity R S w k lam, Complex.ofReal_re]
  have hb := gram_form_bound S
    (fun b d => ∑ a ∈ R, (w a : ℂ) * k b a * (starRingEnd ℂ) (k d a)) lam D H hD hH hdiag hoff
  calc ∑ a ∈ R, w a * ‖∑ b ∈ S, lam b * k b a‖ ^ 2
      = (∑ b ∈ S, ∑ d ∈ S, (starRingEnd ℂ) (lam b) * lam d *
          (∑ a ∈ R, (w a : ℂ) * k d a * (starRingEnd ℂ) (k b a))).re := hE
    _ ≤ ‖∑ b ∈ S, ∑ d ∈ S, (starRingEnd ℂ) (lam b) * lam d *
          (∑ a ∈ R, (w a : ℂ) * k d a * (starRingEnd ℂ) (k b a))‖ := Complex.re_le_norm _
    _ ≤ (D + H * (S.card : ℝ)) * ∑ b ∈ S, ‖lam b‖ ^ 2 := hb

theorem finite_weighted_gram_bound_subset {α β : Type*}
    (R0 R : Finset α) (S : Finset β) (w : α → ℝ) (k : β → α → ℂ) (lam : β → ℂ)
    (D H : ℝ) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hw : ∀ a ∈ R, 0 ≤ w a) (hsub : R0 ⊆ R) (hw0 : ∀ a ∈ R0, 1 ≤ w a)
    (hdiag : ∀ b ∈ S,
      ‖∑ a ∈ R, (w a : ℂ) * k b a * (starRingEnd ℂ) (k b a)‖ ≤ D)
    (hoff : ∀ b ∈ S, ∀ d ∈ S, b ≠ d →
      ‖∑ a ∈ R, (w a : ℂ) * k b a * (starRingEnd ℂ) (k d a)‖ ≤ H) :
    ∑ a ∈ R0, ‖∑ b ∈ S, lam b * k b a‖ ^ 2 ≤
      (D + H * (S.card : ℝ)) * ∑ b ∈ S, ‖lam b‖ ^ 2 := by
  refine le_trans ?_ (finite_weighted_gram_bound R S w k lam D H hD hH hw hdiag hoff)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun a ha _ => mul_nonneg (hw a ha) (sq_nonneg _)))
  exact Finset.sum_le_sum (fun a ha => le_mul_of_one_le_left (sq_nonneg _) (hw0 a ha))

end DedekindZetaZeroFree.LargeSieve.Vendor

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.SectorGramEstimate
section









namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

private lemma gram_sum_eq (F : Type) [Field F] [NumberField F]
    {c : Ideal (𝓞 F)} (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (M : ℝ) (b d : Ideal (𝓞 F)) :
    (∑ a ∈ (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2 : ℝ) * M)).filter (fun I => I ≠ ⊥),
        ((DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight ((Ideal.absNorm a : ℝ) / M) : ℂ) *
          (Q.χ b) a * (starRingEnd ℂ) ((Q.χ d) a)))
      = initialGram F Q M b d := by
  simp only [initialGram, initialTheta, mul_assoc]

theorem initial_conditional_sector
    (F : Type) [Field F] [NumberField F]
    (ε D H : ℝ) (hε : 0 < ε) (hD : 0 ≤ D) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c),
        (∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
          ∀ b ∈ paperShell F c N, ‖initialGram F Q M b b‖ ≤ D * M) →
        (∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
          ∀ b1 ∈ paperShell F c N, ∀ b2 ∈ paperShell F c N,
            Q.cls b1 = Q.cls b2 → b1 ≠ b2 →
              ‖initialGram F Q M b1 b2‖ ≤ H * Real.rpow N (1 + ε)) →
        ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
          ∀ (g : Q.G) (lam : Ideal (𝓞 F) → ℂ),
            (∑ a ∈ paperShell F c M,
              ‖∑ b ∈ (paperShell F c N).filter (fun b => Q.cls b = g),
                lam b * (Q.χ b) a‖ ^ 2) ≤
              C * (M + Real.rpow N (2 + ε)) *
                ∑ b ∈ (paperShell F c N).filter (fun b => Q.cls b = g),
                  ‖lam b‖ ^ 2 := by
  obtain ⟨CF, hCF1, -, hCF⟩ := DedekindZetaZeroFree.LargeSieve.exists_ideal_count_bound_finset F
  refine ⟨max D (2 * CF * H), ?_, ?_⟩
  · exact le_trans hD (le_max_left _ _)
  intro c Q hdiag0 hoff0 M N hM hN g lam
  set R : Finset (Ideal (𝓞 F)) :=
    (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2 : ℝ) * M)).filter (fun I => I ≠ ⊥) with hR
  set w : Ideal (𝓞 F) → ℝ :=
    fun a => DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight ((Ideal.absNorm a : ℝ) / M) with hw
  set S : Finset (Ideal (𝓞 F)) := (paperShell F c N).filter (fun b => Q.cls b = g) with hS
  have hMpos : 0 < M := by linarith
  have hNpos : 0 < N := by linarith
  have hDM : 0 ≤ D * M := mul_nonneg hD (by linarith)
  have hrpow1 : 0 ≤ Real.rpow N (1 + ε) := Real.rpow_nonneg (by linarith) _
  have hHr : 0 ≤ H * Real.rpow N (1 + ε) := mul_nonneg hH hrpow1
  have hsub : paperShell F c M ⊆ R := by
    intro a ha
    rw [hR, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [DedekindZetaZeroFree.LargeSieve.mem_boundedNormIdeals]
      have hmem := (mem_paperShell F c M a).mp ha
      linarith [hmem.2.2.2]
    · intro hbot
      have hmem := (mem_paperShell F c M a).mp ha
      exact not_squarefree_zero (hbot ▸ hmem.1)
  have hw_nonneg : ∀ a ∈ R, 0 ≤ w a := by
    intro a _
    rw [hw]
    exact DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight_nonneg _
  have hw0 : ∀ a ∈ paperShell F c M, 1 ≤ w a := by
    intro a ha
    rw [hw]
    have hmem := (mem_paperShell F c M a).mp ha
    have h1 : 1 ≤ (Ideal.absNorm a : ℝ) / M := by
      rw [one_le_div hMpos]; linarith [hmem.2.2.1]
    have h2 : (Ideal.absNorm a : ℝ) / M ≤ 2 := by
      rw [div_le_iff₀ hMpos]; linarith [hmem.2.2.2]
    exact le_of_eq (DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight_eq_one h1 h2).symm
  have gram_eq : ∀ b d : Ideal (𝓞 F),
      (∑ a ∈ R, (w a : ℂ) * (Q.χ b) a * (starRingEnd ℂ) ((Q.χ d) a))
        = initialGram F Q M b d := by
    intro b d
    rw [hR, hw]
    exact gram_sum_eq F Q M b d
  have hdiag : ∀ b ∈ S,
      ‖∑ a ∈ R, (w a : ℂ) * (Q.χ b) a * (starRingEnd ℂ) ((Q.χ b) a)‖ ≤ D * M := by
    intro b hb
    rw [hS, Finset.mem_filter] at hb
    rw [gram_eq b b]
    exact hdiag0 M N hM hN b hb.1
  have hoff : ∀ b ∈ S, ∀ d ∈ S, b ≠ d →
      ‖∑ a ∈ R, (w a : ℂ) * (Q.χ b) a * (starRingEnd ℂ) ((Q.χ d) a)‖
        ≤ H * Real.rpow N (1 + ε) := by
    intro b hb d hd hne
    rw [hS, Finset.mem_filter] at hb hd
    have hcls : Q.cls b = Q.cls d := by rw [hb.2, hd.2]
    rw [gram_eq b d]
    exact hoff0 M N hM hN b hb.1 d hd.1 hcls hne
  have key := DedekindZetaZeroFree.LargeSieve.Vendor.finite_weighted_gram_bound_subset
    (paperShell F c M) R S w (fun b a => (Q.χ b) a) lam
    (D * M) (H * Real.rpow N (1 + ε)) hDM hHr hw_nonneg hsub hw0 hdiag hoff
  have hSsub : ∀ I ∈ S, (Ideal.absNorm I : ℝ) ≤ 2 * N := by
    intro I hI
    rw [hS, Finset.mem_filter] at hI
    exact ((mem_paperShell F c N I).mp hI.1).2.2.2
  have hScard : (S.card : ℝ) ≤ CF * (2 * N) :=
    hCF (2 * N) (by linarith) S hSsub
  have hT : 0 ≤ ∑ b ∈ S, ‖lam b‖ ^ 2 :=
    Finset.sum_nonneg (fun b _ => sq_nonneg _)
  have hcoeff : D * M + (H * Real.rpow N (1 + ε)) * (S.card : ℝ)
      ≤ max D (2 * CF * H) * (M + Real.rpow N (2 + ε)) := by
    have step1 : (H * Real.rpow N (1 + ε)) * (S.card : ℝ)
        ≤ (H * Real.rpow N (1 + ε)) * (CF * (2 * N)) :=
      mul_le_mul_of_nonneg_left hScard hHr
    have hr : Real.rpow N (2 + ε) = Real.rpow N (1 + ε) * N := by
      rw [show (2 : ℝ) + ε = (1 + ε) + 1 by ring]
      change N ^ ((1 + ε) + 1) = N ^ (1 + ε) * N
      rw [Real.rpow_add hNpos, Real.rpow_one]
    have heq : (H * Real.rpow N (1 + ε)) * (CF * (2 * N))
        = 2 * CF * H * Real.rpow N (2 + ε) := by
      rw [hr]; ring
    have hDM' : D * M ≤ max D (2 * CF * H) * M :=
      mul_le_mul_of_nonneg_right (le_max_left D (2 * CF * H)) (by linarith)
    have h2 : 2 * CF * H * Real.rpow N (2 + ε)
        ≤ max D (2 * CF * H) * Real.rpow N (2 + ε) :=
      mul_le_mul_of_nonneg_right (le_max_right D (2 * CF * H))
        (Real.rpow_nonneg (by linarith) _)
    calc D * M + (H * Real.rpow N (1 + ε)) * (S.card : ℝ)
        ≤ D * M + 2 * CF * H * Real.rpow N (2 + ε) := by
          have := heq ▸ step1
          linarith
      _ ≤ max D (2 * CF * H) * M + max D (2 * CF * H) * Real.rpow N (2 + ε) := by
          linarith
      _ = max D (2 * CF * H) * (M + Real.rpow N (2 + ε)) := by ring
  calc ∑ a ∈ paperShell F c M, ‖∑ b ∈ S, lam b * (Q.χ b) a‖ ^ 2
      ≤ (D * M + (H * Real.rpow N (1 + ε)) * (S.card : ℝ)) * ∑ b ∈ S, ‖lam b‖ ^ 2 :=
        key
    _ ≤ (max D (2 * CF * H) * (M + Real.rpow N (2 + ε))) * ∑ b ∈ S, ‖lam b‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff hT

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.GramBoundsToExponentTwo
section






namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

theorem initial_gram_to_exponent
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (hdiag : ∃ D : ℝ, 0 ≤ D ∧
      ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
        ∀ b ∈ paperShell F c N, ‖initialGram F Q M b b‖ ≤ D * M)
    (hoffdiag : ∀ ε : ℝ, 0 < ε → ∃ H : ℝ, 0 ≤ H ∧
      ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
        ∀ b1 ∈ paperShell F c N, ∀ b2 ∈ paperShell F c N,
          Q.cls b1 = Q.cls b2 → b1 ≠ b2 →
            ‖initialGram F Q M b1 b2‖ ≤ H * Real.rpow N (1 + ε)) :
    HasSieveExponent F c Q (2 : ℝ) := by
  intro ε hε
  obtain ⟨D, hD, hDiag⟩ := hdiag
  obtain ⟨H, hH, hOff⟩ := hoffdiag ε hε
  obtain ⟨C₀, hC₀, hSect⟩ := initial_conditional_sector F ε D H hε hD hH
  letI : Finite Q.G := Q.instFinite
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  refine ⟨(Fintype.card Q.G : ℝ) * C₀, by positivity, ?_⟩
  intro M N hM hN
  have hcs : ∀ z : Q.G → ℂ, ‖∑ g, z g‖ ^ 2 ≤ (Fintype.card Q.G : ℝ) * ∑ g, ‖z g‖ ^ 2 := by
    intro z
    have h1 : ‖∑ g, z g‖ ≤ ∑ g, ‖z g‖ := norm_sum_le _ _
    have h2 : (∑ g, ‖z g‖) ^ 2 ≤ (Fintype.card Q.G : ℝ) * ∑ g, ‖z g‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Q.G)) (f := fun g => ‖z g‖)
      simpa [Finset.card_univ] using this
    calc ‖∑ g, z g‖ ^ 2 ≤ (∑ g, ‖z g‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
  have hQ1 : ∀ lam : Ideal (𝓞 F) → ℂ, energy F c N lam ≤ 1 →
      Q1 F c Q M N lam ≤ (Fintype.card Q.G : ℝ) * C₀ * (M + Real.rpow N (2 + ε)) := by
    intro lam hlam
    have hrow : ∀ a : Ideal (𝓞 F), rowSum Q N lam a =
        ∑ g : Q.G, ∑ b ∈ (paperShell F c N).filter (fun b => Q.cls b = g),
          lam b * (Q.χ b) a := by
      intro a
      rw [rowSum]
      exact (Finset.sum_fiberwise (paperShell F c N) Q.cls (fun b => lam b * (Q.χ b) a)).symm
    have hfib : ∑ g : Q.G, ∑ b ∈ (paperShell F c N).filter (fun b => Q.cls b = g), ‖lam b‖ ^ 2
        = energy F c N lam := by
      rw [energy]
      exact Finset.sum_fiberwise (paperShell F c N) Q.cls (fun b => ‖lam b‖ ^ 2)
    have hsec : ∀ g : Q.G,
        ∑ a ∈ paperShell F c M,
            ‖∑ b ∈ (paperShell F c N).filter (fun b => Q.cls b = g),
              lam b * (Q.χ b) a‖ ^ 2 ≤
          C₀ * (M + Real.rpow N (2 + ε)) *
            ∑ b ∈ (paperShell F c N).filter (fun b => Q.cls b = g), ‖lam b‖ ^ 2 :=
      fun g => hSect c Q hDiag hOff M N hM hN g lam
    have hfac : 0 ≤ C₀ * (M + Real.rpow N (2 + ε)) :=
      mul_nonneg hC₀ (add_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
    calc Q1 F c Q M N lam
        = ∑ a ∈ paperShell F c M,
            ‖∑ g : Q.G, ∑ b ∈ (paperShell F c N).filter (fun b => Q.cls b = g),
              lam b * (Q.χ b) a‖ ^ 2 := by
          rw [Q1]
          exact Finset.sum_congr rfl (fun a _ => by rw [hrow a])
      _ ≤ ∑ a ∈ paperShell F c M, (Fintype.card Q.G : ℝ) *
            ∑ g : Q.G, ‖∑ b ∈ (paperShell F c N).filter (fun b => Q.cls b = g),
              lam b * (Q.χ b) a‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro a _
          exact hcs _
      _ = (Fintype.card Q.G : ℝ) * ∑ a ∈ paperShell F c M,
            ∑ g : Q.G, ‖∑ b ∈ (paperShell F c N).filter (fun b => Q.cls b = g),
              lam b * (Q.χ b) a‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ = (Fintype.card Q.G : ℝ) * ∑ g : Q.G,
            ∑ a ∈ paperShell F c M, ‖∑ b ∈ (paperShell F c N).filter (fun b => Q.cls b = g),
              lam b * (Q.χ b) a‖ ^ 2 := by
          rw [Finset.sum_comm]
      _ ≤ (Fintype.card Q.G : ℝ) * ∑ g : Q.G,
            C₀ * (M + Real.rpow N (2 + ε)) *
              ∑ b ∈ (paperShell F c N).filter (fun b => Q.cls b = g), ‖lam b‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro g _
          exact hsec g
      _ = (Fintype.card Q.G : ℝ) * (C₀ * (M + Real.rpow N (2 + ε)) *
            ∑ g : Q.G, ∑ b ∈ (paperShell F c N).filter (fun b => Q.cls b = g), ‖lam b‖ ^ 2) := by
          rw [← Finset.mul_sum]
      _ = (Fintype.card Q.G : ℝ) * (C₀ * (M + Real.rpow N (2 + ε)) * energy F c N lam) := by
          rw [hfib]
      _ ≤ (Fintype.card Q.G : ℝ) * (C₀ * (M + Real.rpow N (2 + ε)) * 1) := by
          apply mul_le_mul_of_nonneg_left _
          · positivity
          · exact mul_le_mul_of_nonneg_left hlam hfac
      _ = (Fintype.card Q.G : ℝ) * (C₀ * (M + Real.rpow N (2 + ε))) := by rw [mul_one]
      _ = (Fintype.card Q.G : ℝ) * C₀ * (M + Real.rpow N (2 + ε)) := by ac_rfl
  have hB1 : B1 F c Q M N ≤ (Fintype.card Q.G : ℝ) * C₀ * (M + Real.rpow N (2 + ε)) := by
    rw [B1]
    apply csSup_le
    · exact ⟨0, by simp⟩
    · rintro x (rfl | ⟨lam, hlam, rfl⟩)
      · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₀)
          (add_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
      · exact hQ1 lam hlam
  have hstep : (Fintype.card Q.G : ℝ) * C₀ * (M + Real.rpow N (2 + ε)) ≤
      (Fintype.card Q.G : ℝ) * C₀ * (Real.rpow (M * N) ε * (M + Real.rpow N 2)) := by
    have hcard : 0 ≤ (Fintype.card Q.G : ℝ) * C₀ := by positivity
    apply mul_le_mul_of_nonneg_left _ hcard
    have hMpos : 0 < M := by linarith
    have hNpos : 0 < N := by linarith
    have hMNpos : 0 < M * N := mul_pos hMpos hNpos
    have hMN1 : 1 ≤ M * N := by nlinarith
    have hA : M ≤ Real.rpow (M * N) ε * M := by
      have h1 : 1 ≤ Real.rpow (M * N) ε := Real.one_le_rpow hMN1 (le_of_lt hε)
      nlinarith [h1, le_of_lt hMpos, Real.rpow_nonneg (le_of_lt hMNpos) ε]
    have hB : Real.rpow N 2 * Real.rpow N ε ≤ Real.rpow (M * N) ε * Real.rpow N 2 := by
      have h1 : Real.rpow N ε ≤ Real.rpow (M * N) ε :=
        Real.rpow_le_rpow (le_of_lt hNpos) (by nlinarith) (le_of_lt hε)
      have h2 : 0 ≤ Real.rpow N 2 := Real.rpow_nonneg (le_of_lt hNpos) 2
      calc Real.rpow N 2 * Real.rpow N ε ≤ Real.rpow N 2 * Real.rpow (M * N) ε :=
            mul_le_mul_of_nonneg_left h1 h2
        _ = Real.rpow (M * N) ε * Real.rpow N 2 := mul_comm _ _
    have hN2 : Real.rpow N (2 + ε) = Real.rpow N 2 * Real.rpow N ε := Real.rpow_add hNpos 2 ε
    calc M + Real.rpow N (2 + ε) = M + Real.rpow N 2 * Real.rpow N ε := by rw [hN2]
      _ ≤ Real.rpow (M * N) ε * M + Real.rpow (M * N) ε * Real.rpow N 2 := add_le_add hA hB
      _ = Real.rpow (M * N) ε * (M + Real.rpow N 2) := by rw [mul_add]
  calc B1 F c Q M N ≤ (Fintype.card Q.G : ℝ) * C₀ * (M + Real.rpow N (2 + ε)) := hB1
    _ ≤ (Fintype.card Q.G : ℝ) * C₀ * (Real.rpow (M * N) ε * (M + Real.rpow N 2)) := hstep
    _ = (Fintype.card Q.G : ℝ) * C₀ * Real.rpow (M * N) ε * (M + Real.rpow N 2) := by
        ac_rfl

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.Analysis.VerticalContourShift
section






/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/OAI/NumberTheory/DirichletL/ContinuationContour.lean.
Source: PrincipalMellinResidues.lean.
-/

namespace DedekindZetaZeroFree

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology

def comparisonClosedStrip (a b : ℝ) : Set ℂ :=
  {s | a ≤ s.re ∧ s.re ≤ b}

def comparisonVerticalIntegral (σ : ℝ) (f : ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, f ((σ : ℂ) + (t : ℂ) * I)

namespace ComparisonShiftProof

lemma inverse_vertical_continuous (c : ℝ) (hc : c≠0) :
    Continuous (fun t : ℝ => ((c:ℂ)+t*I)⁻¹) := by
  apply Continuous.inv₀ (by fun_prop)
  intro t h
  have he := congrArg Complex.re h
  simp at he
  exact hc he

lemma inverse_vertical_truncated (c T : ℝ) (hc : c≠0) :
    (∫ t : ℝ in -T..T, ((c:ℂ)+t*I)⁻¹) = (2*Real.arctan (T/c):ℝ) := by
  have hi : IntervalIntegrable (fun t : ℝ => ((c:ℂ)+t*I)⁻¹) volume (-T) T :=
    (inverse_vertical_continuous c hc).intervalIntegrable (-T) T
  apply Complex.ext
  · have hh := Complex.reCLM.intervalIntegral_comp_comm hi
    change (∫ t : ℝ in -T..T, (((c:ℂ)+t*I)⁻¹).re) = (∫ t : ℝ in -T..T, ((c:ℂ)+t*I)⁻¹).re at hh
    rw [← hh]
    change (∫ t : ℝ in -T..T, (((c:ℂ)+t*I)⁻¹).re) = _
    have he : (fun t : ℝ => (((c:ℂ)+t*I)⁻¹).re) =
        (fun t : ℝ => c/(c^2+t^2)) := by
      funext t
      simp [Complex.inv_re, Complex.normSq_apply, pow_two]
    rw [he, integral_div_sq_add_sq]
    simp only [neg_div, Real.arctan_neg, ofReal_re]
    ring
  · have hh := Complex.imCLM.intervalIntegral_comp_comm hi
    change (∫ t : ℝ in -T..T, (((c:ℂ)+t*I)⁻¹).im) = (∫ t : ℝ in -T..T, ((c:ℂ)+t*I)⁻¹).im at hh
    rw [← hh]
    change (∫ t : ℝ in -T..T, (((c:ℂ)+t*I)⁻¹).im) = _
    have he : (fun t : ℝ => (((c:ℂ)+t*I)⁻¹).im) =
        (fun t : ℝ => -(t/(c^2+t^2))) := by
      funext t
      simp [Complex.inv_im, Complex.normSq_apply, pow_two, neg_div]
    rw [he, intervalIntegral.integral_neg, integral_id_div_sq_add_sq hc]
    simp only [neg_sq, sub_self, zero_div, neg_zero, ofReal_im]

lemma inverse_vertical_limit_pos (c : ℝ) (hc : 0<c) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T, ((c:ℂ)+t*I)⁻¹) atTop (𝓝 (Real.pi:ℂ)) := by
  simp_rw [inverse_vertical_truncated c _ hc.ne']
  have ht := Real.tendsto_arctan_atTop.comp (Filter.tendsto_id.atTop_div_const hc)
  have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp ((ht.mono_right inf_le_left).const_mul 2)
  convert hh using 1 <;> simp [Function.comp_def]; ring

lemma inverse_vertical_limit_neg (c : ℝ) (hc : c<0) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T, ((c:ℂ)+t*I)⁻¹) atTop (𝓝 (-(Real.pi:ℂ))) := by
  simp_rw [inverse_vertical_truncated c _ hc.ne]
  have ht := Real.tendsto_arctan_atBot.comp (Filter.tendsto_id.atTop_div_const_of_neg hc)
  have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp ((ht.mono_right inf_le_left).const_mul 2)
  convert hh using 1 <;> simp [Function.comp_def]; ring

lemma inverse_horizontal_limit (a b p : ℝ) (ε : ℝ) (hε : |ε| = 1) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in a..b,
      ((x : ℂ) + (ε*T)*I - p)⁻¹) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    (show ∀ᶠ T : ℝ in atTop, ‖∫ x : ℝ in a..b,
      ((x : ℂ) + (ε*T)*I - p)⁻¹‖ ≤ T⁻¹ * |b-a| from ?_) ?_
  · filter_upwards [eventually_gt_atTop 0] with T hT
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [norm_inv]
    apply inv_anti₀ hT
    have h := Complex.abs_im_le_norm ((x:ℂ)+(ε*T)*I-p)
    simpa [abs_mul, hε, abs_of_pos hT] using h
  · simpa using (tendsto_inv_atTop_zero.mul_const |b-a|)

lemma dslope_eq_sub_pole {A F : ℂ → ℂ} {p z : ℂ} (hz : z≠p)
    (hF : F z = A z / (z-p)) :
    dslope A p z = F z - A p * (z-p)⁻¹ := by
  rw [dslope_of_ne A hz, slope, hF]
  simp only [smul_eq_mul, div_eq_mul_inv, vsub_eq_sub]
  ring

lemma dslope_vertical_truncated (A F : ℂ → ℂ) (p x T : ℝ) (hx : x≠p)
    (hF : ∀ z : ℂ, z.re = x → F z = A z / (z-p))
    (hi : Integrable (fun t : ℝ => F ((x:ℂ)+t*I))) :
    (∫ t : ℝ in -T..T, dslope A (p:ℂ) ((x:ℂ)+t*I)) =
      (∫ t : ℝ in -T..T, F ((x:ℂ)+t*I)) -
        A p * (∫ t : ℝ in -T..T, (((x-p:ℝ):ℂ)+t*I)⁻¹) := by
  have he (t : ℝ) : dslope A (p:ℂ) ((x:ℂ)+t*I) =
      F ((x:ℂ)+t*I) - A p * ((((x-p:ℝ):ℂ)+t*I)⁻¹) := by
    have hn : (x:ℂ)+t*I ≠ p := by
      intro h
      exact hx (by simpa using congrArg Complex.re h)
    have h := dslope_eq_sub_pole hn (hF _ (by simp))
    convert h using 1; push_cast; ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub hi.intervalIntegrable
    (((inverse_vertical_continuous (x-p) (sub_ne_zero.mpr hx)).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]

lemma rectangle_limits (G : ℂ → ℂ) {a b : ℝ} (hab : a≤b)
    (hG : DifferentiableOn ℂ G {z : ℂ | a≤z.re ∧ z.re≤b})
    {Va Vb : ℂ}
    (ha : Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T, G ((a:ℂ)+t*I)) atTop (𝓝 Va))
    (hb : Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T, G ((b:ℂ)+t*I)) atTop (𝓝 Vb))
    (hbot : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, G ((x:ℂ)+(-T)*I)) atTop (𝓝 0))
    (htop : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, G ((x:ℂ)+T*I)) atTop (𝓝 0)) :
    Va = Vb := by
  have hrect (T : ℝ) :
      (∫ x : ℝ in a..b, G ((x:ℂ)+(-T)*I)) -
      (∫ x : ℝ in a..b, G ((x:ℂ)+T*I)) +
      I*(∫ t : ℝ in -T..T, G ((b:ℂ)+t*I)) -
      I*(∫ t : ℝ in -T..T, G ((a:ℂ)+t*I)) = 0 := by
    have h := integral_boundary_rect_eq_zero_of_differentiableOn G
      ((a:ℂ)+(-T)*I) ((b:ℂ)+T*I) (hG.mono ?_)
    · simpa [smul_eq_mul] using h
    · intro z hz
      simpa [uIcc_of_le hab] using hz.1
  have hlim := ((hbot.sub htop).add (hb.const_mul I)).sub (ha.const_mul I)
  have hz : (0:ℂ)-0+I*Vb-I*Va=0 := tendsto_nhds_unique hlim
    (by simpa only [hrect] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℂ)) atTop (𝓝 0)))
  exact (mul_left_cancel₀ I_ne_zero (show I*Vb=I*Va by simpa using sub_eq_zero.mp hz)).symm

lemma horizontal_quotient_continuousOn (A : ℂ → ℂ) {a b p y : ℝ}
    (hab : a≤b) (hy : y≠0)
    (hA : DifferentiableOn ℂ A {z : ℂ | a≤z.re ∧ z.re≤b}) :
    ContinuousOn (fun x : ℝ => A ((x:ℂ)+y*I) / ((x:ℂ)+y*I-p)) (uIcc a b) := by
  apply ContinuousOn.div
  · apply hA.continuousOn.comp (by fun_prop)
    intro x hx
    simpa [uIcc_of_le hab] using hx
  · fun_prop
  · intro x hx h
    have hh := congrArg Complex.im h
    exact hy (by simpa using hh)

lemma dslope_horizontal_limit (A F : ℂ → ℂ) {a b p : ℝ} (hab : a≤b)
    (hA : DifferentiableOn ℂ A {z : ℂ | a≤z.re ∧ z.re≤b})
    (hF : ∀ z : ℂ, a≤z.re → z.re≤b → z≠p → F z = A z/(z-p))
    (ε : ℝ) (hε : |ε|=1)
    (hlim : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, F ((x:ℂ)+(ε*T)*I)) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, dslope A p ((x:ℂ)+(ε*T)*I)) atTop (𝓝 0) := by
  have hl := hlim.sub ((inverse_horizontal_limit a b p ε hε).const_mul (A p))
  simp only [mul_zero, sub_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hy : ε*T≠0 := mul_ne_zero (by intro h; simp [h] at hε) hT.ne'
  have hn (x : ℝ) : (x:ℂ)+(ε*T)*I≠p := by
    intro h
    exact hy (by simpa using congrArg Complex.im h)
  have he (x : ℝ) (hx : x∈uIcc a b) := hF ((x:ℂ)+(ε*T)*I)
    (by have := (uIcc_of_le hab ▸ hx).1; simpa using this)
    (by have := (uIcc_of_le hab ▸ hx).2; simpa using this) (hn x)
  have hfi : IntervalIntegrable (fun x : ℝ => F ((x:ℂ)+(ε*T)*I)) volume a b := by
    apply ((horizontal_quotient_continuousOn A (p:=p) hab hy hA).congr ?_).intervalIntegrable
    intro x hx
    simpa using he x hx
  have hki : IntervalIntegrable (fun x : ℝ => ((x:ℂ)+(ε*T)*I-p)⁻¹) volume a b := by
    apply Continuous.intervalIntegrable
    apply Continuous.inv₀ (by fun_prop)
    intro x h
    exact hn x (sub_eq_zero.mp h)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hfi (hki.const_mul _)]
  apply intervalIntegral.integral_congr
  intro x hx
  exact (dslope_eq_sub_pole (hn x) (he x hx)).symm

theorem simple_pole_of_boundary_control (A F : ℂ → ℂ) {a b p : ℝ}
    (hap : a<p) (hpb : p<b)
    (hA : DifferentiableOn ℂ A {z : ℂ | a≤z.re ∧ z.re≤b})
    (hF : ∀ z : ℂ, a≤z.re → z.re≤b → z≠p → F z = A z/(z-p))
    (ha : Integrable (fun t : ℝ => F ((a:ℂ)+t*I)))
    (hb : Integrable (fun t : ℝ => F ((b:ℂ)+t*I)))
    (hbot : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, F ((x:ℂ)+(-T)*I)) atTop (𝓝 0))
    (htop : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, F ((x:ℂ)+T*I)) atTop (𝓝 0)) :
    comparisonVerticalIntegral b F = comparisonVerticalIntegral a F + A p := by
  have hab := hap.le.trans hpb.le
  have hnb : {z : ℂ | a≤z.re ∧ z.re≤b} ∈ 𝓝 (p:ℂ) := by
    apply Filter.mem_of_superset
      (((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
        (show a<(p:ℂ).re ∧ (p:ℂ).re<b from ⟨hap,hpb⟩))
    intro z hz
    exact ⟨hz.1.le,hz.2.le⟩
  have hG := (Complex.differentiableOn_dslope hnb).mpr hA
  have haF := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hbF := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have haG : Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T, dslope A (p:ℂ) ((a:ℂ)+t*I))
      atTop (𝓝 ((∫ t : ℝ, F ((a:ℂ)+t*I)) - A p * (-(Real.pi:ℂ)))) := by
    simp_rw [dslope_vertical_truncated A F p a _ hap.ne
      (fun z hz => hF z (by simp [hz]) (by simpa [hz] using hab)
        (by intro h; have := congrArg Complex.re h; simp [hz] at this; exact hap.ne this)) ha]
    exact haF.sub ((inverse_vertical_limit_neg (a-p) (sub_neg.mpr hap)).const_mul (A p))
  have hbG : Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T, dslope A (p:ℂ) ((b:ℂ)+t*I))
      atTop (𝓝 ((∫ t : ℝ, F ((b:ℂ)+t*I)) - A p * (Real.pi:ℂ))) := by
    simp_rw [dslope_vertical_truncated A F p b _ hpb.ne'
      (fun z hz => hF z (by simpa [hz] using hab) (by simp [hz])
        (by intro h; have := congrArg Complex.re h; simp [hz] at this; exact hpb.ne' this)) hb]
    exact hbF.sub ((inverse_vertical_limit_pos (b-p) (sub_pos.mpr hpb)).const_mul (A p))
  have hbotG := dslope_horizontal_limit A F hab hA hF (-1) (by norm_num)
    (by simpa using hbot)
  have htopG := dslope_horizontal_limit A F hab hA hF 1 (by norm_num)
    (by simpa using htop)
  have he := rectangle_limits (dslope A p) hab hG haG hbG
    (by simpa using hbotG) (by simpa using htopG)
  have he' : (∫ t : ℝ, F ((b:ℂ)+t*I)) =
      (∫ t : ℝ, F ((a:ℂ)+t*I)) + 2*(Real.pi:ℂ)*A p := by
    linear_combination -he
  unfold comparisonVerticalIntegral
  rw [he']
  push_cast
  have hpi : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  simp only [mul_comm]

lemma integrable_tail (g : ℝ → ℂ) (C : ℝ) (hg : Continuous g)
    (hbound : ∀ t : ℝ, 1 ≤ |t| → ‖g t‖ ≤ C * (1 + |t|) ^ (-2 : ℝ)) :
    Integrable g := by
  have hi : Integrable (fun t : ℝ => C * (1 + |t|) ^ (-2 : ℝ)) := by
    simpa [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (r := 2) (μ := volume) (by simp)).const_mul C
  have hc : IntegrableOn g (Icc (-1) 1) := hg.integrableOn_Icc
  have ht : IntegrableOn g (Icc (-1) 1)ᶜ := by
    apply hi.integrableOn.mono' hg.aestronglyMeasurable.restrict
    apply ae_restrict_of_forall_mem measurableSet_Icc.compl
    intro t ht
    apply hbound t
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · rw [abs_of_neg (by linarith)]
      linarith
    · exact (le_abs_self t).trans' ht.le
  simpa only [union_compl_self, integrableOn_univ] using hc.union ht

lemma horizontal_decay_limit (F : ℂ → ℂ) (a b C ε : ℝ) (hab : a ≤ b)
    (hε : |ε| = 1)
    (hbound : ∀ x ∈ Icc a b, ∀ y : ℝ, 1 ≤ |y| →
      ‖F ((x : ℂ) + y * I)‖ ≤ C * (1 + |y|) ^ (-2 : ℝ)) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, F ((x : ℂ) + (ε*T) * I)) atTop (𝓝 0) := by
  have hr : Tendsto (fun T : ℝ => (1 + T) ^ (-2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (by simpa using (hr.const_mul C).mul_const |b-a|)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have he : |ε*T| = T := by rw [abs_mul, hε, one_mul, abs_of_nonneg (by linarith)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have hh := hbound x (by simpa [uIcc_of_le hab] using uIoc_subset_uIcc hx)
    (ε*T) (by simpa [he] using hT)
  rw [he, ofReal_mul, Real.rpow_neg (by linarith : 0 ≤ 1 + T), Real.rpow_two] at hh
  exact hh

end ComparisonShiftProof

theorem verticalIntegral_integrable_of_strip_decay
    (a b C : ℝ) (f : ℂ → ℂ) (U : Set ℂ)
    (hab : a < b) (hC : 0 ≤ C)
    (hU : IsOpen U) (hstrip : comparisonClosedStrip a b ⊆ U)
    (hhol : DifferentiableOn ℂ f U)
    (hdecay : ∀ s ∈ comparisonClosedStrip a b,
      ‖f s‖ ≤ C * (1 + |s.im|) ^ (-2 : ℝ)) :
    ∀ σ ∈ Set.Icc a b, Integrable (fun t : ℝ => f ((σ : ℂ) + (t : ℂ) * I)) := by
  intro σ hσ
  have hc : Continuous (fun t : ℝ => f ((σ : ℂ) + (t : ℂ) * I)) :=
    hhol.continuousOn.comp_continuous (by fun_prop) (by
      intro t
      apply hstrip
      simpa [comparisonClosedStrip] using hσ)
  apply ComparisonShiftProof.integrable_tail _ C hc
  intro t ht
  simpa using hdecay ((σ : ℂ) + (t : ℂ) * I)
    (by simpa [comparisonClosedStrip] using hσ)

theorem verticalIntegral_eq_of_strip_decay
    (a b C : ℝ) (f : ℂ → ℂ) (U : Set ℂ)
    (hab : a < b) (hC : 0 ≤ C)
    (hU : IsOpen U) (hstrip : comparisonClosedStrip a b ⊆ U)
    (hhol : DifferentiableOn ℂ f U)
    (hdecay : ∀ s ∈ comparisonClosedStrip a b,
      ‖f s‖ ≤ C * (1 + |s.im|) ^ (-2 : ℝ)) :
    (∫ t : ℝ, f ((a : ℂ) + (t : ℂ) * I)) =
      ∫ t : ℝ, f ((b : ℂ) + (t : ℂ) * I) := by
  have hFs : DifferentiableOn ℂ f {s : ℂ | a ≤ s.re ∧ s.re ≤ b} :=
    hhol.mono hstrip
  have hi := verticalIntegral_integrable_of_strip_decay a b C f U hab hC hU hstrip hhol hdecay
  have hbound : ∀ x ∈ Icc a b, ∀ y : ℝ, 1 ≤ |y| →
      ‖f ((x : ℂ) + y * I)‖ ≤ C * (1 + |y|) ^ (-2 : ℝ) := by
    intro x hx y hy
    simpa using hdecay ((x : ℂ) + y * I) (by simpa [comparisonClosedStrip] using hx)
  exact ComparisonShiftProof.rectangle_limits f hab.le hFs
    (intervalIntegral_tendsto_integral (hi a ⟨le_rfl, hab.le⟩) tendsto_neg_atTop_atBot tendsto_id)
    (intervalIntegral_tendsto_integral (hi b ⟨hab.le, le_rfl⟩) tendsto_neg_atTop_atBot tendsto_id)
    (by simpa using ComparisonShiftProof.horizontal_decay_limit f a b C (-1) hab.le (by norm_num) hbound)
    (by simpa using ComparisonShiftProof.horizontal_decay_limit f a b C 1 hab.le (by norm_num) hbound)

theorem verticalIntegral_rectangle_difference
    (a b T : ℝ) (f : ℂ → ℂ)
    (hab : a < b) (hT : 0 < T)
    (hhol : DifferentiableOn ℂ f
      {s : ℂ | a ≤ s.re ∧ s.re ≤ b ∧ -T ≤ s.im ∧ s.im ≤ T}) :
    (∫ t : ℝ in -T..T, f ((a : ℂ) + (t : ℂ) * I)) -
        (∫ t : ℝ in -T..T, f ((b : ℂ) + (t : ℂ) * I)) =
      -I * ((∫ x : ℝ in a..b, f ((x : ℂ) + (-T : ℝ) * I)) -
        (∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℂ) * I))) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (-T : ℝ) * I) ((b : ℂ) + (T : ℂ) * I) (hhol.mono ?_)
  · simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
      mul_zero, zero_mul, sub_zero, add_zero, add_im, mul_im, zero_add,
      mul_one, smul_eq_mul] at h
    have h' := congrArg (fun z : ℂ => I * z) h
    simp only [mul_add, mul_sub, ← mul_assoc, I_mul_I, neg_one_mul, mul_zero] at h'
    linear_combination h'
  · intro s hs
    have hs' : s ∈ Set.Icc a b ×ℂ Set.Icc (-T) T := by
      simpa [Set.uIcc_of_le hab.le,
        Set.uIcc_of_le (show -T ≤ T by linarith)] using hs
    exact ⟨hs'.1.1, hs'.1.2, hs'.2.1, hs'.2.2⟩

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Analysis.ContourIntegration.SimplePoleShift
section






namespace DedekindZetaZeroFree.Quantitative.SimplePoleVerticalShift

noncomputable section

open DedekindZetaZeroFree MeasureTheory Set Filter Complex
open scoped Topology

theorem verticalIntegral_sub_eq_residue
    {a b : ℝ} {p : ℂ} {f : ℂ → ℂ} {res : ℂ}
    (hap : a < p.re) (hpb : p.re < b)
    (hf : DifferentiableOn ℂ f (comparisonClosedStrip a b \ {p}))
    (hres : Tendsto (fun z : ℂ => (z - p) * f z) (𝓝[≠] p) (𝓝 res))
    (ha : Integrable (fun t : ℝ => f ((a : ℂ) + (t : ℂ) * I)))
    (hb : Integrable (fun t : ℝ => f ((b : ℂ) + (t : ℂ) * I)))
    (hbot : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
      atTop (𝓝 0))
    (htop : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℂ) * I))
      atTop (𝓝 0)) :
    comparisonVerticalIntegral b f - comparisonVerticalIntegral a f = res := by
  set c : ℝ := p.im with hc
  set q : ℝ := p.re with hq
  set g : ℂ → ℂ := fun z => f (z + (c : ℂ) * I) with hg
  have hpq : p = (q : ℂ) + (c : ℂ) * I := by
    apply Complex.ext <;> simp [hq, hc]
  have hcomp : ∀ σ : ℝ, (fun t : ℝ => g ((σ : ℂ) + (t : ℂ) * I)) =
      fun t : ℝ => f ((σ : ℂ) + ((t + c : ℝ) : ℂ) * I) := by
    intro σ; funext t; simp only [hg]; congr 1; push_cast; ring
  have hV : ∀ σ : ℝ, comparisonVerticalIntegral σ g = comparisonVerticalIntegral σ f := by
    intro σ
    unfold comparisonVerticalIntegral
    rw [hcomp σ]
    congr 1
    exact integral_add_right_eq_self (fun t : ℝ => f ((σ : ℂ) + (t : ℂ) * I)) c
  have hgint : ∀ σ : ℝ, Integrable (fun t : ℝ => f ((σ : ℂ) + (t : ℂ) * I)) →
      Integrable (fun t : ℝ => g ((σ : ℂ) + (t : ℂ) * I)) := by
    intro σ h
    rw [hcomp σ]
    exact h.comp_add_right c

  have hstrip : ∀ z : ℂ, z ∈ comparisonClosedStrip a b ↔ z + (c : ℂ) * I ∈ comparisonClosedStrip a b := by
    intro z; simp [comparisonClosedStrip]
  have hgd : DifferentiableOn ℂ g (comparisonClosedStrip a b \ {(q : ℂ)}) := by
    have hd : DifferentiableOn ℂ (fun z : ℂ => z + (c : ℂ) * I) (comparisonClosedStrip a b \ {(q : ℂ)}) :=
      (differentiable_id.add_const _).differentiableOn
    refine hf.comp hd ?_
    intro z hz
    refine ⟨(hstrip z).1 hz.1, ?_⟩
    intro h
    apply hz.2
    have : z + (c : ℂ) * I = p := h
    rw [hpq] at this
    have := add_right_cancel this
    simpa using this
  have hgres : Tendsto (fun z : ℂ => (z - (q : ℂ)) * g z) (𝓝[≠] (q : ℂ)) (𝓝 res) := by
    have ht : Tendsto (fun z : ℂ => z + (c : ℂ) * I) (𝓝[≠] (q : ℂ)) (𝓝[≠] p) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have : Tendsto (fun z : ℂ => z + (c : ℂ) * I) (𝓝 (q : ℂ)) (𝓝 p) := by
          rw [hpq]
          exact Continuous.tendsto (f := fun z : ℂ => z + (c : ℂ) * I) (by fun_prop) (q : ℂ)
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz h
        apply hz
        rw [hpq] at h
        simpa using add_right_cancel h
    refine (hres.comp ht).congr' ?_
    filter_upwards with z
    simp only [Function.comp, hg]
    congr 1
    rw [hpq]; ring

  set A : ℂ → ℂ := Function.update (fun z => (z - (q : ℂ)) * g z) (q : ℂ) res with hA
  have hnb : comparisonClosedStrip a b ∈ 𝓝 (q : ℂ) := by
    apply Filter.mem_of_superset
      (((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
        (show a < (q : ℂ).re ∧ (q : ℂ).re < b from ⟨hap, hpb⟩))
    intro z hz
    exact ⟨hz.1.le, hz.2.le⟩
  have hAd : DifferentiableOn ℂ A (comparisonClosedStrip a b) := by
    rw [← differentiableOn_compl_singleton_and_continuousAt_iff hnb]
    constructor
    · have : DifferentiableOn ℂ (fun z => (z - (q : ℂ)) * g z) (comparisonClosedStrip a b \ {(q : ℂ)}) :=
        (differentiableOn_id.sub_const _).mul hgd
      refine this.congr ?_
      intro z hz
      simp only [hA]
      rw [Function.update_of_ne (by simpa using hz.2)]
    · exact continuousAt_update_same.mpr hgres
  have hF : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → z ≠ (q : ℂ) → g z = A z / (z - (q : ℂ)) := by
    intro z _ _ hz
    simp only [hA]
    rw [Function.update_of_ne hz]
    have : z - (q : ℂ) ≠ 0 := sub_ne_zero.mpr hz
    field_simp
  have hbot' : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, g ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    have h := hbot.comp (tendsto_atTop_add_const_right atTop (-c) tendsto_id)
    refine h.congr ?_
    intro T
    apply intervalIntegral.integral_congr
    intro x _
    simp only [hg, Function.comp_apply, id]
    apply congrArg f
    push_cast
    ring
  have htop' : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, g ((x : ℂ) + (T : ℂ) * I))
      atTop (𝓝 0) := by
    have h := htop.comp (tendsto_atTop_add_const_right atTop c tendsto_id)
    refine h.congr ?_
    intro T
    apply intervalIntegral.integral_congr
    intro x _
    simp only [hg, Function.comp_apply, id]
    apply congrArg f
    push_cast
    ring
  have key := ComparisonShiftProof.simple_pole_of_boundary_control A g hap hpb hAd hF
    (hgint a ha) (hgint b hb) (by simpa using hbot') htop'
  have hAp : A (q : ℂ) = res := by simp [hA]
  rw [hAp, hV, hV] at key
  rw [key]; ring

theorem integrable_of_decay (g : ℝ → ℂ) (C T : ℝ) (hT : 1 ≤ T) (hg : Continuous g)
    (hbound : ∀ t : ℝ, T ≤ |t| → ‖g t‖ ≤ C * (1 + |t|) ^ (-2 : ℝ)) :
    Integrable g := by
  have hi : Integrable (fun t : ℝ => C * (1 + |t|) ^ (-2 : ℝ)) := by
    simpa [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (r := 2) (μ := volume) (by simp)).const_mul C
  have hc : IntegrableOn g (Icc (-T) T) := hg.integrableOn_Icc
  have ht : IntegrableOn g (Icc (-T) T)ᶜ := by
    apply hi.integrableOn.mono' hg.aestronglyMeasurable.restrict
    apply ae_restrict_of_forall_mem measurableSet_Icc.compl
    intro t ht
    apply hbound t
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · rw [abs_of_neg (by linarith)]
      linarith
    · exact (le_abs_self t).trans' ht.le
  simpa only [union_compl_self, integrableOn_univ] using hc.union ht

theorem horizontal_tendsto_zero_of_decay (f : ℂ → ℂ) (a b C T0 ε : ℝ) (hab : a ≤ b)
    (hε : |ε| = 1)
    (hbound : ∀ x ∈ Icc a b, ∀ y : ℝ, T0 ≤ |y| →
      ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + |y|) ^ (-2 : ℝ)) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, f ((x : ℂ) + ((ε * T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
  have hr : Tendsto (fun T : ℝ => (1 + T) ^ (-2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have hlim : Tendsto (fun T : ℝ => C * (1 + T) ^ (-2 : ℝ) * |b - a|) atTop (𝓝 0) := by
    simpa using (hr.const_mul C).mul_const |b - a|
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (max T0 1)] with T hT
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : T0 ≤ T := le_trans (le_max_left _ _) hT
  have he : |ε * T| = T := by rw [abs_mul, hε, one_mul, abs_of_nonneg (by linarith)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have hx' : x ∈ Icc a b := by
    rw [← uIcc_of_le hab]; exact uIoc_subset_uIcc hx
  have hh := hbound x hx' (ε * T) (by rw [he]; exact hT0)
  rw [he] at hh
  exact hh

theorem integrable_vertical_of_decay (f : ℂ → ℂ) (σ C T0 : ℝ)
    (hcont : Continuous fun t : ℝ => f ((σ : ℂ) + (t : ℂ) * I))
    (hbound : ∀ y : ℝ, T0 ≤ |y| →
      ‖f ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + |y| : ℝ) ^ (-2 : ℝ)) :
    Integrable (fun t : ℝ => f ((σ : ℂ) + (t : ℂ) * I)) :=
  integrable_of_decay _ C (max T0 1) (le_max_right _ _) hcont
    (fun t ht => hbound t (le_trans (le_max_left _ _) ht))

theorem verticalIntegral_sub_eq_residue_of_decay
    {a b : ℝ} {p : ℂ} {f : ℂ → ℂ} {res : ℂ}
    (hap : a < p.re) (hpb : p.re < b)
    (hf : DifferentiableOn ℂ f (comparisonClosedStrip a b \ {p}))
    (hres : Tendsto (fun z : ℂ => (z - p) * f z) (𝓝[≠] p) (𝓝 res))
    (C T0 : ℝ)
    (hbound : ∀ x ∈ Icc a b, ∀ y : ℝ, T0 ≤ |y| →
      ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + |y|) ^ (-2 : ℝ)) :
    comparisonVerticalIntegral b f - comparisonVerticalIntegral a f = res := by
  have hab : a ≤ b := (hap.trans hpb).le
  have hline : ∀ σ : ℝ, σ ∈ Icc a b → σ ≠ p.re →
      Integrable (fun t : ℝ => f ((σ : ℂ) + (t : ℂ) * I)) := by
    intro σ hσ hne
    apply integrable_vertical_of_decay f σ C T0
    · refine hf.continuousOn.comp_continuous (by fun_prop) ?_
      intro t
      refine ⟨by simpa [comparisonClosedStrip] using hσ, ?_⟩
      intro h
      have := congrArg Complex.re h
      simp at this
      exact hne this
    · intro y hy
      exact hbound σ hσ y hy
  refine verticalIntegral_sub_eq_residue hap hpb hf hres
    (hline a ⟨le_rfl, hab⟩ hap.ne) (hline b ⟨hab, le_rfl⟩ hpb.ne') ?_ ?_
  · simpa using horizontal_tendsto_zero_of_decay f a b C T0 (-1) hab (by norm_num) hbound
  · simpa using horizontal_tendsto_zero_of_decay f a b C T0 1 hab (by norm_num) hbound

end

end DedekindZetaZeroFree.Quantitative.SimplePoleVerticalShift

end

-- Begin source: DedekindZetaZeroFree.Moments.Comparison.TripleMellinKernel
section






namespace DedekindZetaZeroFree

noncomputable section

def comparisonA : ℝ := 9 / 10

def comparisonB : ℝ := 133 / 1000

def comparisonH₀ : ℝ := 1 / 10

def comparisonX (Z : ℝ) : ℝ := Z ^ comparisonA

def comparisonY (Z : ℝ) : ℝ := Z ^ comparisonB

def comparisonDelta : ℝ := 1 / 10000000

def comparisonSigma₁ : ℝ := 1 + comparisonDelta

def comparisonZeta₁ : ℝ := 1 / 6 + comparisonDelta

def comparisonR₀ : ℝ := 350000

def comparisonE (x w z : ℝ) : ℝ :=
  comparisonA / 2 + x - 1 + comparisonH₀ * z + comparisonB * (w - 1)

def comparisonC (s : ℂ) : ℂ := s - 8 / 15

def comparisonRealPower (Z : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (s * (Real.log Z : ℂ))

def comparisonTripleVerticalIntegral (σξ σw σz : ℝ)
    (κ : ℂ → ℂ → ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ ^ 3 *
    ∫ t : ℝ × ℝ × ℝ,
      κ ((σξ : ℂ) + (t.1 : ℂ) * Complex.I)
        ((σw : ℂ) + (t.2.1 : ℂ) * Complex.I)
        ((σz : ℂ) + (t.2.2 : ℂ) * Complex.I)

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.GaussianMellinContourShift
section






namespace DedekindZetaZeroFree

section
open Complex MeasureTheory Set
open scoped Real

private theorem weighted_strip (G : ℂ → ℂ) (x a b : ℝ) (hx : 0 < x) (ha : 1 < a) (hab : a < b)
    (hG : DifferentiableOn ℂ G {s : ℂ | 1 < s.re})
    (hdecay : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc a b, ∀ t : ℝ,
      ‖G ((r : ℂ) + t * I)‖ ≤ C / (1 + t ^ 2)) :
    (∫ t : ℝ, (x : ℂ) ^ ((a : ℂ) + t * I) * G ((a : ℂ) + t * I)) =
      (∫ t : ℝ, (x : ℂ) ^ ((b : ℂ) + t * I) * G ((b : ℂ) + t * I)) ∧
    ∀ r ∈ Icc a b, Integrable (fun t : ℝ => (x : ℂ) ^ ((r : ℂ) + t * I) * G ((r : ℂ) + t * I)) := by
  obtain ⟨C, hC, hCb⟩ := hdecay
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_const_rpow hx.ne').continuousOn
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hpow : ∀ r ∈ Icc a b, x ^ r ≤ B := by
    intro r hr
    exact (le_abs_self _).trans ((hB₀ r hr).trans (le_max_left _ _))
  have hhol : DifferentiableOn ℂ (fun s : ℂ => (x : ℂ) ^ s * G s) {s : ℂ | 1 < s.re} :=
    (differentiableOn_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))).mul hG
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  have hstrip : comparisonClosedStrip a b ⊆ {s : ℂ | 1 < s.re} := by
    intro s hs
    exact ha.trans_le hs.1
  have hbound : ∀ s ∈ comparisonClosedStrip a b,
      ‖(x : ℂ) ^ s * G s‖ ≤ (B * (2 * C)) * (1 + |s.im|) ^ (-2 : ℝ) := by
    intro s hs
    have hg : ‖G s‖ ≤ C / (1 + s.im ^ 2) := by
      simpa only [re_add_im] using hCb s.re hs s.im
    have hp : ‖(x : ℂ) ^ s‖ ≤ B := by
      rw [norm_cpow_eq_rpow_re_of_pos hx]
      exact hpow s.re hs
    have hd : C / (1 + s.im ^ 2) ≤ (2 * C) * (1 + |s.im|) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by positivity : 0 ≤ 1 + |s.im|), Real.rpow_two, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have habs : |s.im| ^ 2 = s.im ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|s.im| - 1)]
    calc
      ‖(x : ℂ) ^ s * G s‖ = ‖(x : ℂ) ^ s‖ * ‖G s‖ := norm_mul _ _
      _ ≤ B * (C / (1 + s.im ^ 2)) := mul_le_mul hp hg (norm_nonneg _) hB
      _ ≤ B * ((2 * C) * (1 + |s.im|) ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left hd hB
      _ = _ := by ring
  exact ⟨verticalIntegral_eq_of_strip_decay a b (B * (2 * C)) _ _ hab (by positivity)
      hopen hstrip hhol hbound,
    verticalIntegral_integrable_of_strip_decay a b (B * (2 * C)) _ _ hab (by positivity)
      hopen hstrip hhol hbound⟩
private theorem reflected_line (c t : ℝ) :
    -(((-c : ℝ) : ℂ) + t * I) = (c : ℂ) + (-t : ℝ) * I := by
  push_cast
  ring

private theorem reflected_mellin (G : ℂ → ℂ) (c x : ℝ) :
    mellinInv (-c) (fun z : ℂ => G (-z)) x =
      (1 / (2 * Real.pi)) • ∫ t : ℝ, (x : ℂ) ^ ((c : ℂ) + t * I) * G ((c : ℂ) + t * I) := by
  unfold mellinInv
  simp_rw [reflected_line, smul_eq_mul]
  rw [integral_neg_eq_self (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + t * I) * G ((c : ℂ) + t * I)) volume]

end

attribute [-instance] instCommCStarAlgebraComplex in

theorem mellin_gaussian_contour_shift
    (G : ℂ → ℂ) (g : ℝ → ℂ)
    (hG : DifferentiableOn ℂ G {s : ℂ | 1 < s.re})
    (hdecay : ∀ a b : ℝ, 1 < a → a ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Set.Icc a b, ∀ t : ℝ,
        ‖G ((r : ℂ) + t * Complex.I)‖ ≤ C / (1 + t ^ 2))
    (hinv : ∀ x : ℝ, 0 < x →
      g x = mellinInv (-2) (fun z : ℂ => G (-z)) x) :
    ∀ c : ℝ, 1 < c → ∀ x : ℝ, 0 < x →
      g x = mellinInv (-c) (fun z : ℂ => G (-z)) x ∧
      MeasureTheory.Integrable (fun t : ℝ =>
        (x : ℂ) ^ (-(((-c : ℝ) : ℂ) + t * Complex.I)) •
          G (-(((-c : ℝ) : ℂ) + t * Complex.I))) := by
  intro c hc x hx
  let a := (1 + min 2 c) / 2
  have hmin : 1 < min 2 c := lt_min (by norm_num) hc
  have ha : 1 < a := by dsimp [a]; linarith
  have ha2 : a < 2 := by have := min_le_left (2 : ℝ) c; dsimp [a]; linarith
  have hac : a < c := by have := min_le_right (2 : ℝ) c; dsimp [a]; linarith
  obtain ⟨heq2, _⟩ := weighted_strip G x a 2 hx ha ha2 hG (hdecay a 2 ha ha2.le)
  obtain ⟨heqc, hi⟩ := weighted_strip G x a c hx ha hac hG (hdecay a c ha hac.le)
  constructor
  · rw [hinv x hx]
    change mellinInv (-(2 : ℝ)) (fun z : ℂ => G (-z)) x = _
    rw [reflected_mellin, reflected_mellin, ← heq2, heqc]
  · simpa only [reflected_line, smul_eq_mul] using (hi c ⟨hac.le, le_rfl⟩).comp_neg

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Comparison.FiniteRowContourDecay
section






namespace DedekindZetaZeroFree

noncomputable section
open MeasureTheory Complex

private lemma norm_exp_sq_le (w : ℂ) (K : ℝ) (hK : w.re ^ 2 ≤ K) :
    ‖Complex.exp (w ^ 2)‖ ≤ Real.exp K * Real.exp (-(w.im ^ 2)) := by
  rw [Complex.norm_exp]
  have h2 : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  rw [h2, sub_eq_add_neg, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hK) (Real.exp_nonneg _)

private lemma rpow_two_add_le (x B : ℝ) (hx : 0 ≤ x) (hB : 0 ≤ B) :
    (2 + x) ^ B ≤ 2 ^ B * (1 + x) ^ B := by
  have h : (2 + x) ^ B ≤ (2 * (1 + x)) ^ B :=
    Real.rpow_le_rpow (by linarith) (by linarith) hB
  rwa [Real.mul_rpow (by norm_num) (by linarith)] at h

def comparisonRapidStripDecay (f : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∃ C : ℝ, 0 < C ∧
    ∀ s ∈ comparisonClosedStrip a b, ‖f s‖ ≤ C * (1 + |s.im|) ^ (-A)

def comparisonGaussianMellinWeight (M W : ℂ → ℂ) (ξ w z : ℂ) : ℂ :=
  Complex.exp ((ξ + z - 1) ^ 2) * M z * W w

def comparisonHeightEnvelope (A t τ ν : ℝ) : ℝ :=
  Real.exp (-(t + ν) ^ 2) * (1 + |ν|) ^ (-A) * (1 + |τ|) ^ (-A)

theorem comparisonGaussianMellinWeight_polynomial_bound
    (M W : ℂ → ℂ) (a b c d e f A B D : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f) (he : 0 < e)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hM : comparisonRapidStripDecay M e f)
    (hW : comparisonRapidStripDecay W c d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ w z : ℂ,
      ξ ∈ comparisonClosedStrip a b → w ∈ comparisonClosedStrip c d →
      z ∈ comparisonClosedStrip e f →
      ‖comparisonGaussianMellinWeight M W ξ w z‖ *
          (2 + |w.im|) ^ B * (2 + |z.im|) ^ D ≤
        C * comparisonHeightEnvelope A ξ.im w.im z.im := by
  obtain ⟨CM, hCMpos, hCM⟩ := hM (A + D) (by linarith)
  obtain ⟨CW, hCWpos, hCW⟩ := hW (A + B) (by linarith)
  refine ⟨Real.exp ((|a| + |e| + |b| + |f| + 1) ^ 2) * CM * CW * 2 ^ (B + D),
    by positivity, ?_⟩
  intro ξ w z hξ hw hz
  simp only [comparisonClosedStrip, Set.mem_setOf_eq] at hξ hw hz
  obtain ⟨hξa, hξb⟩ := hξ
  obtain ⟨hwc, hwd⟩ := hw
  obtain ⟨hze, hzf⟩ := hz
  have hK : (ξ + z - 1).re ^ 2 ≤ (|a| + |e| + |b| + |f| + 1) ^ 2 := by
    have hre : (ξ + z - 1).re = ξ.re + z.re - 1 := by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, sub_zero]
    rw [hre]
    have habs : |ξ.re + z.re - 1| ≤ |a| + |e| + |b| + |f| + 1 := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h1 := neg_abs_le a; have h2 := neg_abs_le e
        have h3 := abs_nonneg b; have h4 := abs_nonneg f; linarith
      · have h1 := le_abs_self b; have h2 := le_abs_self f
        have h3 := abs_nonneg a; have h4 := abs_nonneg e; linarith
    have h2 := pow_le_pow_left₀ (abs_nonneg (ξ.re + z.re - 1)) habs 2
    rwa [sq_abs] at h2
  have hexp : ‖Complex.exp ((ξ + z - 1) ^ 2)‖ ≤
      Real.exp ((|a| + |e| + |b| + |f| + 1) ^ 2) * Real.exp (-(ξ.im + z.im) ^ 2) := by
    have h := norm_exp_sq_le (ξ + z - 1) ((|a| + |e| + |b| + |f| + 1) ^ 2) hK
    simpa only [Complex.add_im, Complex.sub_im, Complex.one_im, sub_zero] using h
  have hMz : ‖M z‖ ≤ CM * (1 + |z.im|) ^ (-(A + D)) :=
    hCM z (by simp only [comparisonClosedStrip, Set.mem_setOf_eq]; exact ⟨hze, hzf⟩)
  have hWw : ‖W w‖ ≤ CW * (1 + |w.im|) ^ (-(A + B)) :=
    hCW w (by simp only [comparisonClosedStrip, Set.mem_setOf_eq]; exact ⟨hwc, hwd⟩)
  have hB1 : (2 + |w.im|) ^ B ≤ 2 ^ B * (1 + |w.im|) ^ B :=
    rpow_two_add_le _ _ (abs_nonneg _) hB
  have hD1 : (2 + |z.im|) ^ D ≤ 2 ^ D * (1 + |z.im|) ^ D :=
    rpow_two_add_le _ _ (abs_nonneg _) hD
  have e1 : (1 + |z.im|) ^ (-(A + D)) * (1 + |z.im|) ^ D = (1 + |z.im|) ^ (-A) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + |z.im|)]
    congr 1
    ring
  have e2 : (1 + |w.im|) ^ (-(A + B)) * (1 + |w.im|) ^ B = (1 + |w.im|) ^ (-A) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + |w.im|)]
    congr 1
    ring
  have e3 : (2 : ℝ) ^ B * 2 ^ D = (2 : ℝ) ^ (B + D) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have s1 : ‖Complex.exp ((ξ + z - 1) ^ 2)‖ * ‖M z‖ ≤
      (Real.exp ((|a| + |e| + |b| + |f| + 1) ^ 2) * Real.exp (-(ξ.im + z.im) ^ 2)) *
        (CM * (1 + |z.im|) ^ (-(A + D))) :=
    mul_le_mul hexp hMz (norm_nonneg _) (by positivity)
  have s2 : ‖Complex.exp ((ξ + z - 1) ^ 2)‖ * ‖M z‖ * ‖W w‖ ≤
      (Real.exp ((|a| + |e| + |b| + |f| + 1) ^ 2) * Real.exp (-(ξ.im + z.im) ^ 2)) *
        (CM * (1 + |z.im|) ^ (-(A + D))) * (CW * (1 + |w.im|) ^ (-(A + B))) :=
    mul_le_mul s1 hWw (norm_nonneg _) (by positivity)
  have s3 : ‖Complex.exp ((ξ + z - 1) ^ 2)‖ * ‖M z‖ * ‖W w‖ * (2 + |w.im|) ^ B ≤
      (Real.exp ((|a| + |e| + |b| + |f| + 1) ^ 2) * Real.exp (-(ξ.im + z.im) ^ 2)) *
        (CM * (1 + |z.im|) ^ (-(A + D))) * (CW * (1 + |w.im|) ^ (-(A + B))) *
        (2 ^ B * (1 + |w.im|) ^ B) :=
    mul_le_mul s2 hB1 (by positivity) (by positivity)
  have s4 : ‖Complex.exp ((ξ + z - 1) ^ 2)‖ * ‖M z‖ * ‖W w‖ * (2 + |w.im|) ^ B *
      (2 + |z.im|) ^ D ≤
      (Real.exp ((|a| + |e| + |b| + |f| + 1) ^ 2) * Real.exp (-(ξ.im + z.im) ^ 2)) *
        (CM * (1 + |z.im|) ^ (-(A + D))) * (CW * (1 + |w.im|) ^ (-(A + B))) *
        (2 ^ B * (1 + |w.im|) ^ B) * (2 ^ D * (1 + |z.im|) ^ D) :=
    mul_le_mul s3 hD1 (by positivity) (by positivity)
  have eq : (Real.exp ((|a| + |e| + |b| + |f| + 1) ^ 2) * Real.exp (-(ξ.im + z.im) ^ 2)) *
        (CM * (1 + |z.im|) ^ (-(A + D))) * (CW * (1 + |w.im|) ^ (-(A + B))) *
        (2 ^ B * (1 + |w.im|) ^ B) * (2 ^ D * (1 + |z.im|) ^ D) =
      Real.exp ((|a| + |e| + |b| + |f| + 1) ^ 2) * CM * CW * 2 ^ (B + D) *
        Real.exp (-(ξ.im + z.im) ^ 2) * (1 + |z.im|) ^ (-A) * (1 + |w.im|) ^ (-A) := by
    calc (Real.exp ((|a| + |e| + |b| + |f| + 1) ^ 2) * Real.exp (-(ξ.im + z.im) ^ 2)) *
          (CM * (1 + |z.im|) ^ (-(A + D))) * (CW * (1 + |w.im|) ^ (-(A + B))) *
          (2 ^ B * (1 + |w.im|) ^ B) * (2 ^ D * (1 + |z.im|) ^ D)
        = Real.exp ((|a| + |e| + |b| + |f| + 1) ^ 2) * Real.exp (-(ξ.im + z.im) ^ 2) * CM *
            CW * ((1 + |z.im|) ^ (-(A + D)) * (1 + |z.im|) ^ D) *
            ((1 + |w.im|) ^ (-(A + B)) * (1 + |w.im|) ^ B) * (2 ^ B * 2 ^ D) := by
          ring
      _ = Real.exp ((|a| + |e| + |b| + |f| + 1) ^ 2) * Real.exp (-(ξ.im + z.im) ^ 2) * CM *
            CW * (1 + |z.im|) ^ (-A) * (1 + |w.im|) ^ (-A) * (2 ^ B * 2 ^ D) := by
          rw [e1, e2]
      _ = Real.exp ((|a| + |e| + |b| + |f| + 1) ^ 2) * Real.exp (-(ξ.im + z.im) ^ 2) * CM *
            CW * (1 + |z.im|) ^ (-A) * (1 + |w.im|) ^ (-A) * 2 ^ (B + D) := by
          rw [e3]
      _ = Real.exp ((|a| + |e| + |b| + |f| + 1) ^ 2) * CM * CW * 2 ^ (B + D) *
            Real.exp (-(ξ.im + z.im) ^ 2) * (1 + |z.im|) ^ (-A) * (1 + |w.im|) ^ (-A) := by
          ring
  rw [comparisonGaussianMellinWeight, norm_mul, norm_mul]
  refine s4.trans (le_of_eq ?_)
  rw [comparisonHeightEnvelope]
  exact eq.trans (by ring)

private lemma weight_shift (k t ν : ℝ) (hk : 0 ≤ k) :
    (1+|ν|)^(-k) ≤ (1+|t|)^(-k) * (1+|t+ν|)^k := by
  have ht : 1+|t| ≤ (1+|t+ν|)*(1+|ν|) := by
    have hh : |t| ≤ |t+ν|+|ν| := by
      simpa using abs_sub (t+ν) ν
    nlinarith [abs_nonneg (t+ν), abs_nonneg ν]
  have hh := Real.rpow_le_rpow (by positivity : 0 ≤ 1+|t|) ht hk
  rw [Real.mul_rpow (by positivity) (by positivity)] at hh
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  have hd : (1+|t|)^k / (1+|ν|)^k ≤ (1+|t+ν|)^k :=
    (div_le_iff₀ (by positivity)).mpr hh
  have hi := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ ((1+|t|)^k)⁻¹)
  have ht0 : (1+|t|)^k ≠ 0 := by positivity
  simpa [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ ht0] using hi

private lemma gauss_poly (k x : ℝ) (hk : 0 ≤ k) :
    Real.exp (-x^2) * (1+|x|)^k ≤
      Real.exp (k^2/2) * Real.exp (-(1/2:ℝ)*x^2) := by
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+|x|)
  have hm := mul_le_mul_of_nonneg_right hl hk
  have hs := sq_nonneg (|x|-k)
  nlinarith [sq_abs x]

theorem comparisonHeightEnvelope_convolution (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      Integrable (fun p : ℝ × ℝ => comparisonHeightEnvelope (A + 2) t p.1 p.2) ∧
      (∫ p : ℝ × ℝ, comparisonHeightEnvelope (A + 2) t p.1 p.2) ≤
        C * (1 + |t|) ^ (-(A + 2)) := by
  let k := A+2
  have hk : 0 ≤ k := by dsimp [k]; linarith
  have hw : Integrable (fun x : ℝ => (1+|x|)^(-k)) := by
    simpa only [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) (r := k) (by simp [k]; linarith))
  have hg : Integrable (fun x : ℝ => Real.exp (-(1/2:ℝ)*x^2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  let G := ∫ x : ℝ, Real.exp (-(1/2:ℝ)*x^2)
  let W := ∫ x : ℝ, (1+|x|)^(-k)
  have hG : 0 ≤ G := integral_nonneg (fun _ => Real.exp_nonneg _)
  have hW : 0 ≤ W := integral_nonneg (fun _ => by positivity)
  refine ⟨Real.exp (k^2/2) * G * W + 1, by positivity, ?_⟩
  intro t
  have hmajor : Integrable (fun p : ℝ × ℝ =>
      (Real.exp (k^2/2) * (1+|t|)^(-k)) *
        (Real.exp (-(1/2:ℝ)*(t+p.2)^2) * (1+|p.1|)^(-k))) := by
    have h := hw.mul_prod (hg.comp_add_left t)
    simpa only [Measure.volume_eq_prod, mul_comm] using h.const_mul (Real.exp (k^2/2) * (1+|t|)^(-k))
  have hbound : ∀ p : ℝ × ℝ, comparisonHeightEnvelope k t p.1 p.2 ≤
      (Real.exp (k^2/2) * (1+|t|)^(-k)) *
        (Real.exp (-(1/2:ℝ)*(t+p.2)^2) * (1+|p.1|)^(-k)) := by
    intro p
    have h := mul_le_mul_of_nonneg_left (weight_shift k t p.2 hk)
      (Real.exp_nonneg (-(t+p.2)^2))
    have h' := mul_le_mul_of_nonneg_right (gauss_poly k (t+p.2) hk)
      (by positivity : 0 ≤ (1+|t|)^(-k))
    have hh : Real.exp (-(t+p.2)^2)*(1+|p.2|)^(-k) ≤
        (Real.exp (k^2/2)*Real.exp (-(1/2:ℝ)*(t+p.2)^2)) * (1+|t|)^(-k) := by
      nlinarith [h,h']
    have hfinal := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (1+|p.1|)^(-k))
    simpa only [comparisonHeightEnvelope, mul_assoc, mul_left_comm, mul_comm] using hfinal
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => comparisonHeightEnvelope k t p.1 p.2) volume := by
    apply Measurable.aestronglyMeasurable
    unfold comparisonHeightEnvelope
    fun_prop
  have hi : Integrable (fun p : ℝ × ℝ => comparisonHeightEnvelope k t p.1 p.2) :=
    hmajor.mono' hm (Filter.Eventually.of_forall (fun p => by
      rw [Real.norm_of_nonneg (by unfold comparisonHeightEnvelope; positivity)]
      exact hbound p))
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ p : ℝ × ℝ, (Real.exp (k^2/2) * (1+|t|)^(-k)) *
        (Real.exp (-(1/2:ℝ)*(t+p.2)^2) * (1+|p.1|)^(-k)) :=
      integral_mono hi hmajor hbound
    _ = Real.exp (k^2/2) * G * W * (1+|t|)^(-k) := by
      rw [integral_const_mul]
      simp_rw [mul_comm (Real.exp (-(1/2:ℝ)*(t+_ )^2)) ((1+|(_ : ℝ)|)^(-k))]
      rw [Measure.volume_eq_prod, integral_prod_mul
        (fun x : ℝ => (1+|x|)^(-k)) (fun x : ℝ => Real.exp (-(1/2:ℝ)*(t+x)^2)),
        integral_add_left_eq_self (fun x : ℝ => Real.exp (-(1/2:ℝ)*x^2)) t]
      dsimp [G,W]
      ring
    _ ≤ (Real.exp (k^2/2)*G*W+1)*(1+|t|)^(-(A+2)) := by
      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem comparisonHeightEnvelope_integrable (A : ℝ) (hA : 0 ≤ A) :
    Integrable (fun p : ℝ × ℝ × ℝ =>
      comparisonHeightEnvelope (A + 2) p.1 p.2.1 p.2.2) := by
  obtain ⟨C, hC, h⟩ := comparisonHeightEnvelope_convolution A hA
  have hi : Integrable (fun t : ℝ => (1 + |t|) ^ (-(A+2))) := by
    simpa only [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) (r := A+2) (by simp; linarith))
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ =>
      comparisonHeightEnvelope (A+2) p.1 p.2.1 p.2.2) volume := by
    unfold comparisonHeightEnvelope
    apply Continuous.aestronglyMeasurable
    have hν : Continuous (fun p : ℝ × ℝ × ℝ => (1 + |p.2.2|) ^ (-(A+2))) :=
      (by fun_prop : Continuous (fun p : ℝ × ℝ × ℝ => 1 + |p.2.2|)).rpow_const
        (fun p => Or.inl (by positivity))
    have hτ : Continuous (fun p : ℝ × ℝ × ℝ => (1 + |p.2.1|) ^ (-(A+2))) :=
      (by fun_prop : Continuous (fun p : ℝ × ℝ × ℝ => 1 + |p.2.1|)).rpow_const
        (fun p => Or.inl (by positivity))
    exact ((by fun_prop : Continuous (fun p : ℝ × ℝ × ℝ => Real.exp (-(p.1 + p.2.2)^2))).mul hν).mul hτ
  have hn : ∀ p : ℝ × ℝ × ℝ, 0 ≤ comparisonHeightEnvelope (A+2) p.1 p.2.1 p.2.2 := by
    intro p; unfold comparisonHeightEnvelope; positivity
  apply (integrable_prod_iff hm).mpr
  constructor
  · exact Filter.Eventually.of_forall (fun t => (h t).1)
  · apply (hi.const_mul C).mono'
    · exact hm.norm.integral_prod_right'
    · filter_upwards [] with t
      have heq : (fun p : ℝ × ℝ => ‖comparisonHeightEnvelope (A+2) t p.1 p.2‖) =
          (fun p : ℝ × ℝ => comparisonHeightEnvelope (A+2) t p.1 p.2) := by
        funext p; exact Real.norm_of_nonneg (hn (t,p))
      rw [heq, Real.norm_of_nonneg (integral_nonneg (fun p => hn (t,p)))]
      exact (h t).2

theorem comparisonHeightEnvelope_convolution_xiHeight (A E : ℝ) (hA : 0 ≤ A) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      Integrable (fun p : ℝ × ℝ => comparisonHeightEnvelope (A + E + 2) t p.1 p.2) ∧
      (∫ p : ℝ × ℝ, comparisonHeightEnvelope (A + E + 2) t p.1 p.2) * (2 + |t|) ^ E ≤
        C * (1 + |t|) ^ (-A) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := comparisonHeightEnvelope_convolution (A + E) (by linarith)
  refine ⟨C₀ * 2 ^ E, by positivity, ?_⟩
  intro t
  obtain ⟨hint, hb⟩ := hC₀ t
  refine ⟨hint, ?_⟩
  have ht2 : 0 ≤ (2 + |t|) ^ E := Real.rpow_nonneg (by positivity) _
  have hb2 : (2 + |t|) ^ E ≤ 2 ^ E * (1 + |t|) ^ E := by
    have hbase : 2 + |t| ≤ 2 * (1 + |t|) := by
      have := abs_nonneg t; nlinarith
    have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 2 + |t|) hbase hE
    rwa [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ 1 + |t|)] at h
  calc (∫ p : ℝ × ℝ, comparisonHeightEnvelope (A + E + 2) t p.1 p.2) * (2 + |t|) ^ E
      ≤ (C₀ * (1 + |t|) ^ (-(A + E + 2))) * (2 + |t|) ^ E :=
        mul_le_mul_of_nonneg_right hb ht2
    _ ≤ (C₀ * (1 + |t|) ^ (-(A + E + 2))) * (2 ^ E * (1 + |t|) ^ E) :=
        mul_le_mul_of_nonneg_left hb2
          (mul_nonneg hC₀pos.le (Real.rpow_nonneg (by positivity) _))
    _ = C₀ * 2 ^ E * (1 + |t|) ^ (-(A + 2)) := by
        have he : -(A + E + 2) + E = -(A + 2) := by ring
        have hr : (1 + |t|) ^ (-(A + E + 2)) * (1 + |t|) ^ E = (1 + |t|) ^ (-(A + 2)) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + |t|), he]
        calc C₀ * (1 + |t|) ^ (-(A + E + 2)) * (2 ^ E * (1 + |t|) ^ E)
            = (C₀ * 2 ^ E) * ((1 + |t|) ^ (-(A + E + 2)) * (1 + |t|) ^ E) := by ring
          _ = C₀ * 2 ^ E * (1 + |t|) ^ (-(A + 2)) := by rw [hr]
    _ ≤ C₀ * 2 ^ E * (1 + |t|) ^ (-A) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by have := abs_nonneg t; linarith) (by linarith))
          (by positivity)

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.NumeratorPoleExtraction
section






namespace DedekindZetaZeroFree

noncomputable section
open MeasureTheory Complex

namespace PrincipalWShift

def kernel (Z : ℝ) (M W ζ L : ℂ → ℂ) (H : ℂ → ℂ → ℂ → ℂ)
    (ξ w z : ℂ) : ℂ :=
  comparisonRealPower (comparisonX Z) (1 / 2 - z) *
    comparisonRealPower Z (ξ + z - 1) *
    comparisonRealPower (comparisonY Z) (w - 1) *
    Complex.exp ((ξ + z - 1) ^ 2) * M z * W w *
    (ζ (6 * z) * ζ w / L ξ) * H ξ w z

def J (Z : ℝ) (M W ζ L : ℂ → ℂ) (H : ℂ → ℂ → ℂ → ℂ)
    (σξ σw σz : ℝ) : ℂ :=
  comparisonTripleVerticalIntegral σξ σw σz (kernel Z M W ζ L H)

def clearedKernel (Z : ℝ) (M W ζ L R : ℂ → ℂ)
    (H : ℂ → ℂ → ℂ → ℂ) (ξ w z : ℂ) : ℂ :=
  comparisonRealPower (comparisonX Z) (1 / 2 - z) *
    comparisonRealPower Z (ξ + z - 1) *
    comparisonRealPower (comparisonY Z) (w - 1) *
    Complex.exp ((ξ + z - 1) ^ 2) * M z * W w *
    (ζ (6 * z) * R w / L ξ) * H ξ w z

def residueKernel (Z : ℝ) (M W ζ L : ℂ → ℂ)
    (H : ℂ → ℂ → ℂ → ℂ) (ξ z : ℂ) : ℂ :=
  comparisonRealPower (comparisonX Z) (1 / 2 - z) *
    comparisonRealPower Z (ξ + z - 1) *
    Complex.exp ((ξ + z - 1) ^ 2) * M z * W 1 *
    (ζ (6 * z) / L ξ) * H ξ 1 z

def doubleVerticalIntegral (σξ σz : ℝ) (f : ℂ → ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ ^ 2 *
    ∫ t : ℝ × ℝ,
      f ((σξ : ℂ) + (t.1 : ℂ) * I)
        ((σz : ℂ) + (t.2 : ℂ) * I)

theorem clearedKernel_one (Z : ℝ) (M W ζ L R : ℂ → ℂ)
    (H : ℂ → ℂ → ℂ → ℂ) (ξ z : ℂ) :
    clearedKernel Z M W ζ L R H ξ 1 z =
      R 1 * residueKernel Z M W ζ L H ξ z := by
  simp only [clearedKernel, residueKernel, sub_self, comparisonRealPower,
    zero_mul, Complex.exp_zero, mul_one]
  ring

def reorder : ((ℝ × ℝ) × ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
  MeasurableEquiv.prodAssoc.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm)

private lemma reorder_preserving : MeasurePreserving reorder volume volume := by
  have hi : MeasurePreserving (id : ℝ → ℝ) volume volume := MeasurePreserving.id volume
  have hs : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_swap
  exact (hi.prod hs).comp volume_preserving_prodAssoc

private lemma reorder_integrable (f : ℝ × (ℝ × ℝ) → ℂ) (hf : Integrable f) :
    Integrable (fun p : (ℝ × ℝ) × ℝ => f (p.1.1, p.2, p.1.2)) := by
  exact (reorder_preserving.integrable_comp_emb reorder.measurableEmbedding).mpr hf

private lemma reorder_integral (f : ℝ × (ℝ × ℝ) → ℂ) (hf : Integrable f) :
    (∫ p, f p) = ∫ p : ℝ × ℝ, ∫ t : ℝ, f (p.1, t, p.2) := by
  rw [← reorder_preserving.integral_comp reorder.measurableEmbedding f]
  exact integral_prod _ (reorder_integrable f hf)

private lemma last_integral (f : ℝ × (ℝ × ℝ) → ℂ) (hf : Integrable f) :
    (∫ p, f p) = ∫ p : ℝ × ℝ, ∫ t : ℝ, f (p.1, p.2, t) := by
  rw [← volume_preserving_prodAssoc.integral_comp
    MeasurableEquiv.prodAssoc.measurableEmbedding f]
  exact integral_prod _
    ((volume_preserving_prodAssoc.integrable_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hf)

private lemma separate_height_measurable (f : ℝ → ℝ → ℝ → ℂ)
    (hx : ∀ y z, Continuous (fun x => f x y z))
    (hy : ∀ x z, Continuous (fun y => f x y z))
    (hz : ∀ x y, Continuous (fun z => f x y z)) :
    Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) := by
  exact measurable_uncurry_of_continuous_of_measurable
    (u := fun x (p : ℝ × ℝ) => f x p.1 p.2)
    (fun p => hx p.1 p.2)
    (fun x => measurable_uncurry_of_continuous_of_measurable
      (u := fun y z => f x y z) (hy x) (fun y => (hz x y).measurable))

theorem initial_corridor
    (Z : ℝ) (hZ : 1 ≤ Z) (M W ζ L : ℂ → ℂ)
    (H : ℂ → ℂ → ℂ → ℂ) (U : Set (ℂ × ℂ × ℂ))
    (C : ℝ) (hC : 0 ≤ C) (hU : IsOpen U)
    (hcorridor : ∀ ξ w z : ℂ,
      ξ.re ∈ Set.Icc comparisonSigma₁ 4 →
      w.re ∈ Set.Icc comparisonSigma₁ 4 →
      z.re ∈ Set.Icc comparisonZeta₁ 2 → (ξ, w, z) ∈ U)
    (hξ : ∀ w z : ℂ, DifferentiableOn ℂ (fun ξ => kernel Z M W ζ L H ξ w z)
      {ξ | (ξ, w, z) ∈ U})
    (hw : ∀ ξ z : ℂ, DifferentiableOn ℂ (fun w => kernel Z M W ζ L H ξ w z)
      {w | (ξ, w, z) ∈ U})
    (hz : ∀ ξ w : ℂ, DifferentiableOn ℂ (fun z => kernel Z M W ζ L H ξ w z)
      {z | (ξ, w, z) ∈ U})
    (hdecay : ∀ ξ w z : ℂ, (ξ, w, z) ∈ U →
      ‖kernel Z M W ζ L H ξ w z‖ ≤
        C * (1 + |ξ.im|) ^ (-2 : ℝ) *
          (1 + |w.im|) ^ (-2 : ℝ) * (1 + |z.im|) ^ (-2 : ℝ)) :
    J Z M W ζ L H 4 4 2 =
      J Z M W ζ L H comparisonSigma₁ comparisonSigma₁ comparisonZeta₁ := by
  let g : ℝ → ℝ := fun t => (1 + |t|) ^ (-2 : ℝ)
  let F (a b c : ℝ) (x y z : ℝ) : ℂ :=
    kernel Z M W ζ L H ((a : ℂ) + (x : ℂ) * I)
      ((b : ℂ) + (y : ℂ) * I) ((c : ℂ) + (z : ℂ) * I)
  have hg : Integrable g := by
    simpa only [g, Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (r := 2) (μ := volume) (by simp))
  have hg3 : Integrable (fun t : ℝ × ℝ × ℝ =>
      (C * g t.1) * (g t.2.1 * g t.2.2)) :=
    (hg.const_mul C).mul_prod (hg.mul_prod hg)
  have hi (a b c : ℝ)
      (ha : a ∈ Set.Icc comparisonSigma₁ 4)
      (hb : b ∈ Set.Icc comparisonSigma₁ 4)
      (hc : c ∈ Set.Icc comparisonZeta₁ 2) :
      Integrable (fun t : ℝ × ℝ × ℝ => F a b c t.1 t.2.1 t.2.2) := by
    have hx (y z : ℝ) : Continuous (fun x => F a b c x y z) := by
      apply (hξ _ _).continuousOn.comp_continuous (by fun_prop)
      intro x
      exact hcorridor _ _ _ (by simpa using ha) (by simpa using hb)
        (by simpa using hc)
    have hy (x z : ℝ) : Continuous (fun y => F a b c x y z) := by
      apply (hw _ _).continuousOn.comp_continuous (by fun_prop)
      intro y
      exact hcorridor _ _ _ (by simpa using ha) (by simpa using hb)
        (by simpa using hc)
    have hz' (x y : ℝ) : Continuous (fun z => F a b c x y z) := by
      apply (hz _ _).continuousOn.comp_continuous (by fun_prop)
      intro z
      exact hcorridor _ _ _ (by simpa using ha) (by simpa using hb)
        (by simpa using hc)
    apply hg3.mono' (separate_height_measurable (F a b c) hx hy hz').aestronglyMeasurable
    filter_upwards [] with t
    have hd := hdecay ((a : ℂ) + (t.1 : ℂ) * I)
      ((b : ℂ) + (t.2.1 : ℂ) * I) ((c : ℂ) + (t.2.2 : ℂ) * I)
      (hcorridor _ _ _ (by simpa using ha) (by simpa using hb)
        (by simpa using hc))
    simpa only [F, g, mul_assoc, add_im, ofReal_im, mul_im, I_re, I_im,
      zero_mul, mul_zero, zero_add, mul_one, add_zero, ofReal_re] using hd
  have hσ : comparisonSigma₁ < 4 := by norm_num [comparisonSigma₁, comparisonDelta]
  have hζ : comparisonZeta₁ < 2 := by norm_num [comparisonZeta₁, comparisonDelta]
  have hσ₀ : comparisonSigma₁ ∈ Set.Icc comparisonSigma₁ 4 := ⟨le_rfl, hσ.le⟩
  have hσ₄ : (4 : ℝ) ∈ Set.Icc comparisonSigma₁ 4 := ⟨hσ.le, le_rfl⟩
  have hζ₀ : comparisonZeta₁ ∈ Set.Icc comparisonZeta₁ 2 := ⟨le_rfl, hζ.le⟩
  have hζ₂ : (2 : ℝ) ∈ Set.Icc comparisonZeta₁ 2 := ⟨hζ.le, le_rfl⟩
  have shiftξ (b c : ℝ) (hb : b ∈ Set.Icc comparisonSigma₁ 4)
      (hc : c ∈ Set.Icc comparisonZeta₁ 2) (y z : ℝ) :
      (∫ x : ℝ, F comparisonSigma₁ b c x y z) = ∫ x : ℝ, F 4 b c x y z := by
    let w' : ℂ := (b : ℂ) + (y : ℂ) * I
    let z' : ℂ := (c : ℂ) + (z : ℂ) * I
    apply verticalIntegral_eq_of_strip_decay comparisonSigma₁ 4
      (C * g y * g z) (fun ξ => kernel Z M W ζ L H ξ w' z')
      {ξ | (ξ, w', z') ∈ U} hσ
    · exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
        (Real.rpow_nonneg (by positivity) _)
    · exact hU.preimage (by fun_prop)
    · intro ξ hξ'
      exact hcorridor _ _ _ hξ' (by simpa [w'] using hb) (by simpa [z'] using hc)
    · exact hξ w' z'
    · intro ξ hξ'
      have hd := hdecay ξ w' z'
        (hcorridor _ _ _ hξ' (by simpa [w'] using hb) (by simpa [z'] using hc))
      convert hd using 1 <;> simp only [w', z', g, add_im, ofReal_im, mul_im,
        I_re, I_im, zero_mul, mul_zero, zero_add, mul_one, add_zero, ofReal_re]
      ring
  have shiftw (a c : ℝ) (ha : a ∈ Set.Icc comparisonSigma₁ 4)
      (hc : c ∈ Set.Icc comparisonZeta₁ 2) (x z : ℝ) :
      (∫ y : ℝ, F a comparisonSigma₁ c x y z) = ∫ y : ℝ, F a 4 c x y z := by
    let ξ' : ℂ := (a : ℂ) + (x : ℂ) * I
    let z' : ℂ := (c : ℂ) + (z : ℂ) * I
    apply verticalIntegral_eq_of_strip_decay comparisonSigma₁ 4
      (C * g x * g z) (fun w => kernel Z M W ζ L H ξ' w z')
      {w | (ξ', w, z') ∈ U} hσ
    · exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
        (Real.rpow_nonneg (by positivity) _)
    · exact hU.preimage (by fun_prop)
    · intro w hw'
      exact hcorridor _ _ _ (by simpa [ξ'] using ha) hw' (by simpa [z'] using hc)
    · exact hw ξ' z'
    · intro w hw'
      have hd := hdecay ξ' w z'
        (hcorridor _ _ _ (by simpa [ξ'] using ha) hw' (by simpa [z'] using hc))
      convert hd using 1 <;> simp only [ξ', z', g, add_im, ofReal_im, mul_im,
        I_re, I_im, zero_mul, mul_zero, zero_add, mul_one, add_zero, ofReal_re]
      ring
  have shiftz (a b : ℝ) (ha : a ∈ Set.Icc comparisonSigma₁ 4)
      (hb : b ∈ Set.Icc comparisonSigma₁ 4) (x y : ℝ) :
      (∫ z : ℝ, F a b comparisonZeta₁ x y z) = ∫ z : ℝ, F a b 2 x y z := by
    let ξ' : ℂ := (a : ℂ) + (x : ℂ) * I
    let w' : ℂ := (b : ℂ) + (y : ℂ) * I
    apply verticalIntegral_eq_of_strip_decay comparisonZeta₁ 2
      (C * g x * g y) (fun z => kernel Z M W ζ L H ξ' w' z)
      {z | (ξ', w', z) ∈ U} hζ
    · exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
        (Real.rpow_nonneg (by positivity) _)
    · exact hU.preimage (by fun_prop)
    · intro z hz'
      exact hcorridor _ _ _ (by simpa [ξ'] using ha) (by simpa [w'] using hb) hz'
    · exact hz ξ' w'
    · intro z hz'
      have hd := hdecay ξ' w' z
        (hcorridor _ _ _ (by simpa [ξ'] using ha) (by simpa [w'] using hb) hz')
      simpa [ξ', w', g] using hd
  unfold J comparisonTripleVerticalIntegral
  congr 1
  change (∫ t : ℝ × ℝ × ℝ, F 4 4 2 t.1 t.2.1 t.2.2) =
    ∫ t : ℝ × ℝ × ℝ, F comparisonSigma₁ comparisonSigma₁ comparisonZeta₁
      t.1 t.2.1 t.2.2
  calc
    _ = ∫ p : ℝ × ℝ, ∫ x : ℝ, F 4 4 2 x p.1 p.2 :=
      integral_prod_symm _ (hi 4 4 2 hσ₄ hσ₄ hζ₂)
    _ = ∫ p : ℝ × ℝ, ∫ x : ℝ, F comparisonSigma₁ 4 2 x p.1 p.2 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun p => (shiftξ 4 2 hσ₄ hζ₂ p.1 p.2).symm)
    _ = ∫ t : ℝ × ℝ × ℝ, F comparisonSigma₁ 4 2 t.1 t.2.1 t.2.2 :=
      (integral_prod_symm _ (hi comparisonSigma₁ 4 2 hσ₀ hσ₄ hζ₂)).symm
    _ = ∫ p : ℝ × ℝ, ∫ y : ℝ, F comparisonSigma₁ 4 2 p.1 y p.2 :=
      reorder_integral _ (hi comparisonSigma₁ 4 2 hσ₀ hσ₄ hζ₂)
    _ = ∫ p : ℝ × ℝ, ∫ y : ℝ, F comparisonSigma₁ comparisonSigma₁ 2 p.1 y p.2 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall
        (fun p => (shiftw comparisonSigma₁ 2 hσ₀ hζ₂ p.1 p.2).symm)
    _ = ∫ t : ℝ × ℝ × ℝ, F comparisonSigma₁ comparisonSigma₁ 2 t.1 t.2.1 t.2.2 :=
      (reorder_integral _ (hi comparisonSigma₁ comparisonSigma₁ 2 hσ₀ hσ₀ hζ₂)).symm
    _ = ∫ p : ℝ × ℝ, ∫ z : ℝ, F comparisonSigma₁ comparisonSigma₁ 2 p.1 p.2 z :=
      last_integral _ (hi comparisonSigma₁ comparisonSigma₁ 2 hσ₀ hσ₀ hζ₂)
    _ = ∫ p : ℝ × ℝ, ∫ z : ℝ,
        F comparisonSigma₁ comparisonSigma₁ comparisonZeta₁ p.1 p.2 z := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall
        (fun p => (shiftz comparisonSigma₁ comparisonSigma₁ hσ₀ hσ₀ p.1 p.2).symm)
    _ = _ := (last_integral _
      (hi comparisonSigma₁ comparisonSigma₁ comparisonZeta₁ hσ₀ hσ₀ hζ₀)).symm

private lemma pole_slice (Z : ℝ) (M W ζ L R : ℂ → ℂ)
    (H : ℂ → ℂ → ℂ → ℂ) (U : Set ℂ) (C : ℝ)
    (hU : IsOpen U)
    (hstrip : comparisonClosedStrip (19 / 20) comparisonSigma₁ ⊆ U)
    (hR : ∀ w ∈ U, w ≠ 1 → R w = (w - 1) * ζ w)
    (hhol : ∀ ξ z : ℂ, ξ.re = comparisonSigma₁ → z.re = comparisonZeta₁ →
      DifferentiableOn ℂ (fun w => clearedKernel Z M W ζ L R H ξ w z) U)
    (hdecay : ∀ ξ w z : ℂ,
      ξ.re = comparisonSigma₁ → z.re = comparisonZeta₁ →
      w ∈ comparisonClosedStrip (19 / 20) comparisonSigma₁ → 1 ≤ |w.im| →
      ‖kernel Z M W ζ L H ξ w z‖ ≤
        C * (1 + |ξ.im|) ^ (-2 : ℝ) *
          (1 + |z.im|) ^ (-2 : ℝ) * (1 + |w.im|) ^ (-2 : ℝ))
    (p : ℝ × ℝ)
    (hleft : Integrable (fun t : ℝ => kernel Z M W ζ L H
      ((comparisonSigma₁ : ℂ) + (p.1 : ℂ) * I) ((19 / 20 : ℂ) + (t : ℂ) * I)
      ((comparisonZeta₁ : ℂ) + (p.2 : ℂ) * I)))
    (hright : Integrable (fun t : ℝ => kernel Z M W ζ L H
      ((comparisonSigma₁ : ℂ) + (p.1 : ℂ) * I)
      ((comparisonSigma₁ : ℂ) + (t : ℂ) * I)
      ((comparisonZeta₁ : ℂ) + (p.2 : ℂ) * I))) :
    comparisonVerticalIntegral comparisonSigma₁
      (kernel Z M W ζ L H ((comparisonSigma₁ : ℂ) + (p.1 : ℂ) * I) ·
        ((comparisonZeta₁ : ℂ) + (p.2 : ℂ) * I)) =
      comparisonVerticalIntegral (19 / 20)
        (kernel Z M W ζ L H ((comparisonSigma₁ : ℂ) + (p.1 : ℂ) * I) ·
          ((comparisonZeta₁ : ℂ) + (p.2 : ℂ) * I)) +
      R 1 * residueKernel Z M W ζ L H
        ((comparisonSigma₁ : ℂ) + (p.1 : ℂ) * I)
        ((comparisonZeta₁ : ℂ) + (p.2 : ℂ) * I) := by
  let ξ : ℂ := (comparisonSigma₁ : ℂ) + (p.1 : ℂ) * I
  let z : ℂ := (comparisonZeta₁ : ℂ) + (p.2 : ℂ) * I
  let f := fun w => kernel Z M W ζ L H ξ w z
  let A := fun w => clearedKernel Z M W ζ L R H ξ w z
  have hξ : ξ.re = comparisonSigma₁ := by simp [ξ]
  have hz : z.re = comparisonZeta₁ := by simp [z]
  have hab : (19 / 20 : ℝ) ≤ comparisonSigma₁ := by
    norm_num [comparisonSigma₁, comparisonDelta]
  have hap : (19 / 20 : ℝ) < 1 := by norm_num
  have hpb : (1 : ℝ) < comparisonSigma₁ := by
    norm_num [comparisonSigma₁, comparisonDelta]
  have hAs : DifferentiableOn ℂ A
      {w : ℂ | (19 / 20 : ℝ) ≤ w.re ∧ w.re ≤ comparisonSigma₁} :=
    (hhol ξ z hξ hz).mono hstrip
  have hF : ∀ w : ℂ, (19 / 20 : ℝ) ≤ w.re → w.re ≤ comparisonSigma₁ →
      w ≠ 1 → f w = A w / (w - 1) := by
    intro w hw₁ hw₂ hw
    have hr := hR w (hstrip ⟨hw₁, hw₂⟩) hw
    dsimp [f, A, kernel, clearedKernel]
    rw [hr]
    field_simp
  have hb : ∀ x ∈ Set.Icc (19 / 20 : ℝ) comparisonSigma₁,
      ∀ y : ℝ, 1 ≤ |y| →
      ‖f ((x : ℂ) + y * I)‖ ≤
        (C * (1 + |ξ.im|) ^ (-2 : ℝ) * (1 + |z.im|) ^ (-2 : ℝ)) *
          (1 + |y|) ^ (-2 : ℝ) := by
    intro x hx y hy
    simpa [f] using hdecay ξ ((x : ℂ) + y * I) z hξ hz
      (by simpa [comparisonClosedStrip] using hx) (by simpa using hy)
  have hlo := ComparisonShiftProof.horizontal_decay_limit f (19 / 20)
    comparisonSigma₁ (C * (1 + |ξ.im|) ^ (-2 : ℝ) *
      (1 + |z.im|) ^ (-2 : ℝ)) (-1) hab (by norm_num) hb
  have hhi := ComparisonShiftProof.horizontal_decay_limit f (19 / 20)
    comparisonSigma₁ (C * (1 + |ξ.im|) ^ (-2 : ℝ) *
      (1 + |z.im|) ^ (-2 : ℝ)) 1 hab (by norm_num) hb
  have h := ComparisonShiftProof.simple_pole_of_boundary_control A f hap hpb
    hAs hF (by simpa [f, ξ, z] using hleft)
    (by simpa [f, ξ, z] using hright) (by simpa using hlo) (by simpa using hhi)
  simpa [f, A, ξ, z, clearedKernel_one] using h

theorem numerator_pole
    (Z : ℝ) (hZ : 1 ≤ Z) (M W ζ L R : ℂ → ℂ)
    (H : ℂ → ℂ → ℂ → ℂ) (U : Set ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hU : IsOpen U)
    (hstrip : comparisonClosedStrip (19 / 20) comparisonSigma₁ ⊆ U)
    (hR : ∀ w ∈ U, w ≠ 1 → R w = (w - 1) * ζ w)
    (hhol : ∀ ξ z : ℂ, ξ.re = comparisonSigma₁ → z.re = comparisonZeta₁ →
      DifferentiableOn ℂ (fun w => clearedKernel Z M W ζ L R H ξ w z) U)
    (hdecay : ∀ ξ w z : ℂ,
      ξ.re = comparisonSigma₁ → z.re = comparisonZeta₁ →
      w ∈ comparisonClosedStrip (19 / 20) comparisonSigma₁ → 1 ≤ |w.im| →
      ‖kernel Z M W ζ L H ξ w z‖ ≤
        C * (1 + |ξ.im|) ^ (-2 : ℝ) *
          (1 + |z.im|) ^ (-2 : ℝ) * (1 + |w.im|) ^ (-2 : ℝ))
    (hendpoints : ∀ σw ∈ ({(19 / 20 : ℝ), comparisonSigma₁} : Set ℝ),
      Integrable (fun t : ℝ × ℝ × ℝ =>
        kernel Z M W ζ L H
          ((comparisonSigma₁ : ℂ) + (t.1 : ℂ) * I)
          ((σw : ℂ) + (t.2.1 : ℂ) * I)
          ((comparisonZeta₁ : ℂ) + (t.2.2 : ℂ) * I)))
    (hresidue : Integrable (fun t : ℝ × ℝ =>
      residueKernel Z M W ζ L H
        ((comparisonSigma₁ : ℂ) + (t.1 : ℂ) * I)
        ((comparisonZeta₁ : ℂ) + (t.2 : ℂ) * I))) :
    J Z M W ζ L H comparisonSigma₁ comparisonSigma₁ comparisonZeta₁ =
      J Z M W ζ L H comparisonSigma₁ (19 / 20) comparisonZeta₁ +
        R 1 * doubleVerticalIntegral comparisonSigma₁ comparisonZeta₁
          (residueKernel Z M W ζ L H) := by
  let F (σ : ℝ) (p : ℝ × ℝ) (t : ℝ) : ℂ :=
    kernel Z M W ζ L H
      ((comparisonSigma₁ : ℂ) + (p.1 : ℂ) * I)
      ((σ : ℂ) + (t : ℂ) * I)
      ((comparisonZeta₁ : ℂ) + (p.2 : ℂ) * I)
  let V (σ : ℝ) (p : ℝ × ℝ) : ℂ :=
    comparisonVerticalIntegral σ
      (fun w => kernel Z M W ζ L H
        ((comparisonSigma₁ : ℂ) + (p.1 : ℂ) * I) w
        ((comparisonZeta₁ : ℂ) + (p.2 : ℂ) * I))
  have hi (σ : ℝ) (hσ : σ ∈ ({(19 / 20 : ℝ), comparisonSigma₁} : Set ℝ)) :
      Integrable (fun p : (ℝ × ℝ) × ℝ => F σ p.1 p.2) := by
    exact reorder_integrable _ (hendpoints σ hσ)
  have hVI (σ : ℝ) (hσ : σ ∈ ({(19 / 20 : ℝ), comparisonSigma₁} : Set ℝ)) :
      Integrable (V σ) := by
    have hh := (hi σ hσ).integral_prod_left
    exact (by simpa [V, F, comparisonVerticalIntegral] using
      hh.const_mul ((2 * (Real.pi : ℂ))⁻¹))
  have hJ (σ : ℝ) (hσ : σ ∈ ({(19 / 20 : ℝ), comparisonSigma₁} : Set ℝ)) :
      J Z M W ζ L H comparisonSigma₁ σ comparisonZeta₁ =
        (2 * (Real.pi : ℂ))⁻¹ ^ 2 * ∫ p : ℝ × ℝ, V σ p := by
    unfold J comparisonTripleVerticalIntegral
    rw [reorder_integral _ (hendpoints σ hσ)]
    simp only [V, comparisonVerticalIntegral, integral_const_mul]
    ring
  have hl := (hi (19 / 20) (by simp)).prod_right_ae
  have hr := (hi comparisonSigma₁ (by simp)).prod_right_ae
  have hp : ∀ᵐ p : ℝ × ℝ, V comparisonSigma₁ p =
      V (19 / 20) p + R 1 * residueKernel Z M W ζ L H
        ((comparisonSigma₁ : ℂ) + (p.1 : ℂ) * I)
        ((comparisonZeta₁ : ℂ) + (p.2 : ℂ) * I) := by
    filter_upwards [hl, hr] with p hl hr
    apply pole_slice Z M W ζ L R H U C hU hstrip hR hhol hdecay p
    · simpa only [F, ofReal_div, ofReal_ofNat, ofReal_one] using hl
    · simpa only [F] using hr
  rw [hJ comparisonSigma₁ (by simp), hJ (19 / 20) (by simp)]
  rw [integral_congr_ae hp,
    integral_add (hVI (19 / 20) (by simp)) (hresidue.const_mul (R 1)),
    integral_const_mul]
  unfold doubleVerticalIntegral
  ring

end PrincipalWShift
end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Comparison.ContourExponentMargins
section






namespace DedekindZetaZeroFree

theorem comparisonE_shifted_z_margin :
    comparisonE comparisonSigma₁ (19 / 20) comparisonZeta₁ ≤ 7 / 15 - 1 / 2000 := by
  simp only [comparisonE, comparisonA, comparisonB, comparisonH₀, comparisonSigma₁,
    comparisonZeta₁, comparisonDelta]
  norm_num

theorem comparisonE_w_residue_margin :
    comparisonE comparisonSigma₁ 1 (4 / 25) ≤ 7 / 15 - 1 / 2000 := by
  simp only [comparisonE, comparisonA, comparisonB, comparisonH₀, comparisonSigma₁,
    comparisonDelta]
  norm_num

theorem comparisonE_first_dyadic_margin :
    comparisonE comparisonSigma₁ (3 / 1000) (2 / 5) +
      (9 / 100) * (11 / 10) ≤ 7 / 15 - 1 / 1000 := by
  simp only [comparisonE, comparisonA, comparisonB, comparisonH₀, comparisonSigma₁,
    comparisonDelta]
  norm_num

theorem comparisonE_second_dyadic_margin :
    comparisonE comparisonSigma₁ (3 / 1000) (2 / 5) +
      (10001 / 100000) * (3 / 5) ≤ 7 / 15 - 1 / 1000 := by
  simp only [comparisonE, comparisonA, comparisonB, comparisonH₀, comparisonSigma₁,
    comparisonDelta]
  norm_num

theorem comparisonE_left_contour_margin :
    comparisonE (499 / 500) (3 / 1000) (2 / 5) +
      (10001 / 100000) * (11 / 10) = 7 / 15 - 377 / 300000 := by
  simp only [comparisonE, comparisonA, comparisonB, comparisonH₀]
  norm_num

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Comparison.FarDyadSummability
section






namespace DedekindZetaZeroFree
noncomputable section

def comparisonFrequencyKernel {ι : Type*}
    (q : ι → ℝ) (M W : ℂ → ℂ) (E : ι → ℂ → ℂ → ℂ → ℂ)
    (Z : ℝ) (u : ι) (ξ w z : ℂ) : ℂ :=
  comparisonRealPower Z
      ((comparisonA : ℂ) / 2 + ξ - 1 + (comparisonH₀ : ℂ) * z +
        (comparisonB : ℂ) * (w - 1)) *
    Complex.exp ((ξ + z - 1) ^ 2) * M z * W w *
    comparisonRealPower (q u) (-z) * E u ξ w z

def comparisonFrequencyIntegral {ι : Type*}
    (q : ι → ℝ) (M W : ℂ → ℂ) (E : ι → ℂ → ℂ → ℂ → ℂ)
    (C : Finset ι) (Z σξ σw σz : ℝ) : ℂ :=
  comparisonTripleVerticalIntegral σξ σw σz
    (fun ξ w z => ∑ u ∈ C, comparisonFrequencyKernel q M W E Z u ξ w z)

def comparisonFrequencyDyad {ι : Type*} (q : ι → ℝ) (principal : ι)
    (K U : ℝ) (C : Finset ι) : Prop :=
  (∀ u ∈ C, u ≠ principal ∧ U ≤ q u ∧ q u < 2 * U) ∧ (C.card : ℝ) ≤ K * U

def comparisonFarContourInput {ι : Type*}
    (q : ι → ℝ) (principal : ι) (M W : ℂ → ℂ)
    (E : ι → ℂ → ℂ → ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ M {z : ℂ | 0 < z.re} ∧
  Continuous (fun t : ℝ => W ((4 : ℂ) + (t : ℂ) * Complex.I)) ∧
  (∀ N : ℕ, ∃ A : ℝ, 0 < A ∧
    (∀ z : ℂ, z.re ∈ Set.Icc 2 comparisonR₀ →
      ‖M z‖ ≤ A * (1 + |z.im|) ^ (-(N : ℝ))) ∧
    (∀ t : ℝ, ‖W ((4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      A * (1 + |t|) ^ (-(N : ℝ)))) ∧
  (∀ u : ι, u ≠ principal →
    ContinuousOn
      (fun p : ℝ × ℝ × ℂ => E u
        ((4 : ℂ) + (p.1 : ℂ) * Complex.I)
        ((4 : ℂ) + (p.2.1 : ℂ) * Complex.I) p.2.2)
      {p : ℝ × ℝ × ℂ | 2 / 5 < p.2.2.re}) ∧
  (∀ (u : ι) (tξ tw : ℝ), u ≠ principal →
    DifferentiableOn ℂ
      (fun z : ℂ => E u ((4 : ℂ) + (tξ : ℂ) * Complex.I)
        ((4 : ℂ) + (tw : ℂ) * Complex.I) z)
      {z : ℂ | 2 / 5 < z.re}) ∧
  (∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
    ∀ (u : ι) (tξ tw : ℝ) (z : ℂ), u ≠ principal → 1 ≤ q u →
      z.re ∈ Set.Icc 2 comparisonR₀ →
      ‖E u ((4 : ℂ) + (tξ : ℂ) * Complex.I)
        ((4 : ℂ) + (tw : ℂ) * Complex.I) z‖ ≤ A * (q u) ^ ε)

private lemma comparisonRealPower_norm (Z : ℝ) (hZ : 0 < Z) (s : ℂ) :
    ‖comparisonRealPower Z s‖ = Z ^ s.re := by
  rw [comparisonRealPower, Complex.norm_exp]
  have : (s * (Real.log Z : ℂ)).re = s.re * Real.log Z := by simp [Complex.mul_re]
  rw [this, Real.rpow_def_of_pos hZ, mul_comm]

private lemma kernel_norm_line_le
    {ι : Type*} (q : ι → ℝ) (M W : ℂ → ℂ) (E : ι → ℂ → ℂ → ℂ → ℂ)
    (Z σ : ℝ) (hZ : 1 ≤ Z) (u : ι) (hq : 1 ≤ q u)
    (p : ℝ × ℝ × ℝ)
    (A₂ : ℝ) (hA₂ : 0 ≤ A₂)
    (hM₂ : ‖M ((σ:ℂ)+(p.2.2:ℂ)*Complex.I)‖ ≤ A₂ * (1 + |p.2.2|) ^ (-2:ℝ))
    (hW₂ : ‖W ((4:ℂ) + (p.2.1:ℂ)*Complex.I)‖ ≤ A₂ * (1 + |p.2.1|) ^ (-2:ℝ))
    (Aε : ℝ) (hAε : 0 ≤ Aε) (ε : ℝ)
    (hEε : ‖E u ((4:ℂ) + (p.1:ℂ)*Complex.I) ((4:ℂ)+(p.2.1:ℂ)*Complex.I) ((σ:ℂ)+(p.2.2:ℂ)*Complex.I)‖ ≤ Aε * (q u)^ε) :
    ‖comparisonFrequencyKernel q M W E Z u ((4:ℂ) + (p.1:ℂ)*Complex.I) ((4:ℂ)+(p.2.1:ℂ)*Complex.I) ((σ:ℂ)+(p.2.2:ℂ)*Complex.I)‖ ≤
      Z ^ comparisonE 4 4 σ * Real.exp ((3+σ)^2) * A₂ * A₂ * Aε *
        (q u) ^ (-σ) * (q u)^ε *
        (Real.exp (-(p.1 + p.2.2)^2) * (1 + |p.2.2|)^(-2:ℝ) * (1 + |p.2.1|)^(-2:ℝ)) := by
  have hZpos : 0 < Z := by linarith
  have hqpos : 0 < q u := by linarith
  set ξ : ℂ := (4:ℂ) + (p.1:ℂ)*Complex.I with hξ
  set w : ℂ := (4:ℂ) + (p.2.1:ℂ)*Complex.I with hw
  set z : ℂ := (σ:ℂ) + (p.2.2:ℂ)*Complex.I with hz
  have h1 : ‖comparisonRealPower Z (comparisonA/2 + ξ - 1 + comparisonH₀*z + comparisonB*(w-1))‖
      ≤ Z ^ comparisonE 4 4 σ := by
    rw [comparisonRealPower_norm Z hZpos]
    have hre : (comparisonA/2 + ξ - 1 + comparisonH₀*z + comparisonB*(w-1)).re
        = comparisonE 4 4 σ := by
      simp only [hξ, hw, hz]
      simp [comparisonE, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im, Complex.I_re, Complex.I_im]
    rw [hre]
  have h2 : ‖Complex.exp ((ξ + z - 1)^2)‖
      ≤ Real.exp ((3+σ)^2) * Real.exp (-(p.1 + p.2.2)^2) := by
    rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
    have hre : ((ξ + z - 1)^2).re = (3+σ)^2 - (p.1 + p.2.2)^2 := by
      have hξz : ξ + z - 1 = ((3+σ : ℝ) : ℂ) + ((p.1+p.2.2 : ℝ):ℂ)*Complex.I := by
        simp only [hξ, hw, hz]; push_cast; ring
      rw [hξz]
      simp [pow_two, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im]
    rw [hre]; linarith
  have h3 : ‖M z‖ ≤ A₂ * (1 + |p.2.2|) ^ (-2:ℝ) := by
    simpa only [← hz] using hM₂
  have h4 : ‖W w‖ ≤ A₂ * (1 + |p.2.1|) ^ (-2:ℝ) := by
    simpa only [← hw] using hW₂
  have h5 : ‖comparisonRealPower (q u) (-z)‖ ≤ (q u) ^ (-σ) := by
    rw [comparisonRealPower_norm (q u) hqpos]
    have : (-z).re = -σ := by simp [hz]
    rw [this]
  have h6 : ‖E u ξ w z‖ ≤ Aε * (q u)^ε := by
    simpa only [← hξ, ← hw, ← hz] using hEε
  rw [comparisonFrequencyKernel]
  simp only [norm_mul]
  refine (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _)
    (by positivity)) h3 (norm_nonneg _) (by positivity)) h4 (norm_nonneg _) (by positivity)) h5
    (norm_nonneg _) (by positivity)) h6 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  ring

open MeasureTheory

private lemma kernel_line_continuous {ι : Type*}
    (q : ι → ℝ) (principal : ι) (M W : ℂ → ℂ)
    (E : ι → ℂ → ℂ → ℂ → ℂ)
    (ha : comparisonFarContourInput q principal M W E)
    (Z : ℝ) (u : ι) (hu : u ≠ principal) (σ : ℝ) (hσ : 2 ≤ σ) :
    Continuous (fun p : ℝ × ℝ × ℝ => comparisonFrequencyKernel q M W E Z u
      ((4:ℂ)+p.1*Complex.I) ((4:ℂ)+p.2.1*Complex.I) ((σ:ℂ)+p.2.2*Complex.I)) := by
  have hM : Continuous (fun p : ℝ × ℝ × ℝ => M ((σ:ℂ)+p.2.2*Complex.I)) :=
    ha.1.continuousOn.comp_continuous (by fun_prop) (by intro p; simp; linarith)
  have hW : Continuous (fun p : ℝ × ℝ × ℝ => W ((4:ℂ)+p.2.1*Complex.I)) :=
    ha.2.1.comp (by fun_prop)
  have hE : Continuous (fun p : ℝ × ℝ × ℝ => E u
      ((4:ℂ)+p.1*Complex.I) ((4:ℂ)+p.2.1*Complex.I) ((σ:ℂ)+p.2.2*Complex.I)) :=
    (ha.2.2.2.1 u hu).comp_continuous
      (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, (σ:ℂ)+p.2.2*Complex.I))
      (by fun_prop) (by intro p; simp; linarith)
  unfold comparisonFrequencyKernel comparisonRealPower
  apply Continuous.mul _ hE
  apply Continuous.mul _ (by fun_prop)
  apply Continuous.mul _ hW
  apply Continuous.mul _ hM
  fun_prop

private lemma kernel_holomorphic {ι : Type*}
    (q : ι → ℝ) (principal : ι) (M W : ℂ → ℂ)
    (E : ι → ℂ → ℂ → ℂ → ℂ)
    (ha : comparisonFarContourInput q principal M W E)
    (Z : ℝ) (u : ι) (hu : u ≠ principal) (tξ tw : ℝ) :
    DifferentiableOn ℂ (fun z => comparisonFrequencyKernel q M W E Z u
      ((4:ℂ)+tξ*Complex.I) ((4:ℂ)+tw*Complex.I) z) {z : ℂ | 2/5 < z.re} := by
  have hM := ha.1.mono (show {z : ℂ | 2/5 < z.re} ⊆ {z : ℂ | 0 < z.re} by
    intro z hz; dsimp at *; linarith)
  have hE := ha.2.2.2.2.1 u tξ tw hu
  unfold comparisonFrequencyKernel comparisonRealPower
  fun_prop

private lemma strip_amplitude_le (Z Q σ ε : ℝ) (hZ : 1 ≤ Z) (hQ : 1 ≤ Q)
    (hσ : σ ∈ Set.Icc 2 comparisonR₀) :
    Z ^ comparisonE 4 4 σ * Real.exp ((3+σ)^2) * Q^(-σ) * Q^ε ≤
      Z ^ comparisonE 4 4 comparisonR₀ * Real.exp ((3+comparisonR₀)^2) * Q^ε := by
  have h1 : Z ^ comparisonE 4 4 σ ≤ Z ^ comparisonE 4 4 comparisonR₀ :=
    Real.rpow_le_rpow_of_exponent_le hZ (by dsimp [comparisonE, comparisonH₀]; linarith [hσ.2])
  have h2 : Real.exp ((3+σ)^2) ≤ Real.exp ((3+comparisonR₀)^2) :=
    Real.exp_le_exp.mpr (by dsimp [comparisonR₀] at *; nlinarith [hσ.1,hσ.2])
  have h3 : Q^(-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hQ (by linarith [hσ.1])
  calc
    _ ≤ (Z ^ comparisonE 4 4 comparisonR₀ * Real.exp ((3+comparisonR₀)^2)) * 1 * Q^ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
        h3 (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

private lemma kernel_uniform_line_bound {ι : Type*}
    (q : ι → ℝ) (principal : ι) (M W : ℂ → ℂ)
    (E : ι → ℂ → ℂ → ℂ → ℂ)
    (ha : comparisonFarContourInput q principal M W E)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (Z : ℝ) (u : ι) (σ : ℝ) (p : ℝ × ℝ × ℝ),
      1 ≤ Z → u ≠ principal → 1 ≤ q u → σ ∈ Set.Icc 2 comparisonR₀ →
      ‖comparisonFrequencyKernel q M W E Z u
        ((4:ℂ)+p.1*Complex.I) ((4:ℂ)+p.2.1*Complex.I) ((σ:ℂ)+p.2.2*Complex.I)‖ ≤
      B * Z ^ comparisonE 4 4 comparisonR₀ * (q u)^ε *
        comparisonHeightEnvelope 2 p.1 p.2.1 p.2.2 := by
  obtain ⟨A₂, hA₂, hM, hW⟩ := ha.2.2.1 2
  obtain ⟨Aε, hAε, hE⟩ := ha.2.2.2.2.2 ε hε
  refine ⟨Real.exp ((3+comparisonR₀)^2)*A₂*A₂*Aε, by positivity, ?_⟩
  intro Z u σ p hZ hu hq hσ
  have hk := kernel_norm_line_le q M W E Z σ hZ u hq p A₂ hA₂.le
    (by simpa using hM ((σ:ℂ)+p.2.2*Complex.I) (by simpa using hσ))
    (by simpa using hW p.2.1) Aε hAε.le ε
    (hE u p.1 p.2.1 ((σ:ℂ)+p.2.2*Complex.I) hu hq (by simpa using hσ))
  have hamp := strip_amplitude_le Z (q u) σ ε hZ hq hσ
  have hm := mul_le_mul_of_nonneg_right hamp
    (show 0 ≤ A₂*A₂*Aε*comparisonHeightEnvelope 2 p.1 p.2.1 p.2.2 by
      unfold comparisonHeightEnvelope; positivity)
  exact hk.trans (by unfold comparisonHeightEnvelope at hm ⊢; nlinarith [hm])

private lemma kernel_line_integrable {ι : Type*}
    (q : ι → ℝ) (principal : ι) (M W : ℂ → ℂ)
    (E : ι → ℂ → ℂ → ℂ → ℂ)
    (ha : comparisonFarContourInput q principal M W E)
    (Z : ℝ) (hZ : 1 ≤ Z) (u : ι) (hu : u ≠ principal) (hq : 1 ≤ q u)
    (σ : ℝ) (hσ : σ ∈ Set.Icc 2 comparisonR₀) :
    Integrable (fun p : ℝ × ℝ × ℝ => comparisonFrequencyKernel q M W E Z u
      ((4:ℂ)+p.1*Complex.I) ((4:ℂ)+p.2.1*Complex.I) ((σ:ℂ)+p.2.2*Complex.I)) := by
  obtain ⟨B, hB, hb⟩ := kernel_uniform_line_bound q principal M W E ha 1 (by norm_num)
  have he : Integrable (fun p : ℝ × ℝ × ℝ => comparisonHeightEnvelope 2 p.1 p.2.1 p.2.2) := by
    simpa using comparisonHeightEnvelope_integrable 0 (by norm_num)
  exact (he.const_mul (B * Z ^ comparisonE 4 4 comparisonR₀ * (q u)^ (1:ℝ))).mono'
    (kernel_line_continuous q principal M W E ha Z u hu σ hσ.1).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => hb Z u σ p hZ hu hq hσ))

private lemma kernel_vertical_eq {ι : Type*}
    (q : ι → ℝ) (principal : ι) (M W : ℂ → ℂ)
    (E : ι → ℂ → ℂ → ℂ → ℂ)
    (ha : comparisonFarContourInput q principal M W E)
    (Z : ℝ) (hZ : 1 ≤ Z) (u : ι) (hu : u ≠ principal) (hq : 1 ≤ q u)
    (tξ tw : ℝ) :
    (∫ t : ℝ, comparisonFrequencyKernel q M W E Z u
      ((4:ℂ)+tξ*Complex.I) ((4:ℂ)+tw*Complex.I) ((2:ℂ)+t*Complex.I)) =
    ∫ t : ℝ, comparisonFrequencyKernel q M W E Z u
      ((4:ℂ)+tξ*Complex.I) ((4:ℂ)+tw*Complex.I) ((comparisonR₀:ℂ)+t*Complex.I) := by
  obtain ⟨B, hB, hb⟩ := kernel_uniform_line_bound q principal M W E ha 1 (by norm_num)
  apply verticalIntegral_eq_of_strip_decay 2 comparisonR₀
    (B * Z ^ comparisonE 4 4 comparisonR₀ * (q u)^(1:ℝ) * (1+|tw|)^(-2:ℝ))
    _ {z : ℂ | 2/5 < z.re} (by norm_num [comparisonR₀]) (by positivity)
    (isOpen_lt continuous_const Complex.continuous_re)
    (by intro z hz; dsimp [comparisonClosedStrip] at hz ⊢; linarith [hz.1])
    (kernel_holomorphic q principal M W E ha Z u hu tξ tw)
  intro z hz
  have hσ : z.re ∈ Set.Icc 2 comparisonR₀ := hz
  have hh := hb Z u z.re (tξ,tw,z.im) hZ hu hq hσ
  have hz' : (z.re:ℂ)+z.im*Complex.I = z := Complex.re_add_im z
  simp only [hz'] at hh
  have hg : Real.exp (-(tξ+z.im)^2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (tξ+z.im)])
  unfold comparisonHeightEnvelope at hh
  calc
    _ ≤ _ := hh
    _ ≤ B * Z ^ comparisonE 4 4 comparisonR₀ * (q u)^(1:ℝ) *
        ((1+|z.im|)^(-2:ℝ) * (1+|tw|)^(-2:ℝ)) := by
      gcongr
      exact mul_le_of_le_one_left (by positivity) hg
    _ = _ := by ring

private lemma kernel_triple_eq {ι : Type*}
    (q : ι → ℝ) (principal : ι) (M W : ℂ → ℂ)
    (E : ι → ℂ → ℂ → ℂ → ℂ)
    (ha : comparisonFarContourInput q principal M W E)
    (Z : ℝ) (hZ : 1 ≤ Z) (u : ι) (hu : u ≠ principal) (hq : 1 ≤ q u) :
    comparisonTripleVerticalIntegral 4 4 2 (comparisonFrequencyKernel q M W E Z u) =
    comparisonTripleVerticalIntegral 4 4 comparisonR₀ (comparisonFrequencyKernel q M W E Z u) := by
  let f := fun (σ : ℝ) (p : ℝ × ℝ × ℝ) => comparisonFrequencyKernel q M W E Z u
    ((4:ℂ)+p.1*Complex.I) ((4:ℂ)+p.2.1*Complex.I) ((σ:ℂ)+p.2.2*Complex.I)
  have h2 : Integrable (f 2) := kernel_line_integrable q principal M W E ha Z hZ u hu hq 2
    (by norm_num [comparisonR₀])
  have hr : Integrable (f comparisonR₀) := kernel_line_integrable q principal M W E ha Z hZ u hu hq comparisonR₀
    (by norm_num [comparisonR₀])
  unfold comparisonTripleVerticalIntegral
  congr 1
  change (∫ p, f 2 p) = ∫ p, f comparisonR₀ p
  rw [Measure.volume_eq_prod] at h2 hr ⊢
  rw [integral_prod _ h2, integral_prod _ hr]
  apply integral_congr_ae
  filter_upwards [h2.prod_right_ae, hr.prod_right_ae] with t h2t hrt
  rw [Measure.volume_eq_prod] at h2t hrt ⊢
  rw [integral_prod _ h2t, integral_prod _ hrt]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun tw => kernel_vertical_eq q principal M W E ha Z hZ u hu hq t tw)

private lemma finite_triple_eq {ι : Type*}
    (q : ι → ℝ) (principal : ι) (M W : ℂ → ℂ)
    (E : ι → ℂ → ℂ → ℂ → ℂ)
    (ha : comparisonFarContourInput q principal M W E)
    (Z : ℝ) (hZ : 1 ≤ Z) (C : Finset ι)
    (hC : ∀ u ∈ C, u ≠ principal ∧ 1 ≤ q u) :
    comparisonFrequencyIntegral q M W E C Z 4 4 2 =
    comparisonFrequencyIntegral q M W E C Z 4 4 comparisonR₀ := by
  classical
  unfold comparisonFrequencyIntegral comparisonTripleVerticalIntegral
  rw [integral_finsetSum, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro u hu
    have hh := kernel_triple_eq q principal M W E ha Z hZ u (hC u hu).1 (hC u hu).2
    unfold comparisonTripleVerticalIntegral at hh
    exact mul_left_cancel₀ (by simp [Real.pi_ne_zero]) hh
  · intro u hu
    exact kernel_line_integrable q principal M W E ha Z hZ u (hC u hu).1 (hC u hu).2 comparisonR₀
      (by norm_num [comparisonR₀])
  · intro u hu
    exact kernel_line_integrable q principal M W E ha Z hZ u (hC u hu).1 (hC u hu).2 2
      (by norm_num [comparisonR₀])

private lemma kernel_far_bound {ι : Type*}
    (q : ι → ℝ) (principal : ι) (M W : ℂ → ℂ)
    (E : ι → ℂ → ℂ → ℂ → ℂ)
    (ha : comparisonFarContourInput q principal M W E)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (Z U : ℝ) (u : ι) (p : ℝ × ℝ × ℝ),
      1 ≤ Z → 1 ≤ U → u ≠ principal → U ≤ q u → q u < 2*U →
      ‖comparisonFrequencyKernel q M W E Z u
        ((4:ℂ)+p.1*Complex.I) ((4:ℂ)+p.2.1*Complex.I) ((comparisonR₀:ℂ)+p.2.2*Complex.I)‖ ≤
      B * Z ^ comparisonE 4 4 comparisonR₀ * U^(-comparisonR₀+ε) *
        comparisonHeightEnvelope 2 p.1 p.2.1 p.2.2 := by
  obtain ⟨A₂, hA₂, hM, hW⟩ := ha.2.2.1 2
  obtain ⟨Aε, hAε, hE⟩ := ha.2.2.2.2.2 ε hε
  refine ⟨Real.exp ((3+comparisonR₀)^2)*A₂*A₂*Aε*2^ε, by positivity, ?_⟩
  intro Z U u p hZ hU hu hqu hqu2
  have hq : 1 ≤ q u := hU.trans hqu
  have hUp : 0 < U := by linarith
  have hk := kernel_norm_line_le q M W E Z comparisonR₀ hZ u hq p A₂ hA₂.le
    (by simpa using hM ((comparisonR₀:ℂ)+p.2.2*Complex.I) (by norm_num [comparisonR₀]))
    (by simpa using hW p.2.1) Aε hAε.le ε
    (hE u p.1 p.2.1 ((comparisonR₀:ℂ)+p.2.2*Complex.I) hu hq (by norm_num [comparisonR₀]))
  have h1 : (q u)^(-comparisonR₀) ≤ U^(-comparisonR₀) :=
    Real.rpow_le_rpow_of_nonpos hUp hqu (by norm_num [comparisonR₀])
  have h2 : (q u)^ε ≤ 2^ε * U^ε := by
    rw [← Real.mul_rpow (by norm_num) hUp.le]
    exact Real.rpow_le_rpow (by linarith) hqu2.le hε.le
  have h3 : (q u)^(-comparisonR₀) * (q u)^ε ≤ 2^ε * U^(-comparisonR₀+ε) := by
    calc
      _ ≤ U^(-comparisonR₀) * (2^ε*U^ε) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by rw [Real.rpow_add hUp]; ring
  have hm := mul_le_mul_of_nonneg_left h3
    (show 0 ≤ Z ^ comparisonE 4 4 comparisonR₀ * Real.exp ((3+comparisonR₀)^2)*A₂*A₂*Aε *
      comparisonHeightEnvelope 2 p.1 p.2.1 p.2.2 by unfold comparisonHeightEnvelope; positivity)
  exact hk.trans (by unfold comparisonHeightEnvelope at hm ⊢; nlinarith [hm])

theorem comparison_far_dyad {ι : Type*}
    (q : ι → ℝ) (principal : ι) (M W : ℂ → ℂ)
    (E : ι → ℂ → ℂ → ℂ → ℂ)
    (hAnalytic : comparisonFarContourInput q principal M W E)
    (K : ℝ) (hK : 0 < K) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
      ∀ (Z U : ℝ) (C : Finset ι), 1 ≤ Z → 1 ≤ U →
        comparisonFrequencyDyad q principal K U C →
        comparisonFrequencyIntegral q M W E C Z 4 4 2 =
          comparisonFrequencyIntegral q M W E C Z 4 4 comparisonR₀ ∧
        ‖comparisonFrequencyIntegral q M W E C Z 4 4 2‖ ≤
          A * Z ^ (3849 / 1000 + comparisonR₀ / 10) *
            U ^ (1 - comparisonR₀ + ε) := by
  intro ε hε
  obtain ⟨B, hB, hb⟩ := kernel_far_bound q principal M W E hAnalytic ε hε
  let H := fun p : ℝ × ℝ × ℝ => comparisonHeightEnvelope 2 p.1 p.2.1 p.2.2
  have hH : Integrable H := by simpa [H] using comparisonHeightEnvelope_integrable 0 (by norm_num)
  let L : ℝ := ‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖
  let T : ℝ := 1 + |∫ p : ℝ × ℝ × ℝ, H p|
  have hL : 0 < L := by
    dsimp [L]
    apply norm_pos_iff.mpr
    exact pow_ne_zero _ (inv_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨L * B * K * T, by positivity, ?_⟩
  intro Z U C hZ hU hC
  have hqu : ∀ u ∈ C, u ≠ principal ∧ 1 ≤ q u := by
    intro u hu
    exact ⟨(hC.1 u hu).1, hU.trans (hC.1 u hu).2.1⟩
  have heq := finite_triple_eq q principal M W E hAnalytic Z hZ C hqu
  refine ⟨heq, ?_⟩
  rw [heq]
  classical
  have hsum (p : ℝ × ℝ × ℝ) :
      ‖∑ u ∈ C, comparisonFrequencyKernel q M W E Z u
        ((4:ℂ)+p.1*Complex.I) ((4:ℂ)+p.2.1*Complex.I) ((comparisonR₀:ℂ)+p.2.2*Complex.I)‖ ≤
      (C.card:ℝ) * (B * Z ^ comparisonE 4 4 comparisonR₀ * U^(-comparisonR₀+ε) * H p) := by
    calc
      _ ≤ ∑ u ∈ C, ‖comparisonFrequencyKernel q M W E Z u
        ((4:ℂ)+p.1*Complex.I) ((4:ℂ)+p.2.1*Complex.I) ((comparisonR₀:ℂ)+p.2.2*Complex.I)‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ C, B * Z ^ comparisonE 4 4 comparisonR₀ * U^(-comparisonR₀+ε) * H p :=
        Finset.sum_le_sum (fun u hu => hb Z U u p hZ hU (hC.1 u hu).1 (hC.1 u hu).2.1 (hC.1 u hu).2.2)
      _ = _ := by simp
  have hmaj := norm_integral_le_of_norm_le
    (hH.const_mul ((C.card:ℝ) * (B * Z ^ comparisonE 4 4 comparisonR₀ * U^(-comparisonR₀+ε))))
    (Filter.Eventually.of_forall (fun p => by simpa only [mul_assoc] using hsum p))
  rw [integral_const_mul] at hmaj
  have hi : (∫ p, H p) ≤ T := by dsimp [T]; linarith [le_abs_self (∫ p, H p)]
  have hexp : comparisonE 4 4 comparisonR₀ = 3849/1000+comparisonR₀/10 := by
    norm_num [comparisonE,comparisonA,comparisonB,comparisonH₀]; ring
  unfold comparisonFrequencyIntegral comparisonTripleVerticalIntegral
  rw [norm_mul]
  change L * ‖∫ p : ℝ × ℝ × ℝ, _‖ ≤ _
  calc
    _ ≤ L * ((C.card:ℝ) * (B * Z ^ comparisonE 4 4 comparisonR₀ * U^(-comparisonR₀+ε)) * ∫ p, H p) :=
      mul_le_mul_of_nonneg_left hmaj hL.le
    _ ≤ L * ((C.card:ℝ) * (B * Z ^ comparisonE 4 4 comparisonR₀ * U^(-comparisonR₀+ε)) * T) := by
      gcongr
    _ ≤ L * ((K*U) * (B * Z ^ comparisonE 4 4 comparisonR₀ * U^(-comparisonR₀+ε)) * T) := by
      gcongr
      exact hC.2
    _ = (L * B * K * T) * Z ^ (3849/1000+comparisonR₀/10) * U^(1-comparisonR₀+ε) := by
      rw [hexp]
      have hUp : 0 < U := by linarith
      have hp : U^(1-comparisonR₀+ε) = U * U^(-comparisonR₀+ε) := by
        rw [show (1-comparisonR₀+ε) = 1+(-comparisonR₀+ε) by ring, Real.rpow_add hUp, Real.rpow_one]
      rw [hp]
      ring

private lemma geometric_cutoff_bound (T b D : ℝ) (hT : 0 < T) (hb : b < 0)
    (hD : 0 ≤ D) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hle : ∀ j, f j ≤ if T < (2 : ℝ)^j then D * ((2 : ℝ)^j)^b else 0) :
    Summable f ∧ (∑' j, f j) ≤ D * T^b * (1 - (2 : ℝ)^b)⁻¹ := by
  have hr0 : 0 ≤ (2 : ℝ)^b := by positivity
  have hr1 : (2 : ℝ)^b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hb
  have hex : ∃ n : ℕ, T < (2 : ℝ)^n :=
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).eventually
      (Filter.eventually_gt_atTop T)).exists
  let N := Nat.find hex
  have hN : T < (2 : ℝ)^N := Nat.find_spec hex
  have hprefix : ∀ j < N, f j = 0 := by
    intro j hj
    have hnot : ¬ T < (2 : ℝ)^j := Nat.find_min hex hj
    exact le_antisymm (by simpa [hnot] using hle j) (hf j)
  have htail : ∀ j, f (j + N) ≤ (D * T^b) * ((2 : ℝ)^b)^j := by
    intro j
    have heq : ((2 : ℝ)^(j + N))^b = ((2 : ℝ)^N)^b * ((2 : ℝ)^b)^j := by
      rw [pow_add, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast_mul (by norm_num) j b, mul_comm (j : ℝ) b,
        Real.rpow_mul_natCast (by norm_num)]
      ring
    calc
      f (j + N) ≤ D * ((2 : ℝ)^(j + N))^b := by
        by_cases h : T < (2 : ℝ)^(j+N)
        · simpa [h] using hle (j+N)
        · exact (show f (j+N) ≤ 0 by simpa [h] using hle (j+N)).trans (by positivity)
      _ = D * (((2 : ℝ)^N)^b * ((2 : ℝ)^b)^j) := by rw [heq]
      _ ≤ D * (T^b * ((2 : ℝ)^b)^j) := by
        apply mul_le_mul_of_nonneg_left _ hD
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hT hN.le hb.le) (by positivity)
      _ = (D * T^b) * ((2 : ℝ)^b)^j := by ring
  have hg := (summable_geometric_of_lt_one hr0 hr1).mul_left (D * T^b)
  have hs : Summable (fun j => f (j+N)) := Summable.of_nonneg_of_le (fun j => hf _) htail hg
  have hsall : Summable f := (summable_nat_add_iff N).mp hs
  refine ⟨hsall, ?_⟩
  have heq : (∑' j, f j) = ∑' j, f (j+N) := by
    have h := hsall.sum_add_tsum_nat_add N
    have hz : ∑ j ∈ Finset.range N, f j = 0 := Finset.sum_eq_zero (fun j hj => hprefix j (Finset.mem_range.mp hj))
    simpa [hz] using h.symm
  rw [heq]
  calc
    (∑' j, f (j+N)) ≤ ∑' j, (D*T^b) * ((2 : ℝ)^b)^j := hs.tsum_le_tsum htail hg
    _ = D*T^b*(1-(2 : ℝ)^b)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

theorem comparison_far_dyad_sum {ι : Type*}
    (q : ι → ℝ) (principal : ι) (M W : ℂ → ℂ)
    (E : ι → ℂ → ℂ → ℂ → ℂ)
    (hAnalytic : comparisonFarContourInput q principal M W E)
    (K : ℝ) (hK : 0 < K) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
      ∀ (Z : ℝ) (C : ℕ → Finset ι), 1 ≤ Z →
        (∀ j : ℕ, comparisonFrequencyDyad q principal K ((2 : ℝ) ^ j) (C j)) →
        let terms := fun j : ℕ =>
          if Z ^ (10001 / 100000 : ℝ) < (2 : ℝ) ^ j then
            ‖comparisonFrequencyIntegral q M W E (C j) Z 4 4 2‖ else 0
        Summable terms ∧
          (∑' j : ℕ, terms j) ≤
            A * Z ^ (44901 / 100000 + (10001 / 100000) * ε) := by
  intro ε hε
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  let b := 1 - comparisonR₀ + δ
  have hb : b < 0 := by dsimp [b, comparisonR₀]; linarith
  have hr : (2 : ℝ)^b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hb
  obtain ⟨B, hB, hbound⟩ := comparison_far_dyad q principal M W E hAnalytic K hK δ hδ
  refine ⟨B * (1 - (2 : ℝ)^b)⁻¹, by positivity, ?_⟩
  intro Z C hZ hC
  dsimp only
  have hZpos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  have ht := geometric_cutoff_bound (Z ^ (10001 / 100000 : ℝ)) b
    (B * Z ^ (3849 / 1000 + comparisonR₀ / 10)) (by positivity) hb (by positivity)
    (fun j => if Z ^ (10001 / 100000 : ℝ) < (2 : ℝ)^j then
      ‖comparisonFrequencyIntegral q M W E (C j) Z 4 4 2‖ else 0)
    (fun j => by split_ifs <;> positivity) ?_
  · refine ⟨ht.1, ht.2.trans ?_⟩
    have hexp : (3849 / 1000 + comparisonR₀ / 10) +
        (10001 / 100000) * b = 44901 / 100000 + (10001 / 100000) * δ := by
      dsimp [b, comparisonR₀]; ring
    calc
      B * Z ^ (3849 / 1000 + comparisonR₀ / 10) *
          (Z ^ (10001 / 100000 : ℝ)) ^ b * (1 - (2 : ℝ)^b)⁻¹ =
          (B * (1 - (2 : ℝ)^b)⁻¹) * Z ^ (44901 / 100000 + (10001 / 100000) * δ) := by
        rw [← Real.rpow_mul hZpos.le, ← hexp,
          Real.rpow_add hZpos (3849 / 1000 + comparisonR₀ / 10)
            ((10001 / 100000) * b)]
        ring
      _ ≤ (B * (1 - (2 : ℝ)^b)⁻¹) * Z ^ (44901 / 100000 + (10001 / 100000) * ε) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hZ (by nlinarith)
  · intro j
    split_ifs with hj
    · exact (hbound Z ((2 : ℝ)^j) (C j) hZ
        (one_le_pow₀ (by norm_num)) (hC j)).2
    · rfl

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.GcdReduction.CoreCoefficientEstimate
section









noncomputable section
namespace DedekindZetaZeroFree.LargeSieve.Sieve.GcdReduction
open scoped NumberField Classical

theorem core_coefficient_estimate
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (hc : c ≠ ⊥)
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (hGood : CoreGood Q)
    (W : ℝ → ℝ) (hW : SieveWeight W)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ M N K H : ℝ, 1 ≤ M → 1 ≤ N → 0 < K → 1 ≤ H → H < N →
        ∀ lam : Ideal (𝓞 F) → ℂ,
          Q2 F c Q W M N K lam ≤
            (C * Real.rpow (M * N) δ *
              (B2env F c Q W M (N / H) K + M +
                ∑ d ∈ (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F H).filter (fun d => d ≠ ⊥),
                  B3 F c Q W M N K d)) * energy F c N lam := by
  letI : Finite Q.G := Q.instFinite
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  let ε := δ / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨A, hA, ha⟩ := DedekindZetaZeroFree.LargeSieve.bilinear_gcd_tail F c Q W hW c hc (dvd_refl c)
    (CoreCoefficient.gcdPairTransport hGood hc) ε hε
  obtain ⟨D, hD, hd⟩ := CoreCoefficient.divisor_incidence_sum F ε hε
  obtain ⟨U, hU, hu⟩ := CoreCoefficient.envelope_comparison F c Q W hW
  let J : ℝ := 1 + A * D * (1 + U)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨(Fintype.card Q.G : ℝ) ^ 2 * J, by positivity, ?_⟩
  intro M N K H hM hN hK hH hHN lam
  have hM0 : 0 ≤ M := by linarith
  have hRε : 0 ≤ Real.rpow N ε := Real.rpow_nonneg (by linarith) ε
  have hNpos : 0 < N := by linarith
  have hHpos : 0 < H := by linarith
  have hY : 1 ≤ N / H := (le_div_iff₀ hHpos).mpr (by simpa using hHN.le)
  let pool := (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F (2 * N)).filter (fun d => d ≠ ⊥)
  let small := pool.filter (fun d => (Ideal.absNorm d : ℝ) ≤ H)
  let large := pool.filter (fun d => ¬ (Ideal.absNorm d : ℝ) ≤ H)
  let S : ℝ := ∑ d ∈ (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F H).filter (fun d => d ≠ ⊥),
    B3 F c Q W M N K d
  let B := B2env F c Q W M (N / H) K
  let E := energy F c N lam
  have hS : 0 ≤ S := Finset.sum_nonneg fun d _ => B3_nonneg Q W M N K d
  have hB : 0 ≤ B := by
    dsimp [B]; unfold B2env
    exact Real.sSup_nonneg' ⟨0, Or.inl (Or.inl rfl), le_rfl⟩
  have hE : 0 ≤ E := by dsimp [E, energy]; positivity
  have hp : ∀ b1 ∈ paperShell F c N, ∀ b2 ∈ paperShell F c N, b1 ⊔ b2 ∈ pool := by
    intro b1 hb1 b2 hb2
    have hb := (mem_paperShell F c N b1).mp hb1
    have hb0 : b1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using hb.1.ne_zero
    have hp0 : b1 ⊔ b2 ≠ ⊥ := fun h => hb0 (le_bot_iff.mp (h ▸ le_sup_left))
    have hn : Ideal.absNorm (b1 ⊔ b2) ≤ Ideal.absNorm b1 :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hb0))
        (Ideal.absNorm_dvd_absNorm_of_le le_sup_left)
    exact Finset.mem_filter.mpr ⟨DedekindZetaZeroFree.LargeSieve.mem_boundedNormIdeals.mpr
      ((Nat.cast_le.mpr hn).trans hb.2.2.2), hp0⟩
  let lam' : Ideal (𝓞 F) → ℂ := fun b => if b ∈ paperShell F c N then lam b else 0
  have hlam : ∀ b ∈ paperShell F c N, lam' b = lam b := by
    intro b hb; exact if_pos hb
  have henergy : energy F c N lam' = E := by
    unfold energy; exact Finset.sum_congr rfl fun b hb => by rw [hlam b hb]
  have htailenergy : ∀ d, gcdTailEnergy F c N d lam' = gcdTailEnergy F c N d lam := by
    intro d; unfold gcdTailEnergy
    exact Finset.sum_congr rfl fun b hb => by rw [hlam b hb]
  have hblock : ∀ d g, T3 F c Q W M N K d g lam' = T3 F c Q W M N K d g lam := by
    intro d g; unfold T3
    exact Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun b' hb' => by
      rw [hlam b hb, hlam b' hb']
  have hlarge : ∀ d ∈ large, ∀ g,
      ‖T3 F c Q W M N K d g lam‖ ≤
        A * Real.rpow N ε * (B + U * M) * gcdTailEnergy F c N d lam := by
    intro d hdlarge g
    obtain ⟨hdpool, hdH⟩ := Finset.mem_filter.mp hdlarge
    obtain ⟨hdnorm, hd0⟩ := Finset.mem_filter.mp hdpool
    have hdreal : 0 < (Ideal.absNorm d : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hd0)
    have hX : 0 < N / (Ideal.absNorm d : ℝ) := div_pos hNpos hdreal
    have hXY : N / (Ideal.absNorm d : ℝ) ≤ N / H :=
      div_le_div_of_nonneg_left hNpos.le hHpos (le_of_not_ge hdH)
    have hcomp := hu M (N / (Ideal.absNorm d : ℝ)) (N / H) K hM hX hY hXY hK
    have ht := ha M N K hM hN hK d hd0 (DedekindZetaZeroFree.LargeSieve.mem_boundedNormIdeals.mp hdnorm)
      lam' (fun b hb => if_neg hb) g (fun _ => 1) (fun _ => 1)
      (fun _ => ⟨zero_le_one, le_rfl⟩) (fun _ => by simp)
    rw [← CoreCoefficient.T3_eq_maskedGcdBlock_core F c hc Q hGood,
      hblock d g, htailenergy d] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcomp (by positivity))
      (Finset.sum_nonneg fun b _ => by split_ifs <;> positivity))
  have hsmall : ∀ g, (∑ d ∈ small, ‖T3 F c Q W M N K d g lam‖) ≤ S * E := by
    intro g
    calc _ ≤ ∑ d ∈ small, B3 F c Q W M N K d * E :=
      Finset.sum_le_sum fun d _ => norm_T3_le_B3_mul_energy Q W M N K d g lam
      _ = (∑ d ∈ small, B3 F c Q W M N K d) * E := (Finset.sum_mul ..).symm
      _ ≤ S * E := by
        apply mul_le_mul_of_nonneg_right _ hE
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro d hds
          obtain ⟨hdp, hdH⟩ := Finset.mem_filter.mp hds
          exact Finset.mem_filter.mpr ⟨DedekindZetaZeroFree.LargeSieve.mem_boundedNormIdeals.mpr hdH,
            (Finset.mem_filter.mp hdp).2⟩
        · intro d _ _; exact B3_nonneg Q W M N K d
  have hlargeSum : ∀ g, (∑ d ∈ large, ‖T3 F c Q W M N K d g lam‖) ≤
      A * D * Real.rpow N δ * (B + U * M) * E := by
    intro g
    calc _ ≤ ∑ d ∈ large,
        (A * Real.rpow N ε * (B + U * M)) * gcdTailEnergy F c N d lam :=
          Finset.sum_le_sum fun d hd => hlarge d hd g
      _ = (A * Real.rpow N ε * (B + U * M)) *
          (∑ d ∈ large, gcdTailEnergy F c N d lam) := (Finset.mul_sum ..).symm
      _ ≤ (A * Real.rpow N ε * (B + U * M)) * (D * Real.rpow N ε * E) :=
          mul_le_mul_of_nonneg_left (hd c N hN large lam) (by positivity)
      _ = _ := by
        have hr : Real.rpow N ε * Real.rpow N ε = Real.rpow N δ := by
          change N ^ ε * N ^ ε = N ^ δ
          rw [← Real.rpow_add hNpos]; congr 1; dsimp [ε]; ring
        calc _ = A * D * (Real.rpow N ε * Real.rpow N ε) * (B + U * M) * E := by ring
          _ = _ := by rw [hr]
  have hr1 : 1 ≤ Real.rpow N δ := Real.one_le_rpow hN hδ.le
  have hsum : ∀ g, (∑ d ∈ pool, ‖T3 F c Q W M N K d g lam‖) ≤
      J * Real.rpow N δ * (B + M + S) * E := by
    intro g
    have hsplit : (∑ d ∈ pool, ‖T3 F c Q W M N K d g lam‖) =
        (∑ d ∈ small, ‖T3 F c Q W M N K d g lam‖) +
        (∑ d ∈ large, ‖T3 F c Q W M N K d g lam‖) :=
      (Finset.sum_filter_add_sum_filter_not pool _ _).symm
    rw [hsplit]
    have hT : 0 ≤ B + M + S := by positivity
    have hs : S ≤ Real.rpow N δ * (B + M + S) := by
      calc S ≤ B + M + S := by linarith
        _ ≤ Real.rpow N δ * (B + M + S) := le_mul_of_one_le_left hT hr1
    have hb : B + U * M ≤ (1 + U) * (B + M + S) := by
      nlinarith [mul_nonneg hU hB, mul_nonneg hU hS]
    calc (∑ d ∈ small, ‖T3 F c Q W M N K d g lam‖) +
          (∑ d ∈ large, ‖T3 F c Q W M N K d g lam‖)
        ≤ S * E + (A * D * Real.rpow N δ * (B + U * M)) * E :=
          add_le_add (hsmall g) (hlargeSum g)
      _ ≤ (Real.rpow N δ * (B + M + S)) * E +
          (A * D * Real.rpow N δ * ((1 + U) * (B + M + S))) * E := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_right hs hE
            · exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hb (by positivity)) hE
      _ = J * Real.rpow N δ * (B + M + S) * E := by dsimp [J]; ring
  have hsector := CoreCoefficient.sector_gcd_bound F c Q W hW M N K lam pool hp
  calc Q2 F c Q W M N K lam
      ≤ (Fintype.card Q.G : ℝ) * ∑ g, ∑ d ∈ pool, ‖T3 F c Q W M N K d g lam‖ := hsector
    _ ≤ (Fintype.card Q.G : ℝ) * ∑ g, J * Real.rpow N δ * (B + M + S) * E :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hsum g) (Nat.cast_nonneg _)
    _ = (Fintype.card Q.G : ℝ) ^ 2 * J * Real.rpow N δ * (B + M + S) * E := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ _ := by
      have hr : Real.rpow N δ ≤ Real.rpow (M * N) δ :=
        Real.rpow_le_rpow hNpos.le (by nlinarith) hδ.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity)) hE

end DedekindZetaZeroFree.LargeSieve.Sieve.GcdReduction

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.GcdReduction.ShellEnvelopeNonnegativity
section






noncomputable section
namespace DedekindZetaZeroFree.LargeSieve.Sieve.GcdReduction
open scoped NumberField Classical

theorem envelope_nonneg
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (hW : SieveWeight W)
    (M X K : ℝ) (hM : 1 ≤ M) (hX : 1 ≤ X) (hK : 0 < K) :
    0 ≤ B2env F c Q W M X K := by
  unfold B2env
  exact Real.sSup_nonneg' ⟨0, Or.inl (Or.inl rfl), le_rfl⟩

end DedekindZetaZeroFree.LargeSieve.Sieve.GcdReduction

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.OperatorBounds.HomogeneousUnitBallBound
section






noncomputable section
namespace DedekindZetaZeroFree.LargeSieve.Sieve.GcdReduction
open scoped NumberField Classical

theorem unit_ball_lift
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (M N K A : ℝ) (hA : 0 ≤ A)
    (hform : ∀ lam : Ideal (𝓞 F) → ℂ,
      Q2 F c Q W M N K lam ≤ A * energy F c N lam) :
    B2 F c Q W M N K ≤ A := by
  rw [B2]
  apply csSup_le
  · exact ⟨0, Or.inl rfl⟩
  · rintro x (rfl | ⟨lam, hlam, rfl⟩)
    · exact hA
    · calc Q2 F c Q W M N K lam ≤ A * energy F c N lam := hform lam
        _ ≤ A * 1 := mul_le_mul_of_nonneg_left hlam hA
        _ = A := mul_one A

end DedekindZetaZeroFree.LargeSieve.Sieve.GcdReduction

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.ConductorControlledGcdReduction
section








noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

theorem bilinear_gcd_reduction_core
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (hc : c ≠ ⊥)
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (hGood : CoreGood Q) (W : ℝ → ℝ) (hW : SieveWeight W)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ M N K H : ℝ, 1 ≤ M → 1 ≤ N → 0 < K → 1 ≤ H → H < N →
        ∃ N' : ℝ, 1 ≤ N' ∧ N' ≤ N / H ∧
          B2 F c Q W M N K ≤
            C * Real.rpow (M * N) δ *
              (B2 F c Q W M N' K + M +
                ∑ d ∈ (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F H).filter (fun d => d ≠ ⊥),
                  B3 F c Q W M N K d) := by

  obtain ⟨C, hC0, hC⟩ :=
    GcdReduction.core_coefficient_estimate F c hc Q hGood W hW δ hδ
  refine ⟨2 * C, by linarith, ?_⟩
  intro M N K H hM hN hK hH hHN
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hMN : 0 ≤ M * N := by nlinarith [hM, hN]
  have hX1 : 1 ≤ N / H := by
    rw [le_div_iff₀ hHpos]
    simpa using le_of_lt hHN

  obtain ⟨N', hN'1, hN'X, hN'le⟩ : ∃ N' : ℝ, 1 ≤ N' ∧ N' ≤ N / H ∧
      B2env F c Q W M (N / H) K ≤ B2 F c Q W M N' K + M := by
    by_cases hle : B2env F c Q W M (N / H) K ≤ M
    · exact ⟨1, le_rfl, hX1, by linarith [B2_nonneg (F := F) (c := c) Q W M 1 K]⟩
    · rw [not_le] at hle
      have hmem0 : (0 : ℝ) ∈ ({0} ∪
          {x : ℝ | ∃ T : ℝ, 1 ≤ T ∧ T ≤ N / H ∧ x = B2 F c Q W M T K} ∪
          {x : ℝ | N / H < 1 ∧ 1 ≤ 2 * (N / H) ∧ x = B2unitColumn F c Q W M K}) :=
        Or.inl (Or.inl rfl)
      have hlt : B2env F c Q W M (N / H) K - M <
          sSup ({0} ∪
            {x : ℝ | ∃ T : ℝ, 1 ≤ T ∧ T ≤ N / H ∧ x = B2 F c Q W M T K} ∪
            {x : ℝ | N / H < 1 ∧ 1 ≤ 2 * (N / H) ∧ x = B2unitColumn F c Q W M K}) := by
        rw [B2env]
        linarith
      obtain ⟨b, hbS, hb⟩ := exists_lt_of_lt_csSup ⟨0, hmem0⟩ hlt
      have hcases : (b = 0 ∨
          (∃ T : ℝ, 1 ≤ T ∧ T ≤ N / H ∧ b = B2 F c Q W M T K)) ∨
          (N / H < 1 ∧ 1 ≤ 2 * (N / H) ∧ b = B2unitColumn F c Q W M K) := by
        simpa only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_setOf_eq] using hbS
      rcases hcases with (hb0 | hb1) | hb2
      · exfalso
        rw [hb0] at hb
        linarith
      · obtain ⟨T, hT1, hTX, rfl⟩ := hb1
        exact ⟨T, hT1, hTX, by linarith⟩
      · exact absurd hb2.1 (not_lt.mpr hX1)
  refine ⟨N', hN'1, hN'X, ?_⟩
  set Sg : ℝ := ∑ d ∈ (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F H).filter (fun d => d ≠ ⊥),
      B3 F c Q W M N K d with hSg
  have hSg0 : 0 ≤ Sg := by
    rw [hSg]
    exact Finset.sum_nonneg fun d _ => B3_nonneg Q W M N K d
  have hE0 : 0 ≤ B2env F c Q W M (N / H) K :=
    GcdReduction.envelope_nonneg F c Q W hW M (N / H) K hM hX1 hK
  have hA0 : 0 ≤ C * Real.rpow (M * N) δ * (B2env F c Q W M (N / H) K + M + Sg) :=
    mul_nonneg (mul_nonneg hC0 (Real.rpow_nonneg hMN δ)) (by linarith)
  have hlift : B2 F c Q W M N K ≤
      C * Real.rpow (M * N) δ * (B2env F c Q W M (N / H) K + M + Sg) :=
    GcdReduction.unit_ball_lift F c Q W M N K _ hA0
      (fun lam => hC M N K H hM hN hK hH hHN lam)
  have hB20 : 0 ≤ B2 F c Q W M N' K := B2_nonneg Q W M N' K
  calc B2 F c Q W M N K
      ≤ C * Real.rpow (M * N) δ * (B2env F c Q W M (N / H) K + M + Sg) := hlift
    _ ≤ C * Real.rpow (M * N) δ * ((B2 F c Q W M N' K + M + Sg) * 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC0 (Real.rpow_nonneg hMN δ))
    _ = 2 * C * Real.rpow (M * N) δ * (B2 F c Q W M N' K + M + Sg) := by ring

end DedekindZetaZeroFree.LargeSieve.Sieve

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.ConductorControlledCutoffEstimate
section







noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

theorem T3_eq_normalizedMasked_core
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (hc : c ≠ ⊥)
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (hGood : CoreGood Q) (W : ℝ → ℝ)
    (M N K : ℝ) (d : Ideal (𝓞 F)) (g : Q.G)
    (lam : Ideal (𝓞 F) → ℂ) :
    let D := hGood.allIndexData hc
    T3 F c Q W M N K d g lam =
      NormalizedKernelProfiles.T3normalizedMasked F c Q D.bad W M N K d g
        (paperShell F c N) (fun _ => 1) lam := by
  have hrows : NormalizedKernelProfiles.normalizedKernelRows F c c M K = kernelRows F c M K := by
    ext a
    simp only [NormalizedKernelProfiles.normalizedKernelRows, kernelRows, Finset.mem_filter]
    tauto
  simp only [CoreGood.allIndexNormalizedFamilyData_bad]
  unfold T3 NormalizedKernelProfiles.T3normalizedMasked
  refine Finset.sum_congr rfl fun u hu => ?_
  refine Finset.sum_congr rfl fun v hv => ?_
  by_cases h0 : u ⊔ v = d ∧ Q.cls u = g ∧ Q.cls v = g
  · rw [if_pos h0, if_pos h0, if_pos hu, if_pos hv, hrows]
    simp only [one_mul, map_one, map_mul]
  · rw [if_neg h0, if_neg h0]

theorem B3_eq_normalizedMasked_core
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (hc : c ≠ ⊥)
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (hGood : CoreGood Q) (W : ℝ → ℝ)
    (M N K : ℝ) (d : Ideal (𝓞 F)) :
    let D := hGood.allIndexData hc
    B3 F c Q W M N K d =
      NormalizedKernelProfiles.B3normalizedMasked F c Q D.bad W M N K d
        (paperShell F c N) (fun _ => 1) := by
  have hT : ∀ (g : Q.G) (lam : Ideal (𝓞 F) → ℂ),
      T3 F c Q W M N K d g lam =
        NormalizedKernelProfiles.T3normalizedMasked F c Q (hGood.allIndexData hc).bad W M N K d g
          (paperShell F c N) (fun _ => 1) lam :=
    fun g lam => T3_eq_normalizedMasked_core F c hc Q hGood W M N K d g lam
  unfold B3 NormalizedKernelProfiles.B3normalizedMasked
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · rintro (rfl | ⟨g, lam, he, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨g, lam, he, by rw [hT g lam]⟩
  · rintro (rfl | ⟨g, lam, he, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨g, lam, he, by rw [hT g lam]⟩

theorem bilinear_prop51_core
    {F : Type} [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (c : Ideal (𝓞 F)) (hc : c ≠ ⊥)
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (hGood : CoreGood Q) (W : ℝ → ℝ) (hW : SieveWeight W)
    {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2)
    (hE : HasSieveExponent F c Q α) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ M N K : ℝ, 1 ≤ M → 1 ≤ N → 0 < K →
      N ^ 2 / M * Real.rpow (M * N) ε ≤ K →
      K ≤ M * Real.rpow (M * N) (-ε) →
      ∀ d : Ideal (𝓞 F), B3 F c Q W M N K d ≤
        C * ((Ideal.absNorm d : ℝ) ^ 4) * Real.rpow (M * N) ε *
          (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
            Real.sqrt (M / K) * N) := by
  intro ε hε
  obtain ⟨C, hC, H⟩ :=
    bilinear_prop51_core_normalized_masked hF Q (hGood.allIndexData hc) rfl
      W hW hα₁ hα₂ hE ε hε
  refine ⟨C, hC, ?_⟩
  intro M N K hM hN hK hK1 hK2 d
  rw [B3_eq_normalizedMasked_core F c hc Q hGood W M N K d]
  exact H M N K hM hN hK hK1 hK2 d (paperShell F c N) (fun _ => 1)
    (fun _ hx => hx) (fun _ => by simp)

end DedekindZetaZeroFree.LargeSieve.Sieve

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.ConductorControlledWeightedDescent
section







noncomputable section

open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Sieve

theorem oneStepWeightedDescent_core
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (c : Ideal (𝓞 F)) (hc : c ≠ ⊥)
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c) (hGood : CoreGood Q)
    (W : ℝ → ℝ) (hW : SieveWeight W) (α : ℝ) (hα : 1 ≤ α)
    (hα₂ : α ≤ 2) (hExponent : HasSieveExponent F c Q α) :
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 1 ≤ A ∧
      ∀ M N H K : ℝ, 1 ≤ M → 1 ≤ N → 1 ≤ H → H < N →
        0 < K → K < M / 2 →
        N ^ 2 / M * Real.rpow (M * N) δ ≤ K →
        K ≤ M * Real.rpow (M * N) (-δ) →
        ∃ n' : ℝ, 1 ≤ n' ∧ n' ≤ N / H ∧
          B2 F c Q W M N K ≤
            A * Real.rpow (M * N) δ * B2 F c Q W M n' K +
              A * H ^ 5 * Real.rpow (M * N) δ *
                (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
                  Real.sqrt (M / K) * N) := by
  intro δ hδ
  have hhalf : 0 < δ / 2 := by linarith
  obtain ⟨Cg, hCg, hgcd⟩ :=
    bilinear_gcd_reduction_core F c hc Q hGood W hW (δ / 2) hhalf
  obtain ⟨Cp, hCp, hprop⟩ :=
    bilinear_prop51_core hF c hc Q hGood W hW hα hα₂ hExponent (δ / 2) hhalf
  obtain ⟨Ci, hCi, hcount⟩ := DedekindZetaZeroFree.LargeSieve.exists_ideal_count_bound F
  let A : ℝ := max 1 (Cg * (1 + Cp * Ci))
  have hCi0 : 0 ≤ Ci := le_trans zero_le_one hCi
  have hprod : 0 ≤ Cp * Ci := mul_nonneg hCp hCi0
  have hCgA : Cg ≤ A :=
    (le_mul_of_one_le_right hCg (by linarith : 1 ≤ 1 + Cp * Ci)).trans
      (le_max_right _ _)
  have hCA : Cg * (1 + Cp * Ci) ≤ A := le_max_right _ _
  refine ⟨A, le_max_left _ _, ?_⟩
  intro M N H K hM hN hH hHN hK hKM hKlo hKhi
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hN0 : 0 ≤ N := le_trans zero_le_one hN
  have hH0 : 0 ≤ H := le_trans zero_le_one hH
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hMN1 : 1 ≤ M * N := by nlinarith
  have hMNpos : 0 < M * N := lt_of_lt_of_le zero_lt_one hMN1
  have hlo : N ^ 2 / M * Real.rpow (M * N) (δ / 2) ≤ K := by
    apply le_trans _ hKlo
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hMN1 (by linarith))
      (div_nonneg (sq_nonneg N) hM0)
  have hhi : K ≤ M * Real.rpow (M * N) (-(δ / 2)) := by
    apply le_trans hKhi
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hMN1 (by linarith)) hM0
  obtain ⟨n', hn'1, hn'H, hred⟩ := hgcd M N K H hM hN hK hH hHN
  refine ⟨n', hn'1, hn'H, ?_⟩
  let p : ℝ := Real.rpow (M * N) (δ / 2)
  let E : ℝ := M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
    Real.sqrt (M / K) * N
  let s := (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F H).filter (fun d => d ≠ ⊥)
  have hp1 : 1 ≤ p := Real.one_le_rpow hMN1 (le_of_lt hhalf)
  have hp0 : 0 ≤ p := le_trans zero_le_one hp1
  have hpδ : p ≤ Real.rpow (M * N) δ :=
    Real.rpow_le_rpow_of_exponent_le hMN1 (by linarith)
  have hp2 : p * p = Real.rpow (M * N) δ := by
    dsimp [p]
    rw [← Real.rpow_add hMNpos]
    congr 1
    ring
  have hE : M ≤ E := by
    have h1 : 0 ≤ Real.sqrt M * Real.rpow K (α - 1 / 2) :=
      mul_nonneg (Real.sqrt_nonneg M) (Real.rpow_nonneg (le_of_lt hK) _)
    have h2 : 0 ≤ Real.sqrt (M / K) * N :=
      mul_nonneg (Real.sqrt_nonneg _) hN0
    change M ≤ M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
      Real.sqrt (M / K) * N
    linarith only [hN0, h1, h2]
  have hE0 : 0 ≤ E := hM0.trans hE
  have hH5 : 1 ≤ H ^ 5 := one_le_pow₀ hH
  have hS : (∑ d ∈ s, B3 F c Q W M N K d) ≤
      Cp * Ci * H ^ 5 * p * E := by
    have hd : ∀ d ∈ s, B3 F c Q W M N K d ≤ Cp * H ^ 4 * p * E := by
      intro d hd
      have hn : (Ideal.absNorm d : ℝ) ≤ H :=
        DedekindZetaZeroFree.LargeSieve.mem_boundedNormIdeals.mp (Finset.mem_filter.mp hd).1
      have hn0 : (0 : ℝ) ≤ (Ideal.absNorm d : ℝ) := Nat.cast_nonneg _
      exact (hprop M N K hM hN hK hlo hhi d).trans (by
        dsimp [p, E]
        gcongr)
    have hcard : (s.card : ℝ) ≤ Ci * H := by
      have hc' : (s.card : ℝ) ≤ ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F H).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F H) _
      exact hc'.trans (hcount H hH)
    calc
      (∑ d ∈ s, B3 F c Q W M N K d) ≤ ∑ d ∈ s, Cp * H ^ 4 * p * E :=
        Finset.sum_le_sum hd
      _ = (s.card : ℝ) * (Cp * H ^ 4 * p * E) := by simp
      _ ≤ (Ci * H) * (Cp * H ^ 4 * p * E) := by
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = Cp * Ci * H ^ 5 * p * E := by ring
  have hres : M ≤ H ^ 5 * p * E := by
    calc
      M ≤ E := hE
      _ ≤ H ^ 5 * p * E := by
        have hh : 1 ≤ H ^ 5 * p := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hh) hE0]
  have hB0 : 0 ≤ B2 F c Q W M n' K := B2_nonneg Q W M n' K
  have hA0 : 0 ≤ A := le_trans zero_le_one (le_max_left _ _)
  change B2 F c Q W M N K ≤
    A * Real.rpow (M * N) δ * B2 F c Q W M n' K +
      A * H ^ 5 * Real.rpow (M * N) δ * E
  calc
    B2 F c Q W M N K ≤ Cg * p *
        (B2 F c Q W M n' K + M + ∑ d ∈ s, B3 F c Q W M N K d) := hred
    _ ≤ Cg * p * (B2 F c Q W M n' K + H ^ 5 * p * E +
        Cp * Ci * H ^ 5 * p * E) := by
      gcongr
    _ = Cg * p * B2 F c Q W M n' K +
        (Cg * (1 + Cp * Ci)) * H ^ 5 * (p * p) * E := by ring
    _ ≤ A * Real.rpow (M * N) δ * B2 F c Q W M n' K +
        A * H ^ 5 * Real.rpow (M * N) δ * E := by
      rw [hp2]
      have hδ0 : 0 ≤ Real.rpow (M * N) δ := Real.rpow_nonneg (le_of_lt hMNpos) δ
      gcongr

end DedekindZetaZeroFree.LargeSieve.Sieve

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.BandlimitedPoissonGramMajorant
section







section

open MeasureTheory Metric
open scoped FourierTransform RealInnerProductSpace Topology ContDiff

namespace DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArchMajorant

variable (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

private theorem inv_real_even (b : SchwartzMap W ℂ)
    (hr : ∀ z, (starRingEnd ℂ) (b z) = b z) (he : ∀ z, b (-z) = b z) :
    ∀ w, ((𝓕⁻ b : SchwartzMap W ℂ) w).im = 0 := by
  intro w
  apply Complex.conj_eq_iff_im.mp
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_conj]
  calc
    (∫ v : W, (starRingEnd ℂ) (Complex.exp ((↑(2 * Real.pi * inner ℝ v w) * Complex.I)) • b v)) =
        ∫ v : W, Complex.exp ((↑(2 * Real.pi * inner ℝ (-v) w) * Complex.I)) • b (-v) := by
      apply integral_congr_ae
      filter_upwards [] with v
      simp only [smul_eq_mul, map_mul, hr, he, ← Complex.exp_conj,
        inner_neg_left, mul_neg, Complex.ofReal_neg, Complex.conj_ofReal, Complex.conj_I]
      congr 2 <;> ring
    _ = _ := integral_neg_eq_self
      (fun v : W => Complex.exp ((↑(2 * Real.pi * inner ℝ v w) * Complex.I)) • b v) volume

private theorem build :
    ∃ (b : SchwartzMap W ℂ),
      tsupport (b : W → ℂ) ⊆ closedBall 0 1 ∧
      (∀ z, (starRingEnd ℂ) (b z) = b z) ∧ (∀ z, b (-z) = b z) ∧
      0 < ((𝓕⁻ b : SchwartzMap W ℂ) 0).re := by
  obtain ⟨f, hf, hc, hd, hn, h0⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (ball_mem_nhds (0 : W) (by norm_num : (0 : ℝ) < 1))
  let g : W → ℝ := fun z => (f z + f (-z)) / 2
  have gd : ContDiff ℝ (⊤ : ℕ∞) g := (hd.add (hd.comp contDiff_neg)).div_const 2
  have gc : HasCompactSupport g := by
    have h := (hc.add (hc.comp_homeomorph (Homeomorph.neg W))).comp_left
      (g := fun x : ℝ => x / 2) (by simp)
    exact h
  have gn : ∀ z, 0 ≤ g z := by
    intro z
    have h1 := (hn (Set.mem_range_self z)).1
    have h2 := (hn (Set.mem_range_self (-z))).1
    dsimp [g]; positivity
  have g0 : g 0 = 1 := by simp [g, h0]
  have gi : 0 < ∫ z, g z := gd.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    gc gn (x := 0) (by simp [g0])
  let b : SchwartzMap W ℂ := (gc.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp gd)
  have hb : ∀ z, b z = (g z : ℂ) := fun z => rfl
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · apply closure_minimal ?_ isClosed_closedBall
    intro z hz
    by_contra hnz
    have hz1 : z ∉ ball (0 : W) 1 := fun h => hnz (ball_subset_closedBall h)
    have hz2 : -z ∉ ball (0 : W) 1 := by simpa [mem_ball, dist_zero_right] using hz1
    have h1 : f z = 0 := not_ne_iff.mp (fun h => hz1 (hf (subset_tsupport f (by exact h))))
    have h2 : f (-z) = 0 := not_ne_iff.mp (fun h => hz2 (hf (subset_tsupport f (by exact h))))
    simpa [Function.mem_support, hb, g, h1, h2] using hz
  · intro z; simp [hb]
  · intro z; simp [hb, g, add_comm]
  · rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul, hb, integral_complex_ofReal, Complex.ofReal_re]
    exact gi

theorem exists_euclidean_space_positive_bandlimited_bump :
    ∃ (φ : SchwartzMap W ℂ) (a L : ℝ),
      0 < a ∧ 0 < L ∧
      (∀ z : W, (φ z).im = 0 ∧ 0 ≤ (φ z).re) ∧
      (∀ z : W, ‖z‖ ≤ a → 1 ≤ (φ z).re) ∧
      (∫ z : W, (φ z).re ∂volume) = L ∧
      tsupport ((𝓕 φ : SchwartzMap W ℂ) : W → ℂ) ⊆ closedBall (0 : W) 2 := by
  obtain ⟨b, hb, hr, he, hp⟩ := build W
  let ψ : SchwartzMap W ℂ := 𝓕⁻ b
  have hi : ∀ z, (ψ z).im = 0  := inv_real_even W b hr he
  let c : ℝ := (ψ 0).re / 2
  have hc : 0 < c := half_pos hp
  have hn : ∀ᶠ z in 𝓝 (0 : W), c < (ψ z).re :=
    continuous_const.continuousAt.eventually_lt
      (Complex.continuous_re.comp ψ.continuous).continuousAt (by dsimp [c]; linarith)
  obtain ⟨a, ha, han⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let χ : SchwartzMap W ℂ := c⁻¹ • ψ
  have hχ : ∀ z, (χ z).im = 0 := by
    intro z; simp [χ, hi, Complex.real_smul]
  have hχre : ∀ z, (χ z).re = (ψ z).re / c := by
    intro z
    change (c⁻¹ • ψ z).re = (ψ z).re / c
    rw [Complex.smul_re, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hχone : ∀ z, ‖z‖ ≤ a → 1 ≤ (χ z).re := by
    intro z hz
    rw [hχre, le_div_iff₀ hc, one_mul]
    exact (han (by simpa [mem_closedBall, dist_zero_right] using hz)).le
  let φ : SchwartzMap W ℂ := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) χ χ
  have hφ : ∀ z, φ z = χ z * χ z := fun z => rfl
  have hφi : ∀ z, (φ z).im = 0 := by intro z; simp [hφ, Complex.mul_im, hχ]
  have hφre : ∀ z, (φ z).re = ((χ z).re)^2 := by
    intro z; simp [hφ, Complex.mul_re, hχ, pow_two]
  have hφn : ∀ z, 0 ≤ (φ z).re := by intro z; rw [hφre]; positivity
  have hφone : ∀ z, ‖z‖ ≤ a → 1 ≤ (φ z).re := by
    intro z hz
    rw [hφre]
    have h := hχone z hz
    nlinarith
  have hL : 0 < ∫ z : W, (φ z).re :=
    integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp φ.continuous)
      φ.integrable.re hφn (x := 0) (by have h := hφone 0 (by simpa using ha.le); linarith)
  refine ⟨φ, a, ∫ z : W, (φ z).re, ha, hL, fun z => ⟨hφi z, hφn z⟩, hφone, rfl, ?_⟩
  have hs : tsupport ((𝓕 χ : SchwartzMap W ℂ) : W → ℂ) ⊆ closedBall (0 : W) 1 := by
    have hψ : 𝓕 ψ = b := FourierTransform.fourier_fourierInv_eq b
    rw [show 𝓕 χ = c⁻¹ • b by simp only [χ, FourierTransform.fourier_smul, hψ]]
    exact (tsupport_smul_subset_right (fun _ : W => c⁻¹) (b : W → ℂ)).trans hb
  simpa only [one_add_one_eq_two] using
    schwartz_product_fourier_tsupport_subset_closedBall W χ χ 1 1 (by norm_num) (by norm_num) hs hs

end DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArchMajorant

end

section

namespace DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramSteps
noncomputable section
open scoped FourierTransform SchwartzMap
open MeasureTheory

theorem euclidean_poisson_row
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι]
    (f : 𝓢(E, ℂ)) (b : ι → E) (H ρ : ℝ)
    (hH : ∀ w, ‖(𝓕 f) w‖ ≤ H)
    (hsupp : tsupport ((𝓕 f : 𝓢(E, ℂ)) : E → ℂ) ⊆
      Metric.closedBall 0 ρ)
    (T : ι → Finset (ι × PoissonArch.dualLattice L))
    (hT : ∀ α z, z ∈ T α ↔ ‖(z.2 : E) - (b α - b z.1)‖ ≤ ρ) :
    ∃ G : Matrix ι ι ℂ,
      (∀ α β, HasSum (fun m : L =>
        f (m : E) * (𝐞 (inner ℝ (m : E) (b α - b β)) : ℂ)) (G α β)) ∧
      (∀ α, ∑ β, ‖G α β‖ ≤
        (ZLattice.covolume L volume)⁻¹ * H * (T α).card) := by
  classical
  let G : Matrix ι ι ℂ := fun α β => ∑' m : L,
    f (m : E) * (𝐞 (inner ℝ (m : E) (b α - b β)) : ℂ)
  have hsum (α β : ι) : Summable (fun m : L =>
      f (m : E) * (𝐞 (inner ℝ (m : E) (b α - b β)) : ℂ)) := by
    have h := (PoissonArch.summable_norm_poisson_lattice_shift_modulation
      L f 0 (b α - b β)).1
    simpa only [zero_add, Circle.smul_def, smul_eq_mul, mul_comm] using h.of_norm
  have hpoisson (α β : ι) : G α β =
      (ZLattice.covolume L volume : ℂ)⁻¹ *
        ∑' w : PoissonArch.dualLattice L, (𝓕 f) ((w : E) - (b α - b β)) := by
    simpa only [G, zero_add, inner_zero_left, AddChar.map_zero_eq_one, one_smul,
      Circle.smul_def, smul_eq_mul, mul_comm, SchwartzMap.fourier_coe] using
      PoissonArch.poisson_summation_lattice_shift_modulation L f 0 (b α - b β)
  refine ⟨G, fun α β => (hsum α β).hasSum, ?_⟩
  intro α
  let q : ι × PoissonArch.dualLattice L → ℂ := fun z =>
    (𝓕 f) ((z.2 : E) - (b α - b z.1))
  have hzero : ∀ z ∉ T α, q z = 0 := by
    intro z hz
    change (𝓕 f) ((z.2 : E) - (b α - b z.1)) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    apply hz
    apply (hT α z).2
    simpa only [Metric.mem_closedBall, dist_zero_right] using hsupp hs
  have hnorm : Summable (fun z => ‖q z‖) :=
    summable_of_ne_finset_zero (s := T α) (fun z hz => by rw [hzero z hz, norm_zero])
  have hcv : 0 ≤ (ZLattice.covolume L volume)⁻¹ :=
    inv_nonneg.mpr (ZLattice.covolume_pos L volume).le
  have hc : ‖(ZLattice.covolume L volume : ℂ)⁻¹‖ =
      (ZLattice.covolume L volume)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (ZLattice.covolume_pos L volume)]
  calc
    ∑ β, ‖G α β‖ ≤ ∑ β, (ZLattice.covolume L volume)⁻¹ *
        ∑' w : PoissonArch.dualLattice L, ‖q (β, w)‖ := by
      apply Finset.sum_le_sum
      intro β hβ
      rw [hpoisson, norm_mul, hc]
      exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hnorm.prod_factor β)) hcv
    _ = (ZLattice.covolume L volume)⁻¹ * ∑' z, ‖q z‖ := by
      rw [← Finset.mul_sum, hnorm.tsum_prod, tsum_fintype]
    _ = (ZLattice.covolume L volume)⁻¹ * ∑ z ∈ T α, ‖q z‖ := by
      rw [tsum_eq_sum (s := T α) (fun z hz => by rw [hzero z hz, norm_zero])]
    _ ≤ (ZLattice.covolume L volume)⁻¹ * ∑ _z ∈ T α, H := by
      apply mul_le_mul_of_nonneg_left _ hcv
      exact Finset.sum_le_sum (fun z hz => hH _)
    _ = (ZLattice.covolume L volume)⁻¹ * H * (T α).card := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

end
end DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramSteps

end

section

namespace DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramSteps
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical FourierTransform SchwartzMap ComplexConjugate
open MeasureTheory

set_option maxHeartbeats 800000 in

theorem tensor_gram_assembly
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (k : (v : S) → ℤ)
    [DiscreteTopology (PoissonS.ballArchLattice F S k)]
    [IsZLattice ℝ (PoissonS.ballArchLattice F S k)]
    (hwindow : Continuous ((PoissonS.finiteBall F S k).indicator (fun _ => (1 : ℝ))))
    (χ : SLocalProduct F S → ℂ)
    (r : F → ProbeSeparation.Integers F S)
    (hphase : ∀ (a : F) (m : ProbeSeparation.Integers F S),
      (sLocalDiagonal F S (m : F)).2 ∈ PoissonS.finiteBall F S k →
      χ (sLocalDiagonal F S ((m : F) * a)) =
        (𝐞 (inner ℝ
          (PoissonArch.infiniteAdeleToSpace F (sLocalDiagonal F S (m : F)).1)
          (normalizedFrequency F S r a)) : ℂ))
    (E : {m : ProbeSeparation.Integers F S //
      (sLocalDiagonal F S (m : F)).2 ∈ PoissonS.finiteBall F S k} ≃
      PoissonS.ballArchLattice F S k)
    (hE : ∀ m, (E m : PoissonArch.Space F) =
      PoissonArch.infiniteAdeleToSpace F (sLocalDiagonal F S (m.val : F)).1)
    (A B D N V : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (hD : 0 ≤ D)
    (hN : 1 ≤ N) (hV : 1 ≤ V)
    (f : 𝓢(PoissonArch.Space F, ℂ))
    (hf : ∀ x, (f x).im = 0 ∧ 0 ≤ (f x).re)
    (hfourier : ∀ w, ‖(𝓕 f) w‖ ≤ A * N)
    (hsupp : tsupport ((𝓕 f : 𝓢(PoissonArch.Space F, ℂ)) : PoissonArch.Space F → ℂ) ⊆
      Metric.closedBall 0 (B / N ^ (1 / (Module.finrank ℚ F : ℝ))))
    (p : ProbeSeparation.Presentation F S)
    (P : Finset (ProbeSeparation.ReducedPair F S))
    (T : ↥P → Finset (↥P × PoissonArch.dualLattice (PoissonS.ballArchLattice F S k)))
    (hT : ∀ α z, z ∈ T α ↔
      ‖(z.2 : PoissonArch.Space F) -
        (normalizedFrequency F S r (ProbeSeparation.value F p α.val) -
          normalizedFrequency F S r (ProbeSeparation.value F p z.1.val))‖ ≤
        B / N ^ (1 / (Module.finrank ℚ F : ℝ)))
    (hcount : ∀ α, ((T α).card : ℝ) ≤ D * (1 +
      (B / N ^ (1 / (Module.finrank ℚ F : ℝ))) ^ Module.finrank ℚ F * V ^ 2)) :
    let Φ := fun x : SLocalProduct F S =>
      ((PoissonS.finiteBall F S k).indicator (fun _ => (1 : ℝ)) x.2) *
        (f (PoissonArch.infiniteAdeleToSpace F x.1)).re;
    ∃ G : Matrix (↥P) (↥P) ℂ,
      (∀ α β : ↥P, HasSum
        (fun m : ProbeSeparation.Integers F S =>
          (Φ (sLocalDiagonal F S (m : F)) : ℂ) *
            χ (sLocalDiagonal F S ((m : F) * ProbeSeparation.value F p α.val)) *
            conj (χ (sLocalDiagonal F S ((m : F) * ProbeSeparation.value F p β.val))))
        (G α β)) ∧
      (∀ α : ↥P, ∑ β : ↥P, ‖G α β‖ ≤
        ((ZLattice.covolume (PoissonS.ballArchLattice F S k) volume)⁻¹ * A * D *
          (1 + B ^ Module.finrank ℚ F)) * (N + V ^ 2)) := by
  classical
  dsimp only
  obtain ⟨G, hG, hrow⟩ := euclidean_poisson_row
    (PoissonS.ballArchLattice F S k) f
    (fun α : ↥P => normalizedFrequency F S r (ProbeSeparation.value F p α.val))
    (A * N) (B / N ^ (1 / (Module.finrank ℚ F : ℝ))) hfourier hsupp T hT
  refine ⟨G, ?_, ?_⟩
  · intro α β
    have hr := E.hasSum_iff.mpr (hG α β)
    have heq : ∀ m : {m : ProbeSeparation.Integers F S //
        (sLocalDiagonal F S (m : F)).2 ∈ PoissonS.finiteBall F S k},
        f (E m : PoissonArch.Space F) *
          (𝐞 (inner ℝ (E m : PoissonArch.Space F)
            (normalizedFrequency F S r (ProbeSeparation.value F p α.val) -
              normalizedFrequency F S r (ProbeSeparation.value F p β.val))) : ℂ) =
        (((PoissonS.finiteBall F S k).indicator (fun _ => (1 : ℝ))
          (sLocalDiagonal F S (m.val : F)).2 *
          (f (PoissonArch.infiniteAdeleToSpace F
            (sLocalDiagonal F S (m.val : F)).1)).re : ℝ) : ℂ) *
          χ (sLocalDiagonal F S ((m.val : F) * ProbeSeparation.value F p α.val)) *
          conj (χ (sLocalDiagonal F S ((m.val : F) * ProbeSeparation.value F p β.val))) := by
      intro m
      rw [hE, Set.indicator_of_mem m.property, one_mul,
        hphase _ _ m.property, hphase _ _ m.property, inner_sub_right,
        AddChar.map_sub_eq_div]
      have hreal : ((f (PoissonArch.infiniteAdeleToSpace F
          (sLocalDiagonal F S (m.val : F)).1)).re : ℂ) =
          f (PoissonArch.infiniteAdeleToSpace F (sLocalDiagonal F S (m.val : F)).1) := by
        apply Complex.ext <;> simp [hf]
      rw [hreal, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
      ring
    have hs := hr.congr_fun (fun m => (heq m).symm)
    let g := fun m : ProbeSeparation.Integers F S =>
      ((((PoissonS.finiteBall F S k).indicator (fun _ => (1 : ℝ))
        (sLocalDiagonal F S (m : F)).2) *
        (f (PoissonArch.infiniteAdeleToSpace F (sLocalDiagonal F S (m : F)).1)).re : ℝ) : ℂ) *
        χ (sLocalDiagonal F S ((m : F) * ProbeSeparation.value F p α.val)) *
        conj (χ (sLocalDiagonal F S ((m : F) * ProbeSeparation.value F p β.val)))
    have hsupport : Function.support g ⊆
        {m : ProbeSeparation.Integers F S |
          (sLocalDiagonal F S (m : F)).2 ∈ PoissonS.finiteBall F S k} := by
      intro m hm
      by_contra hn
      have hn' : (sLocalDiagonal F S (m : F)).2 ∉ PoissonS.finiteBall F S k := hn
      exact hm (by dsimp [g]; rw [Set.indicator_of_notMem hn']; simp)
    exact (hasSum_subtype_iff_of_support_subset (f := g) hsupport).mp hs
  · intro α
    have hnpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN
    have hdpos : (0 : ℝ) < (Module.finrank ℚ F : ℝ) :=
      Nat.cast_pos.mpr Module.finrank_pos
    have hpow : (N ^ (1 / (Module.finrank ℚ F : ℝ))) ^ Module.finrank ℚ F = N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos)]
      simp [ne_of_gt hdpos]
    have hscale : N * (1 +
        (B / N ^ (1 / (Module.finrank ℚ F : ℝ))) ^ Module.finrank ℚ F * V ^ 2) ≤
        (1 + B ^ Module.finrank ℚ F) * (N + V ^ 2) := by
      rw [div_pow, hpow]
      have hbpow : 0 ≤ B ^ Module.finrank ℚ F := le_of_lt (pow_pos hB _)
      have hidentity : N * (1 + B ^ Module.finrank ℚ F / N * V ^ 2) =
          N + B ^ Module.finrank ℚ F * V ^ 2 := by
        field_simp
      rw [hidentity]
      nlinarith [sq_nonneg V, mul_nonneg hbpow (le_of_lt hnpos)]
    have hc : 0 ≤ (ZLattice.covolume (PoissonS.ballArchLattice F S k) volume)⁻¹ :=
      le_of_lt (inv_pos.mpr (ZLattice.covolume_pos _ volume))
    calc
      ∑ β : ↥P, ‖G α β‖ ≤
          (ZLattice.covolume (PoissonS.ballArchLattice F S k) volume)⁻¹ *
            (A * N) * ((T α).card : ℝ) := hrow α
      _ ≤ (ZLattice.covolume (PoissonS.ballArchLattice F S k) volume)⁻¹ *
          (A * N) * (D * (1 +
            (B / N ^ (1 / (Module.finrank ℚ F : ℝ))) ^ Module.finrank ℚ F * V ^ 2)) :=
        mul_le_mul_of_nonneg_left (hcount α) (mul_nonneg hc (mul_nonneg hA (le_of_lt hnpos)))
      _ = ((ZLattice.covolume (PoissonS.ballArchLattice F S k) volume)⁻¹ * A * D) *
          (N * (1 + (B / N ^ (1 / (Module.finrank ℚ F : ℝ))) ^ Module.finrank ℚ F * V ^ 2)) := by ring
      _ ≤ ((ZLattice.covolume (PoissonS.ballArchLattice F S k) volume)⁻¹ * A * D) *
          ((1 + B ^ Module.finrank ℚ F) * (N + V ^ 2)) :=
        mul_le_mul_of_nonneg_left hscale (mul_nonneg (mul_nonneg hc hA) hD)
      _ = _ := by ring

end
end DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramSteps

end

section

namespace DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramSteps
noncomputable section
open NumberField
open scoped Classical FourierTransform SchwartzMap

open MeasureTheory

private theorem scale_fourier {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (φ : SchwartzMap W ℂ) (t : ℝ) (ht : 0 < t) (w : W) :
    𝓕 (fun x => φ (t⁻¹ • x)) w = t ^ Module.finrank ℝ W • (𝓕 φ : SchwartzMap W ℂ) (t • w) := by
  rw [Real.fourier_eq', SchwartzMap.fourier_coe, Real.fourier_eq']
  have hp (x : W) : inner ℝ (t⁻¹ • x) (t • w) = inner ℝ x w := by
    simp [inner_smul_left, inner_smul_right, ht.ne', mul_assoc]
  have h := Measure.integral_comp_smul (volume : Measure W)
    (fun x => Complex.exp (-(↑(2 * Real.pi * inner ℝ x (t • w)) * Complex.I)) • φ x) t⁻¹
  simp only [hp, inv_inv, abs_of_pos ht, abs_pow] at h
  simpa only [inv_pow, inv_inv, abs_pow, abs_of_pos ht, neg_mul, Complex.ofReal_neg, neg_mul] using h

theorem balanced_bandlimited_majorant
    (F : Type) [Field F] [NumberField F] (R : ℝ) (hR : 0 < R) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧
      ∀ N : ℝ, 1 ≤ N → ∃ f : 𝓢(PoissonArch.Space F, ℂ),
        (∀ x, (f x).im = 0 ∧ 0 ≤ (f x).re) ∧
        (∀ x, ‖x‖ ≤ N ^ (1 / (Module.finrank ℚ F : ℝ)) * R →
          1 ≤ (f x).re) ∧
        (∀ w, ‖(𝓕 f) w‖ ≤ A * N) ∧
        tsupport ((𝓕 f : 𝓢(PoissonArch.Space F, ℂ)) : PoissonArch.Space F → ℂ) ⊆
          Metric.closedBall 0 (B / N ^ (1 / (Module.finrank ℚ F : ℝ))) := by
  obtain ⟨φ, a, L, ha, hL, hφpos, hφone, hφint, hφsupp⟩ :=
    ArchMajorant.exists_euclidean_space_positive_bandlimited_bump (PoissonArch.Space F)
  let d := Module.finrank ℚ F
  let c := R / a
  let M := SchwartzMap.seminorm ℂ 0 0 (𝓕 φ)
  have hc : 0 < c := div_pos hR ha
  have hM : 0 ≤ M := apply_nonneg _ _
  refine ⟨c ^ d * M, 2 / c, mul_nonneg (pow_nonneg hc.le _) hM,
    div_pos (by norm_num) hc, ?_⟩
  intro N hN
  let s : ℝ := N ^ (1 / (d : ℝ))
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hs : 0 < s := Real.rpow_pos_of_pos hNpos _
  have hd : (d : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have hsd : s ^ d = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    simp [hd]
  let t := c * s
  have ht : 0 < t := mul_pos hc hs
  let f : 𝓢(PoissonArch.Space F, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (Units.mk0 t⁻¹ (inv_ne_zero ht.ne') • ContinuousLinearEquiv.refl ℝ _) φ
  have hf (x : PoissonArch.Space F) : f x = φ (t⁻¹ • x) := by
    simp [f, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      ContinuousLinearEquiv.smul_apply]
  have hfour (w : PoissonArch.Space F) : (𝓕 f) w = t ^ d • (𝓕 φ) (t • w) := by
    rw [SchwartzMap.fourier_coe]
    simp only [show (f : PoissonArch.Space F → ℂ) = fun x => φ (t⁻¹ • x) by funext x; exact hf x]
    simpa only [PoissonArch.Space, mixedEmbedding.euclidean.finrank] using scale_fourier φ t ht w
  have htd : t ^ d = c ^ d * N := by dsimp [t]; rw [mul_pow, hsd]
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hf]
    exact hφpos _
  · intro x hx
    rw [hf]
    apply hφone
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    have hta : t * a = s * R := by dsimp [t, c]; field_simp
    have hx' : ‖x‖ ≤ t * a := by simpa only [hta] using hx
    exact (mul_le_mul_of_nonneg_left hx' (inv_nonneg.mpr ht.le)).trans_eq (by field_simp)
  · intro w
    rw [hfour, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.le _), htd]
    calc
      c ^ d * N * ‖(𝓕 φ) (t • w)‖ ≤ c ^ d * N * M :=
        mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ (𝓕 φ) _)
          (mul_nonneg (pow_nonneg hc.le _) hNpos.le)
      _ = c ^ d * M * N := by ring
  · apply closure_minimal ?_ Metric.isClosed_closedBall
    intro w hw
    have hw' : (𝓕 φ) (t • w) ≠ 0 := by
      intro hz
      exact hw (by rw [hfour, hz, smul_zero])
    have hb := hφsupp (subset_tsupport _ hw')
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht] at hb
    simp only [Metric.mem_closedBall, dist_zero_right]
    have he : 2 / t = (2 / c) / s := by dsimp [t]; field_simp
    rw [← he]
    exact (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hb)

end
end DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramSteps

end

section

namespace DedekindZetaZeroFree.ProbeAdditiveGramBounds
noncomputable section
open scoped Classical NumberField ComplexConjugate
open IsDedekindDomain NumberField

theorem arithmetic_majorant_gram
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v))
    (χ : SLocalProduct F S → ℂ)
    (hχ : ∀ x, χ x =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((∑ v : InfinitePlace F, 2 *
          (InfinitePlace.Completion.extensionEmbedding v (x.1 v)).re) : ℂ)) *
        ∏ v : S, (e v (x.2 v) : ℂ))
    (htrace : ∀ m : sIntegerRing F S, χ (sIntegerDiagonal F S m) = 1)
    (ell : ℝ → SLocalProduct F S)
    (hell : ∀ N, ell N =
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
        (N ^ (1 / (Module.finrank ℚ F : ℝ)) •
          (1 : mixedEmbedding.mixedSpace F)), 1))
    (K : Set (SLocalProduct F S)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N V : ℝ, 1 ≤ N → 1 ≤ V →
      ∃ Φ : SLocalProduct F S → ℝ,
        Continuous Φ ∧ (∀ x, 0 ≤ Φ x) ∧
        (∀ x ∈ (fun y => ell N * y) '' K, 1 ≤ Φ x) ∧
        ∀ (p : ProbeSeparation.Presentation F S)
          (P : Finset (ProbeSeparation.ReducedPair F S)),
          (∀ α ∈ P, ProbeSeparation.denominatorNorm F α ≤ V) →
          ∃ G : Matrix (↥P) (↥P) ℂ,
            (∀ α β : ↥P, HasSum
              (fun m : ProbeSeparation.Integers F S =>
                (Φ (sLocalDiagonal F S (m : F)) : ℂ) *
                  χ (sLocalDiagonal F S
                    ((m : F) * ProbeSeparation.value F p α.val)) *
                  conj (χ (sLocalDiagonal F S
                    ((m : F) * ProbeSeparation.value F p β.val))))
              (G α β)) ∧
            (∀ α : ↥P, ∑ β : ↥P, ‖G α β‖ ≤ C * (N + V ^ 2)) := by
  obtain ⟨k, R, hk, hR, hwindow, hKwindow, hdilation⟩ :=
    ArithmeticGramSteps.compact_window_balanced_dilation F S ell hell K hK
  obtain ⟨hd, hlattice, r, hr, hphase, E, hE⟩ :=
    ArithmeticGramSteps.finite_window_lattice_normalization
      F ζ12 hζ12 S e he χ hχ htrace k hk
  letI := hd
  letI := hlattice
  obtain ⟨A, B, hA, hB, hmajorant⟩ :=
    ArithmeticGramSteps.balanced_bandlimited_majorant F R hR
  obtain ⟨D, hD, hpacking⟩ := ArithmeticGramSteps.trace_dual_alias_packing
    F ζ12 hζ12 S e he χ hχ htrace k hk
  let C := (ZLattice.covolume (PoissonS.ballArchLattice F S k) MeasureTheory.volume)⁻¹ *
    A * D * (1 + B ^ Module.finrank ℚ F)
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    have hcov := (ZLattice.covolume_pos (PoissonS.ballArchLattice F S k)
      MeasureTheory.volume).le
    positivity
  · intro N V hN hV
    obtain ⟨f, hf, hfmajor, hfourier, hsupp⟩ := hmajorant N hN
    let Φ := fun x : SLocalProduct F S =>
      ((PoissonS.finiteBall F S k).indicator (fun _ => (1 : ℝ)) x.2) *
        (f (PoissonArch.infiniteAdeleToSpace F x.1)).re
    refine ⟨Φ, ?_, ?_, ?_, ?_⟩
    · exact (hwindow.comp continuous_snd).mul
        (Complex.continuous_re.comp (f.continuous.comp
          ((PoissonArch.infiniteAdeleToSpace F).continuous.comp continuous_fst)))
    · intro x
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by norm_num) _) (hf _).2
    · rintro x ⟨y, hy, rfl⟩
      obtain ⟨hyfinite, hyarch⟩ := hKwindow y hy
      obtain ⟨hfinite, harch⟩ := hdilation N y hN
      change 1 ≤
        ((PoissonS.finiteBall F S k).indicator (fun _ => (1 : ℝ)) (ell N * y).2) *
          (f (PoissonArch.infiniteAdeleToSpace F (ell N * y).1)).re
      rw [hfinite, Set.indicator_of_mem hyfinite, one_mul, harch]
      apply hfmajor
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hyarch (by positivity)
    · intro p P hP
      have hρ : 0 ≤ B / N ^ (1 / (Module.finrank ℚ F : ℝ)) := by positivity
      have hcounts := hpacking V (B / N ^ (1 / (Module.finrank ℚ F : ℝ)))
        hV hρ p P hP r hr
      choose T hT hcount using hcounts
      exact ArithmeticGramSteps.tensor_gram_assembly F S k hwindow χ r hphase E hE
        A B D N V hA hB hD hN hV f hf hfourier hsupp p P T hT hcount

lemma trace_phase_norm
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (χ : SLocalProduct F S → ℂ)
    (hχ : ∀ x, χ x =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((∑ v : InfinitePlace F, 2 *
          (InfinitePlace.Completion.extensionEmbedding v (x.1 v)).re) : ℂ)) *
        ∏ v : S, (e v (x.2 v) : ℂ))
    (x : SLocalProduct F S) : ‖χ x‖ = 1 := by
  rw [hχ, norm_mul]
  have hphase : 2 * (Real.pi : ℂ) * Complex.I *
      ((∑ v : InfinitePlace F, 2 *
        (InfinitePlace.Completion.extensionEmbedding v (x.1 v)).re) : ℂ) =
      ((2 * Real.pi * ∑ v : InfinitePlace F, 2 *
        (InfinitePlace.Completion.extensionEmbedding v (x.1 v)).re : ℝ) : ℂ) *
        Complex.I := by push_cast; ring
  rw [hphase, Complex.norm_exp_ofReal_mul_I]
  simp [norm_prod]

end
end DedekindZetaZeroFree.ProbeAdditiveGramBounds

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.AdditiveRowBoxesAndSchurBounds
section






section

namespace DedekindZetaZeroFree.ProbeAdditiveGramBounds
noncomputable section
open scoped Classical ComplexConjugate

private lemma schur_square_expand {κ : Type*} [Fintype κ]
    (w : ℝ) (a b : κ → ℂ) :
    (w * ‖∑ j, b j * a j‖ ^ 2 : ℂ) =
      ∑ j, ∑ k, (b j * conj (b k)) * ((w : ℂ) * a j * conj (a k)) := by
  classical
  push_cast
  rw [← Complex.mul_conj', map_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, map_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem weighted_schur_bound {ι κ : Type*} [Fintype κ]
    (rows : Finset ι) (A : ι → κ → ℂ) (w : ι → ℝ)
    (G : Matrix κ κ ℂ) (D : ℝ) (hD : 0 ≤ D)
    (hw : ∀ m, 0 ≤ w m)
    (hrows : ∀ m ∈ rows, 1 ≤ w m)
    (hGram : ∀ j k, HasSum
      (fun m : ι => (w m : ℂ) * A m j * conj (A m k)) (G j k))
    (hkernel : ∀ j, ∑ k, ‖G j k‖ ≤ D)
    (b : κ → ℂ) :
    (∑ m ∈ rows, ‖∑ j, b j * A m j‖ ^ 2) ≤
      D * ∑ j, ‖b j‖ ^ 2 := by
  classical
  change κ → κ → ℂ at G
  have hsymm : ∀ j k, G k j = conj (G j k) := by
    intro j k
    have hc := Complex.hasSum_conj'.mpr (hGram j k)
    have he : (fun m : ι => conj ((w m : ℂ) * A m j * conj (A m k))) =
        (fun m : ι => (w m : ℂ) * A m k * conj (A m j)) := by
      funext m
      simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      ring
    rw [he] at hc
    exact (hGram k j).unique hc
  have hnormsymm : ∀ j k, ‖G k j‖ = ‖G j k‖ := by
    intro j k
    rw [hsymm, Complex.norm_conj]
  have hs := hasSum_sum (s := Finset.univ) (fun j _ =>
    hasSum_sum (s := Finset.univ) (fun k _ =>
      (hGram j k).mul_left (b j * conj (b k))))
  have hr : HasSum (fun m => w m * ‖∑ j, b j * A m j‖ ^ 2)
      (∑ j, ∑ k, (b j * conj (b k) * G j k)).re := by
    have he : (fun m : ι => ∑ j, ∑ k,
        (b j * conj (b k)) * ((w m : ℂ) * A m j * conj (A m k))) =
        (fun m => (w m * ‖∑ j, b j * A m j‖ ^ 2 : ℂ)) := by
      funext m
      exact (schur_square_expand (w m) (A m) b).symm
    rw [he] at hs
    simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] using
      Complex.hasSum_re hs
  have hfinite : (∑ j, ∑ k, (b j * conj (b k) * G j k)).re ≤
      D * ∑ j, ‖b j‖ ^ 2 := by
    have hp : ∀ j k, (b j * conj (b k) * G j k).re ≤
        (‖b j‖ ^ 2 * ‖G j k‖ + ‖b k‖ ^ 2 * ‖G j k‖) / 2 := by
      intro j k
      have h := Complex.re_le_norm (b j * conj (b k) * G j k)
      simp only [norm_mul, Complex.norm_conj] at h
      have hy := mul_nonneg (sq_nonneg (‖b j‖ - ‖b k‖)) (norm_nonneg (G j k))
      nlinarith
    have he : (∑ j, ∑ k, ‖b k‖ ^ 2 * ‖G j k‖) =
        ∑ j, ∑ k, ‖b j‖ ^ 2 * ‖G j k‖ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      rw [hnormsymm]
    calc
      _ = ∑ j, ∑ k, (b j * conj (b k) * G j k).re := by
        change Complex.reCLM (∑ j, ∑ k, b j * conj (b k) * G j k) = _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j hj
        exact map_sum Complex.reCLM _ _
      _ ≤ ∑ j, ∑ k,
          (‖b j‖ ^ 2 * ‖G j k‖ + ‖b k‖ ^ 2 * ‖G j k‖) / 2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact Finset.sum_le_sum (fun k hk => hp j k)
      _ = ∑ j, ∑ k, ‖b j‖ ^ 2 * ‖G j k‖ := by
        simp only [← Finset.sum_div, Finset.sum_add_distrib]
        rw [he]
        ring
      _ = ∑ j, ‖b j‖ ^ 2 * ∑ k, ‖G j k‖ := by
        simp only [Finset.mul_sum]
      _ ≤ ∑ j, ‖b j‖ ^ 2 * D := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (hkernel j) (sq_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  calc
    _ ≤ ∑ m ∈ rows, w m * ‖∑ j, b j * A m j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro m hm
      exact le_mul_of_one_le_left (sq_nonneg _) (hrows m hm)
    _ ≤ ∑' m, w m * ‖∑ j, b j * A m j‖ ^ 2 :=
      hr.summable.sum_le_tsum rows (fun m _ => mul_nonneg (hw m) (sq_nonneg _))
    _ = _ := hr.tsum_eq
    _ ≤ _ := hfinite

end
end DedekindZetaZeroFree.ProbeAdditiveGramBounds

end

section

namespace DedekindZetaZeroFree
noncomputable section
open scoped Classical NumberField
open IsDedekindDomain NumberField

namespace ProbeAdditive
variable (F : Type) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

def archPhase (x : InfiniteAdeleRing F) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((∑ v : InfinitePlace F, 2 * (NumberField.InfinitePlace.Completion.extensionEmbedding v (x v)).re) : ℂ))

def phase (e : (v : ↥S) → AddChar (v.val.adicCompletion F) Circle)
    (x : SLocalProduct F S) : ℂ :=
  archPhase F x.1 * ∏ v : ↥S, (e v (x.2 v) : ℂ)

def TraceCompatible (e : (v : ↥S) → AddChar (v.val.adicCompletion F) Circle) : Prop :=
  ∀ m : sIntegerRing F S, phase F S e (sIntegerDiagonal F S m) = 1

def balancedDilation (N : ℝ) : SLocalProduct F S :=
  ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
    (N ^ (1 / (Module.finrank ℚ F : ℝ)) • (1 : mixedEmbedding.mixedSpace F)), 1)

def boxRows (N : ℝ) (K : Set (SLocalProduct F S)) : Set (ProbeSeparation.Integers F S) :=
  {m | sLocalDiagonal F S (m : F) ∈ (fun x => balancedDilation F S N * x) '' K}

open scoped ComplexConjugate

lemma archPhase_neg (F : Type) [Field F] [NumberField F]
    (x : InfiniteAdeleRing F) : archPhase F (-x) = conj (archPhase F x) := by
  unfold archPhase
  rw [← Complex.exp_conj]
  congr 1
  have hx : ∀ v : InfinitePlace F,
      (InfinitePlace.Completion.extensionEmbedding v ((-x) v)).re =
        -(InfinitePlace.Completion.extensionEmbedding v (x v)).re := by
    intro v
    change (InfinitePlace.Completion.extensionEmbedding v (-(x v))).re = _
    simp
  simp only [hx, mul_neg, Finset.sum_neg_distrib, Complex.ofReal_neg,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp only [map_sum, map_mul, Complex.conj_ofReal, map_ofNat]
  ring
lemma phase_neg (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (x : SLocalProduct F S) : phase F S e (-x) = conj (phase F S e x) := by
  unfold phase
  change archPhase F (-x.1) * (∏ v : S, (e v (-(x.2 v)) : ℂ)) =
    conj (archPhase F x.1 * ∏ v : S, (e v (x.2 v) : ℂ))
  rw [map_mul, archPhase_neg, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro v hv
  change ((e v (-(x.2 v)) : Circle) : ℂ) = _
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

lemma matrix_dual {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ b : κ → ℂ, (∑ i, ‖∑ j, b j * A i j‖ ^ 2) ≤ B * ∑ j, ‖b j‖ ^ 2) :
    ∀ a : ι → ℂ, (∑ j, ‖∑ i, a i * conj (A i j)‖ ^ 2) ≤ B * ∑ i, ‖a i‖ ^ 2 := by
  classical
  let T := A.toEuclideanLin.toContinuousLinearMap
  have heval (b : EuclideanSpace ℂ κ) (i : ι) :
      (T b) i = ∑ j, b j * A i j := by
    simp [T, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm]
  have hnorm (b : EuclideanSpace ℂ κ) : ‖T b‖ ^ 2 ≤ B * ‖b‖ ^ 2 := by
    simpa only [EuclideanSpace.norm_sq_eq, heval] using h b.ofLp
  have hT : ‖T‖ ≤ Real.sqrt B := by
    apply T.opNorm_le_bound (Real.sqrt_nonneg _)
    intro b
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hB]
    exact hnorm b
  intro a
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 a
  have hd := (ContinuousLinearMap.adjoint T).le_opNorm u
  rw [ContinuousLinearMap.adjoint.norm_map] at hd
  have hd' : ‖ContinuousLinearMap.adjoint T u‖ ≤ Real.sqrt B * ‖u‖ :=
    hd.trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hd' 2
  rw [mul_pow, Real.sq_sqrt hB] at hsq
  have hadj : ContinuousLinearMap.adjoint T = A.conjTranspose.toEuclideanLin.toContinuousLinearMap := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_toContinuousLinearMap]
  rw [hadj] at hsq
  simpa [EuclideanSpace.norm_sq_eq, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose, u, mul_comm] using hsq

lemma archPhase_add (F : Type) [Field F] [NumberField F]
    (x y : InfiniteAdeleRing F) : archPhase F (x + y) = archPhase F x * archPhase F y := by
  unfold archPhase
  rw [← Complex.exp_add]
  congr 1
  have hadd : ∀ v : InfinitePlace F,
      (InfinitePlace.Completion.extensionEmbedding v ((x + y) v)).re =
        (InfinitePlace.Completion.extensionEmbedding v (x v)).re +
          (InfinitePlace.Completion.extensionEmbedding v (y v)).re := by
    intro v
    change (InfinitePlace.Completion.extensionEmbedding v (x v + y v)).re = _
    simp
  simp only [hadd, mul_add, Finset.sum_add_distrib, Complex.ofReal_add]
lemma phase_add (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (x y : SLocalProduct F S) : phase F S e (x + y) = phase F S e x * phase F S e y := by
  unfold phase
  change archPhase F (x.1 + y.1) * (∏ v : S, (e v (x.2 v + y.2 v) : ℂ)) = _
  simp only [archPhase_add, AddChar.map_add_eq_mul, Circle.coe_mul, Finset.prod_mul_distrib]
  ring

end ProbeAdditive

 instance infiniteAdeleT2 (F : Type) [Field F] [NumberField F] :
    T2Space (InfiniteAdeleRing F) := inferInstanceAs (T2Space ((v : InfinitePlace F) → v.Completion))
 def localSize (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (x : SLocalProduct F S) : ℝ :=
  (∏ v : InfinitePlace F, ‖x.1 v‖ ^ v.mult) * ∏ v : S, ‖x.2 v‖
private lemma localSize_continuous (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Continuous (localSize F S) := by
  unfold localSize
  fun_prop
private lemma localSize_diagonal (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m : F) :
    localSize F S (sLocalDiagonal F S m) = ProbeSeparation.productNorm F S m := by
  unfold localSize ProbeSeparation.productNorm
  congr 1
  · apply Finset.prod_congr rfl
    intro v hv
    rw [sLocalDiagonal_infinite]
    rw [AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe] <;> rfl
  · simp only [sLocalDiagonal_finite, FinitePlace.mk_apply]
    exact Finset.prod_coe_sort S (fun v => ‖algebraMap F (v.adicCompletion F) m‖)
private lemma localSize_zero (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : localSize F S 0 = 0 := by
  unfold localSize
  have : ∀ v : InfinitePlace F, (0:ℝ) ^ v.mult = 0 := by
    intro v
    exact zero_pow (by have := v.mult_pos; omega)
  change (∏ v : InfinitePlace F, ‖(0 : v.Completion)‖ ^ v.mult) * _ = 0
  simp [this]
private lemma diagonal_injective (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Function.Injective (sIntegerDiagonal F S) := by
  exact (RingHom.injective (sLocalDiagonal F S)).comp Subtype.val_injective
private lemma diagonal_discrete (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    IsDiscrete ((sIntegerDiagonal F S).toAddMonoidHom.range : Set (SLocalProduct F S)) := by
  let G := (sIntegerDiagonal F S).toAddMonoidHom.range
  letI : IsTopologicalAddGroup G := inferInstance
  apply isDiscrete_iff_discreteTopology.mpr
  apply discreteTopology_of_isOpen_singleton_zero
  apply isOpen_induced_iff.mpr
  refine ⟨{x | localSize F S x < 1}, isOpen_lt (localSize_continuous F S) continuous_const, ?_⟩
  ext x
  change localSize F S x.val < 1 ↔ x = 0
  constructor
  · intro hx
    obtain ⟨m, hm⟩ := x.property
    change sIntegerDiagonal F S m = x.val at hm
    have hm0 : m = 0 := by
      by_contra hm0
      have hl := probe_sinteger_product_norm_lower_bound F S m hm0
      rw [← localSize_diagonal F S] at hl
      change 1 ≤ localSize F S (sIntegerDiagonal F S m) at hl
      rw [hm] at hl
      exact (not_lt_of_ge hl) hx
    apply Subtype.ext
    simpa [hm0] using hm.symm
  · rintro rfl
    rw [show ((0 : G) : SLocalProduct F S) = 0 from rfl, localSize_zero]
    norm_num

theorem probe_additive_box_rows_finite (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (N : ℝ)
    (K : Set (SLocalProduct F S)) (hK : IsCompact K) :
    (ProbeAdditive.boxRows F S N K).Finite := by
  let G := (sIntegerDiagonal F S).toAddMonoidHom.range
  let L := (fun x => ProbeAdditive.balancedDilation F S N * x) '' K
  have hL : IsCompact L := hK.image (continuous_const.mul continuous_id)
  have hG : IsDiscrete (G : Set (SLocalProduct F S)) := diagonal_discrete F S
  have hfinite : (L ∩ (G : Set (SLocalProduct F S))).Finite :=
    (hL.inter_right (G.isClosed_of_isDiscrete hG)).finite (hG.mono Set.inter_subset_right)
  have hf := hfinite.preimage (diagonal_injective F S).injOn
  change (ProbeAdditive.boxRows F S N K).Finite
  apply hf.subset
  intro m hm
  exact ⟨hm, ⟨m, rfl⟩⟩

open scoped ComplexConjugate

theorem probe_additive_row_box_sieve (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : (v : ↥S) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v)) (htrace : ProbeAdditive.TraceCompatible F S e)
    (K : Set (SLocalProduct F S)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N V : ℝ), 1 ≤ N → 1 ≤ V →
      ∀ (p : ProbeSeparation.Presentation F S)
        (P : Finset (ProbeSeparation.ReducedPair F S)),
        (∀ α ∈ P, ProbeSeparation.denominatorNorm F α ≤ V) →
        (let rows := (probe_additive_box_rows_finite F S N K hK).toFinset
         (∀ b : ↥P → ℂ,
           (∑ m : ↥rows, ‖∑ α : ↥P, b α * ProbeAdditive.phase F S e
             (sLocalDiagonal F S ((m.val : F) * ProbeSeparation.value F p α.val))‖ ^ 2) ≤
             C * (N + V ^ 2) * ∑ α : ↥P, ‖b α‖ ^ 2) ∧
         (∀ a : ↥rows → ℂ,
           (∑ α : ↥P, ‖∑ m : ↥rows, a m * ProbeAdditive.phase F S e
             (sLocalDiagonal F S (-((m.val : F) * ProbeSeparation.value F p α.val)))‖ ^ 2) ≤
             C * (N + V ^ 2) * ∑ m : ↥rows, ‖a m‖ ^ 2)) := by
  suffices hforward : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N V : ℝ), 1 ≤ N → 1 ≤ V →
      ∀ (p : ProbeSeparation.Presentation F S)
        (P : Finset (ProbeSeparation.ReducedPair F S)),
        (∀ α ∈ P, ProbeSeparation.denominatorNorm F α ≤ V) →
        (let rows := (probe_additive_box_rows_finite F S N K hK).toFinset
         ∀ b : ↥P → ℂ,
           (∑ m : ↥rows, ‖∑ α : ↥P, b α * ProbeAdditive.phase F S e
             (sLocalDiagonal F S ((m.val : F) * ProbeSeparation.value F p α.val))‖ ^ 2) ≤
             C * (N + V ^ 2) * ∑ α : ↥P, ‖b α‖ ^ 2) by
    obtain ⟨C, hC, hforward⟩ := hforward
    refine ⟨C, hC, ?_⟩
    intro N V hN hV p P hP
    let rows := (probe_additive_box_rows_finite F S N K hK).toFinset
    let A : Matrix (↥rows) (↥P) ℂ :=
      fun m α => ProbeAdditive.phase F S e
        (sLocalDiagonal F S ((m.val : F) * ProbeSeparation.value F p α.val))
    have hB : 0 ≤ C * (N + V ^ 2) := mul_nonneg hC (by nlinarith [sq_nonneg V])
    have hrow : ∀ b : ↥P → ℂ,
        (∑ m : ↥rows, ‖∑ α : ↥P, b α * A m α‖ ^ 2) ≤
          C * (N + V ^ 2) * ∑ α : ↥P, ‖b α‖ ^ 2 := by
      simpa only [A, rows] using hforward N V hN hV p P hP
    dsimp only
    constructor
    · exact hrow
    · intro a
      have hd := ProbeAdditive.matrix_dual A (C * (N + V ^ 2)) hB hrow a
      convert hd using 1
      apply Finset.sum_congr rfl
      intro α hα
      apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
      apply Finset.sum_congr rfl
      intro m hm
      congr 1
      simpa only [A, map_neg] using
        (ProbeAdditive.phase_neg F S e
          (sLocalDiagonal F S ((m.val : F) * ProbeSeparation.value F p α.val)))
  obtain ⟨C, hC, hmajorant⟩ := ProbeAdditiveGramBounds.arithmetic_majorant_gram
    F ζ12 hζ12 S e he (ProbeAdditive.phase F S e) (fun x => rfl)
    htrace (ProbeAdditive.balancedDilation F S) (fun N => rfl) K hK
  refine ⟨C, hC, ?_⟩
  intro N V hN hV p P hP
  obtain ⟨Φ, hcont, hpos, hmajor, hgrams⟩ := hmajorant N V hN hV
  obtain ⟨G, hGram, hkernel⟩ := hgrams p P hP
  let rows := (probe_additive_box_rows_finite F S N K hK).toFinset
  let A : ProbeSeparation.Integers F S → ↥P → ℂ := fun m α =>
    ProbeAdditive.phase F S e
      (sLocalDiagonal F S ((m : F) * ProbeSeparation.value F p α.val))
  let w : ProbeSeparation.Integers F S → ℝ := fun m =>
    Φ (sLocalDiagonal F S (m : F))
  have hB : 0 ≤ C * (N + V ^ 2) :=
    mul_nonneg hC (by nlinarith [sq_nonneg V])
  dsimp only
  intro b
  have hh := ProbeAdditiveGramBounds.weighted_schur_bound rows A w G
    (C * (N + V ^ 2)) hB (fun m => hpos _)
    (fun m hm => hmajor _ (by
      change m ∈ ProbeAdditive.boxRows F S N K
      simpa only [rows, Set.Finite.mem_toFinset] using hm))
    hGram hkernel b
  rw [← Finset.sum_coe_sort rows] at hh
  exact hh

end
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.ModulatedGramSymmetry
section






namespace DedekindZetaZeroFree.ProbeAdditiveGramBounds
noncomputable section
open scoped Classical NumberField ComplexConjugate
open IsDedekindDomain NumberField

theorem trace_phase_continuous
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v))
    (χ : SLocalProduct F S → ℂ)
    (hχ : ∀ x, χ x =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((∑ v : InfinitePlace F, 2 *
          (InfinitePlace.Completion.extensionEmbedding v (x.1 v)).re) : ℂ)) *
        ∏ v : S, (e v (x.2 v) : ℂ)) : Continuous χ := by
  have hfun : χ = fun x =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((∑ v : InfinitePlace F, 2 *
          (InfinitePlace.Completion.extensionEmbedding v (x.1 v)).re) : ℂ)) *
        ∏ v : S, (e v (x.2 v) : ℂ) := funext hχ
  rw [hfun]
  have harch (v : InfinitePlace F) :
      Continuous (fun x : SLocalProduct F S =>
        InfinitePlace.Completion.extensionEmbedding v (x.1 v)) :=
    (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous.comp
      ((continuous_apply v).comp continuous_fst)
  fun_prop

end
end DedekindZetaZeroFree.ProbeAdditiveGramBounds

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.TracePhaseUniqueness
section







namespace DedekindZetaZeroFree.TateSLocalComparison
noncomputable section
open scoped Classical NumberField BigOperators
open NumberField IsDedekindDomain MeasureTheory

variable (F : Type) [Field F] [NumberField F]

private theorem archPhase_eq_archTraceCharacter_product (A : SArithmeticData F)
    (x : InfiniteAdeleRing F) :
    ProbeAdditive.archPhase F x = ∏ w, (archTraceCharacter w (x w) : ℂ) := by
  simp only [archTraceCharacter_of_isComplex _ (A.complex_place _), Circle.coe_exp,
    InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
  rw [ProbeAdditive.archPhase, ← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_ofNat]
  apply Finset.sum_congr rfl
  intro w hw
  ring

private theorem archPhase_diagonal (A : SArithmeticData F) (t : F) :
    ProbeAdditive.archPhase F (sLocalDiagonal F A.Sf t).1 =
      ∏ w : InfinitePlace F, (archTraceCharacter w (algebraMap F w.Completion t) : ℂ) := by
  rw [archPhase_eq_archTraceCharacter_product F A]
  apply Finset.prod_congr rfl
  intro w hw
  rw [sLocalDiagonal_infinite]

private theorem sLocalTraceCharacter_sIntegerDiagonal_eq_one
    (S : Finset (HeightOneSpectrum (𝓞 F))) (t : sIntegerRing F S) :
    sLocalTraceCharacter F S (sIntegerDiagonal F S t) = 1 := by

  have hfinite : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      localFiniteCharacter F v (algebraMap F (v.adicCompletion F) (t : F)) = 1 :=
    fun v hv =>
      localFiniteCharacter_eq_one_of_mem_integers F v _
        ((mem_sIntegerRing_iff F S (t : F)).1 t.2 v hv)

  have hsub : Function.mulSupport
      (fun v : HeightOneSpectrum (𝓞 F) =>
        localFiniteCharacter F v (algebraMap F (v.adicCompletion F) (t : F)))
      ⊆ (S : Set (HeightOneSpectrum (𝓞 F))) :=
    Function.mulSupport_subset_iff'.2 fun v hv => hfinite v hv
  have hfin :
      (∏ᶠ v : HeightOneSpectrum (𝓞 F),
        localFiniteCharacter F v (algebraMap F (v.adicCompletion F) (t : F))) =
      ∏ v ∈ S, localFiniteCharacter F v (algebraMap F (v.adicCompletion F) (t : F)) :=
    finprod_eq_prod_of_mulSupport_subset _ hsub
  have hcoe :
      (∏ v : S, localFiniteCharacter F v.1 (algebraMap F (v.1.adicCompletion F) (t : F))) =
      ∏ v ∈ S, localFiniteCharacter F v (algebraMap F (v.adicCompletion F) (t : F)) :=
    (Finset.prod_subtype S (fun _ => Iff.rfl)
      (fun w => localFiniteCharacter F w (algebraMap F (w.adicCompletion F) (t : F)))).symm
  have hdiag := traceCharacter_diagonal_product_formula F (t : F)
  rw [sLocalTraceCharacter_apply]
  simp only [sIntegerDiagonal_apply, sLocalDiagonal_infinite, sLocalDiagonal_finite]
  rw [hcoe, ← hfin]
  exact hdiag

theorem compatible_phase_eq_trace (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v))
    (htrace : ProbeAdditive.TraceCompatible F A.Sf e) :
    ∀ x, ProbeAdditive.phase F A.Sf e x = (sLocalTraceCharacter F A.Sf x : ℂ) := by
  let f (y : (w : ↥A.Sf) → w.val.adicCompletion F) : ℂ := ∏ w, (e w (y w) : ℂ)
  let g (y : (w : ↥A.Sf) → w.val.adicCompletion F) : ℂ :=
    ∏ w, (localFiniteCharacter F w.val (y w) : ℂ)
  have hf : Continuous f := by
    apply continuous_finsetProd
    intro w hw
    exact continuous_subtype_val.comp ((he w).comp (continuous_apply w))
  have hg : Continuous g := by
    apply continuous_finsetProd
    intro w hw
    exact continuous_subtype_val.comp
      ((continuous_localFiniteCharacter F w.val).comp (continuous_apply w))
  have heq : f = g := (PoissonSFiniteDensity.diagonal_denseRange F A.Sf).equalizer hf hg (by
    funext r
    have hp := htrace r
    have hc := congrArg (fun z : Circle => (z : ℂ))
      (sLocalTraceCharacter_sIntegerDiagonal_eq_one F A.Sf r)
    simp only [ProbeAdditive.TraceCompatible, ProbeAdditive.phase, sIntegerDiagonal_apply] at hp
    change ProbeAdditive.archPhase F (sLocalDiagonal F A.Sf (r : F)).1 *
      f (fun w => algebraMap F (w.val.adicCompletion F) (r : F)) = 1 at hp
    rw [sLocalTraceCharacter_apply] at hc
    simp only [sIntegerDiagonal_apply, sLocalDiagonal_infinite, sLocalDiagonal_finite] at hc
    change Circle.coeHom (∏ w : InfinitePlace F,
        archTraceCharacter w (algebraMap F w.Completion (r : F))) *
      Circle.coeHom (∏ w : ↥A.Sf,
        localFiniteCharacter F w.val (algebraMap F (w.val.adicCompletion F) (r : F))) = 1 at hc
    rw [map_prod, map_prod] at hc
    change (∏ w : InfinitePlace F,
        (archTraceCharacter w (algebraMap F w.Completion (r : F)) : ℂ)) *
      g (fun w => algebraMap F (w.val.adicCompletion F) (r : F)) = 1 at hc
    rw [← archPhase_diagonal F A] at hc
    have hn : ProbeAdditive.archPhase F (sLocalDiagonal F A.Sf (r : F)).1 ≠ 0 :=
      Complex.exp_ne_zero _
    exact mul_left_cancel₀ hn (hp.trans hc.symm))
  have hloc : ∀ (v : ↥A.Sf) (x : v.val.adicCompletion F),
      e v x = localFiniteCharacter F v.val x := by
    intro v x
    let y : (w : ↥A.Sf) → w.val.adicCompletion F := Pi.single v x
    have h := congr_fun heq y
    have prod_single (e' : (w : ↥A.Sf) → AddChar (w.val.adicCompletion F) Circle) :
        (∏ w : ↥A.Sf, (e' w (y w) : ℂ)) = (e' v x : ℂ) := by
      rw [Finset.prod_eq_single v]
      · simp [y]
      · intro w hw hwv
        simp [y, Pi.single_eq_of_ne hwv]
      · simp
    change (∏ w : ↥A.Sf, (e w (y w) : ℂ)) =
      (∏ w : ↥A.Sf, (localFiniteCharacter F w.val (y w) : ℂ)) at h
    rw [prod_single e, prod_single (fun w => localFiniteCharacter F w.val)] at h
    exact Circle.coe_injective h
  intro x
  have hcoe : (((∏ v : InfinitePlace F, archTraceCharacter v (x.1 v)) *
      (∏ v : ↥A.Sf, localFiniteCharacter F v.val (x.2 v)) : Circle) : ℂ) =
      (∏ v : InfinitePlace F, (archTraceCharacter v (x.1 v) : ℂ)) *
        (∏ v : ↥A.Sf, (localFiniteCharacter F v.val (x.2 v) : ℂ)) := by
    change Circle.coeHom (∏ v : InfinitePlace F, archTraceCharacter v (x.1 v)) *
      Circle.coeHom (∏ v : ↥A.Sf, localFiniteCharacter F v.val (x.2 v)) = _
    rw [map_prod, map_prod]
    rfl
  rw [ProbeAdditive.phase, sLocalTraceCharacter_apply, hcoe,
    ← archPhase_eq_archTraceCharacter_product F A x.1]
  congr 1
  apply Finset.prod_congr rfl
  intro v hv
  rw [hloc]

end
end DedekindZetaZeroFree.TateSLocalComparison

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Conductors.BalancedIdealSections
section








namespace DedekindZetaZeroFree
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain

namespace SArithmeticData

def localToAdditive {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (x : A.G) : SLocalProduct F A.Sf :=
  (fun w => (x.1 w : w.Completion), fun v => (x.2 v : v.val.adicCompletion F))

theorem localToAdditive_radialSection {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (T : ℝ) (hT : 0 < T) :
    A.localToAdditive (A.radialSection T hT) =
      ProbeAdditive.balancedDilation F A.Sf T := by
  have hd : Module.finrank ℚ F = 2 * InfinitePlace.nrComplexPlaces F := by
    have hreal := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by decide : 2 < 12) A.primitive_zeta12
    simpa [hreal] using (InfinitePlace.card_add_two_mul_card_eq_rank (K := F)).symm
  apply Prod.ext
  · change (fun w => ((A.radialSection T hT).1 w : w.Completion)) = _
    apply (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective
    change (InfiniteAdeleRing.ringEquiv_mixedSpace F) _ =
      (InfiniteAdeleRing.ringEquiv_mixedSpace F)
        ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
          (T ^ (1 / (Module.finrank ℚ F : ℝ)) • (1 : mixedEmbedding.mixedSpace F)))
    rw [RingEquiv.apply_symm_apply]
    apply Prod.ext
    · funext v
      exact False.elim ((InfinitePlace.not_isReal_iff_isComplex.mpr (A.complex_place v.val)) v.property)
    · funext v
      change InfinitePlace.Completion.ringEquivComplexOfIsComplex v.property
        ((A.radialSection T hT).1 v.val : v.val.Completion) = _
      simp [radialSection, hd]
  · rfl

structure BalancedIdealSection {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (B : Subgroup A.V) (K_bal : Set A.G) where
  generator : A.Exterior → A.R
  fieldUnit : A.Exterior → Fˣ
  generates : ∀ I : A.Exterior, A.Generates I (generator I)
  fieldUnit_coe : ∀ I : A.Exterior, (fieldUnit I : F) = (generator I : F)
  allowed : ∀ I : A.Exterior, A.IsAllowed B (fieldUnit I)
  balanced : ∀ I : A.Exterior,
    A.diagonal (fieldUnit I) /
      A.radialSection (A.exteriorNorm I) (A.exteriorNorm_pos I) ∈ K_bal

theorem balanced_ideal_section_injective {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (B : Subgroup A.V) (K_bal : Set A.G)
    (s : A.BalancedIdealSection B K_bal) : Function.Injective s.generator := by
  intro I J h
  apply A.exteriorIdealEquiv.injective
  apply Subtype.ext
  rw [A.exteriorIdealEquiv_apply, A.exteriorIdealEquiv_apply,
    ← (s.generates I).2, ← (s.generates J).2, h]

def balancedDyadicBox {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (K_bal : Set A.G) : Set (SLocalProduct F A.Sf) :=
  (fun p : ℝ × A.G =>
    ProbeAdditive.balancedDilation F A.Sf p.1 * A.localToAdditive p.2) ''
      (Set.Icc (1 / 2 : ℝ) 1 ×ˢ K_bal)

def balancedDyadicIdeals {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (X : ℝ) : Set A.Exterior :=
  {I | X / 2 < A.exteriorNorm I ∧ A.exteriorNorm I ≤ X}

private theorem continuous_localToAdditive {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) : Continuous A.localToAdditive := by
  unfold localToAdditive
  apply Continuous.prodMk
  · apply continuous_pi
    intro w
    exact Units.continuous_val.comp ((continuous_apply w).comp continuous_fst)
  · apply continuous_pi
    intro v
    exact Units.continuous_val.comp ((continuous_apply v).comp continuous_snd)

private theorem localToAdditive_mul {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (x y : A.G) :
    A.localToAdditive (x * y) = A.localToAdditive x * A.localToAdditive y := by
  ext w <;> rfl

private theorem localToAdditive_diagonal {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (a : Fˣ) :
    A.localToAdditive (A.diagonal a) = sLocalDiagonal F A.Sf (a : F) := by
  ext w <;> rfl

private theorem balancedDyadicBox_compact {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (K_bal : Set A.G) (hK : IsCompact K_bal) :
    IsCompact (A.balancedDyadicBox K_bal) := by
  apply (isCompact_Icc.prod hK).image_of_continuousOn
  have hrad : ContinuousOn (fun t : ℝ => ProbeAdditive.balancedDilation F A.Sf t)
      (Set.Icc (1 / 2 : ℝ) 1) := by
    have hc := A.continuous_localToAdditive.comp A.continuous_radialSection
    have hp : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, 0 < t := by
      intro t ht
      linarith [ht.1]
    apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (fun t : Set.Icc (1 / 2 : ℝ) 1 =>
      ProbeAdditive.balancedDilation F A.Sf t.val)
    have hsub : Continuous (fun t : Set.Icc (1 / 2 : ℝ) 1 =>
        (⟨t.val, hp t.val t.property⟩ : {t : ℝ // 0 < t})) :=
      continuous_subtype_val.subtype_mk _
    simpa only [Function.comp_def, Set.domRestrict, A.localToAdditive_radialSection] using hc.comp hsub
  exact (hrad.comp continuousOn_fst
    (show Set.MapsTo Prod.fst (Set.Icc (1 / 2 : ℝ) 1 ×ˢ K_bal) (Set.Icc (1 / 2 : ℝ) 1)
      from fun _ hp => hp.1)).mul
    (A.continuous_localToAdditive.continuousOn.comp continuousOn_snd
      (show Set.MapsTo Prod.snd (Set.Icc (1 / 2 : ℝ) 1 ×ˢ K_bal) Set.univ
        from fun _ _ => Set.mem_univ _))

private theorem balanced_generator_row {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (B : Subgroup A.V) (K_bal : Set A.G)
    (s : A.BalancedIdealSection B K_bal) (X : ℝ) (hX : 0 < X)
    (I : A.Exterior) (hI : I ∈ A.balancedDyadicIdeals X) :
    s.generator I ∈ ProbeAdditive.boxRows F A.Sf X (A.balancedDyadicBox K_bal) := by
  let N := A.exteriorNorm I
  let hN := A.exteriorNorm_pos I
  let t := N / X
  have ht : 0 < t := div_pos hN hX
  let k := A.diagonal (s.fieldUnit I) / A.radialSection N hN
  have hk : k ∈ K_bal := s.balanced I
  have htI : t ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    constructor
    · apply (le_div_iff₀ hX).mpr
      have := hI.1
      dsimp [N]
      linarith
    · exact (div_le_one hX).mpr hI.2
  change sLocalDiagonal F A.Sf (s.generator I : F) ∈
    (fun x => ProbeAdditive.balancedDilation F A.Sf X * x) '' A.balancedDyadicBox K_bal
  refine ⟨ProbeAdditive.balancedDilation F A.Sf t * A.localToAdditive k,
    ⟨(t, k), ⟨htI, hk⟩, rfl⟩, ?_⟩
  dsimp only
  rw [← A.localToAdditive_radialSection X hX,
    ← A.localToAdditive_radialSection t ht, ← A.localToAdditive_mul,
    ← A.localToAdditive_mul, ← mul_assoc, ← A.radialSection_mul]
  have hprod : X * t = N := by dsimp [t]; field_simp
  have hmul : A.radialSection (X * t) (mul_pos hX ht) * k =
      A.diagonal (s.fieldUnit I) := by
    simp only [hprod]
    dsimp [k]
    exact mul_div_cancel _ _
  rw [hmul, A.localToAdditive_diagonal, s.fieldUnit_coe]

theorem detector_balanced_ideal_section {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (B : Subgroup A.V) (K_bal : Set A.G)
    (hK : IsCompact K_bal) (s : A.BalancedIdealSection B K_bal) :
    IsCompact (A.balancedDyadicBox K_bal) ∧
    Function.Injective s.generator ∧
    (∀ X : ℝ, 1 ≤ X →
      (A.balancedDyadicIdeals X).Finite ∧
      Set.MapsTo s.generator (A.balancedDyadicIdeals X)
        (ProbeAdditive.boxRows F A.Sf X (A.balancedDyadicBox K_bal))) ∧
    (∀ I : A.Exterior, A.exteriorNorm I = 1 →
      s.generator I ∈ ProbeAdditive.boxRows F A.Sf 1 (A.balancedDyadicBox K_bal)) := by
  have hc := A.balancedDyadicBox_compact K_bal hK
  have hi := A.balanced_ideal_section_injective B K_bal s
  refine ⟨hc, hi, ?_, ?_⟩
  · intro X hX
    have hm : Set.MapsTo s.generator (A.balancedDyadicIdeals X)
        (ProbeAdditive.boxRows F A.Sf X (A.balancedDyadicBox K_bal)) := by
      intro I hI
      exact A.balanced_generator_row B K_bal s X (by linarith) I hI
    refine ⟨?_, hm⟩
    exact (probe_additive_box_rows_finite F A.Sf X (A.balancedDyadicBox K_bal) hc).of_injOn
      hm hi.injOn
  · intro I hI
    apply A.balanced_generator_row B K_bal s 1 (by norm_num) I
    change 1 / 2 < A.exteriorNorm I ∧ A.exteriorNorm I ≤ 1
    rw [hI]
    norm_num

def balancedTransportCoeff {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (B : Subgroup A.V) (K_bal : Set A.G)
    (s : A.BalancedIdealSection B K_bal) (T : Finset A.Exterior)
    (a : A.Exterior → ℂ) (m : A.R) : ℂ :=
  if h : ∃ I : A.Exterior, I ∈ T ∧ s.generator I = m then a (Classical.choose h) else 0

theorem balancedTransportCoeff_generator {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (B : Subgroup A.V) (K_bal : Set A.G)
    (s : A.BalancedIdealSection B K_bal) (T : Finset A.Exterior)
    (a : A.Exterior → ℂ) (I : A.Exterior) (hI : I ∈ T) :
    A.balancedTransportCoeff B K_bal s T a (s.generator I) = a I := by
  have h : ∃ J : A.Exterior, J ∈ T ∧ s.generator J = s.generator I := ⟨I, hI, rfl⟩
  rw [balancedTransportCoeff, dif_pos h]
  congr 1
  exact A.balanced_ideal_section_injective B K_bal s (Classical.choose_spec h).2

theorem balancedTransportCoeff_zero {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (B : Subgroup A.V) (K_bal : Set A.G)
    (s : A.BalancedIdealSection B K_bal) (T : Finset A.Exterior)
    (a : A.Exterior → ℂ) (m : A.R) (hm : m ∉ T.image s.generator) :
    A.balancedTransportCoeff B K_bal s T a m = 0 := by
  apply dif_neg
  rintro ⟨I, hI, h⟩
  exact hm (Finset.mem_image.mpr ⟨I, hI, h⟩)

theorem balanced_ideal_section_energy {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (B : Subgroup A.V) (K_bal : Set A.G)
    (hK : IsCompact K_bal) (s : A.BalancedIdealSection B K_bal)
    (X : ℝ) (hX : 1 ≤ X) (T : Finset A.Exterior)
    (hT : ∀ I ∈ T, I ∈ A.balancedDyadicIdeals X) (a : A.Exterior → ℂ) :
    let rows := (probe_additive_box_rows_finite F A.Sf X
      (A.balancedDyadicBox K_bal) (detector_balanced_ideal_section A B K_bal hK s).1).toFinset
    T.image s.generator ⊆ rows ∧
      (∑ m ∈ rows, ‖A.balancedTransportCoeff B K_bal s T a m‖ ^ 2) =
        ∑ I ∈ T, ‖a I‖ ^ 2 := by
  dsimp only
  let rows := (probe_additive_box_rows_finite F A.Sf X
    (A.balancedDyadicBox K_bal) (detector_balanced_ideal_section A B K_bal hK s).1).toFinset
  have hsub : T.image s.generator ⊆ rows := by
    intro m hm
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hm
    apply Set.Finite.mem_toFinset _ |>.mpr
    exact (detector_balanced_ideal_section A B K_bal hK s).2.2.1 X hX |>.2 (hT I hI)
  refine ⟨hsub, ?_⟩
  calc
    _ = ∑ m ∈ T.image s.generator, ‖A.balancedTransportCoeff B K_bal s T a m‖ ^ 2 := by
      symm
      apply Finset.sum_subset hsub
      intro m hm hnot
      rw [A.balancedTransportCoeff_zero B K_bal s T a m hnot]
      simp
    _ = ∑ I ∈ T, ‖A.balancedTransportCoeff B K_bal s T a (s.generator I)‖ ^ 2 := by
      apply Finset.sum_image
      intro I hI J hJ h
      exact A.balanced_ideal_section_injective B K_bal s h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro I hI
      rw [A.balancedTransportCoeff_generator B K_bal s T a I hI]

end SArithmeticData
end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.CodifferentTraceDuality
section







namespace DedekindZetaZeroFree.CodifferentResidueSieve
noncomputable section
set_option maxHeartbeats 1500000
open scoped Classical NumberField
open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

def different (A : SArithmeticData F) : Ideal A.R :=
  Ideal.map (algebraMap (𝓞 F) A.R) (differentIdeal ℤ (𝓞 F))

def codifferent (A : SArithmeticData F) : Set F :=
  {x | ∀ d : A.R, d ∈ different A → (d : F) * x ∈ A.R}

def denominatorScale (A : SArithmeticData F) : ℝ :=
  max 1 (Nat.card (A.R ⧸ different A) : ℝ)

def finiteTrace (A : SArithmeticData F) :
    (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle :=
  fun v => ResidueTrace.localTraceCharacter v.val

def phase (A : SArithmeticData F) (x : F) : ℂ :=
  ProbeAdditive.phase F A.Sf (finiteTrace A) (sLocalDiagonal F A.Sf x)

structure TraceDualData (A : SArithmeticData F) : Prop where
  continuous : ∀ v, Continuous (finiteTrace A v)
  compatible : ProbeAdditive.TraceCompatible F A.Sf (finiteTrace A)
  different_nonzero : different A ≠ ⊥
  dual : ∀ x : F, (∀ m : A.R, phase A (x * (m : F)) = 1) ↔ x ∈ codifferent A
  residue : ∀ (δ : A.R), δ ≠ 0 → Ideal.span {δ} = different A →
    ∀ (q : Ideal A.R) [Fintype (A.R ⧸ q)] (a : A.R),
      a ≠ 0 → Ideal.span {a} = q →
      ∃ psi : AddChar (A.R ⧸ q) ℂ, psi.IsPrimitive ∧
        ∀ m : A.R, psi (Ideal.Quotient.mk q m) =
          phase A (-((m : F) / ((δ : F) * (a : F))))

theorem localTraceCharacter_eq_localFiniteCharacter (v : HeightOneSpectrum (𝓞 F)) :
    ResidueTrace.localTraceCharacter v = localFiniteCharacter F v := by
  letI (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
  have hp : ResidueTrace.rationalPrimeBelow v = PlaceTraceAdapter.prime F v := by
    apply Subtype.ext
    change ringChar (𝓞 F ⧸ v.asIdeal) = _
    apply CharP.ringChar_of_prime_eq_zero (PlaceTraceAdapter.prime F v).2
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have h : ((PlaceTraceAdapter.prime F v).1 : 𝓞 ℚ) ∈
        (PlaceTraceAdapter.rationalPlace F v).asIdeal := by
      have hh := (Rat.HeightOneSpectrum.natGenerator_dvd_iff
        (PlaceTraceAdapter.rationalPlace F v) (n := (PlaceTraceAdapter.prime F v).1)).mp
        (dvd_refl _)
      rw [Ideal.mem_map_iff_of_surjective _
        (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).surjective] at hh
      obtain ⟨x, hx, he⟩ := hh
      have he' : x = ((PlaceTraceAdapter.prime F v).1 : 𝓞 ℚ) :=
        (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).injective (by simpa using he)
      exact he' ▸ hx
    have h' : algebraMap (𝓞 ℚ) (𝓞 F)
        ((PlaceTraceAdapter.prime F v).1 : 𝓞 ℚ) ∈ v.asIdeal := h
    simpa using h'
  have hgeneral (p : Nat.Primes) (m : ℚ_[p] →+* v.adicCompletion F)
      (hmc : Continuous m)
      (hmq : ∀ q : ℚ, m (q : ℚ_[p]) =
        algebraMap F (v.adicCompletion F) (algebraMap ℚ F q))
      (hp : p = PlaceTraceAdapter.prime F v) :
      (letI := m.toAlgebra
       (rationalPadicCharacter p).compAddMonoidHom
        (Algebra.trace ℚ_[p] (v.adicCompletion F)).toAddMonoidHom) =
          localFiniteCharacter F v := by
    subst p
    have hmap : m = PlaceTraceAdapter.padicMap F v := by
      apply DFunLike.coe_injective
      apply (Padic.denseRange_ratCast (PlaceTraceAdapter.prime F v)).equalizer hmc
      · letI : Algebra ℚ ((PlaceTraceAdapter.rationalPlace F v).adicCompletion ℚ) :=
          HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
        exact (finitePlaceAdicCompletionMap_continuous ℚ F _ _).comp
          (Rat.HeightOneSpectrum.adicCompletion.padicEquiv
            (PlaceTraceAdapter.rationalPlace F v)).symm.continuous
      · funext q
        exact (hmq q).trans (by simp [PlaceTraceAdapter.padicMap, map_ratCast])
    subst m
    rfl
  exact hgeneral _ _ (ResidueTrace.baseEmbedding_spec v).1
    (ResidueTrace.baseEmbedding_spec v).2 hp

theorem localTraceCharacter_eq_one_of_integral (v : HeightOneSpectrum (𝓞 F))
    (x : v.adicCompletion F) (hx : x ∈ v.adicCompletionIntegers F) :
    ResidueTrace.localTraceCharacter v x = 1 := by
  rw [localTraceCharacter_eq_localFiniteCharacter]
  change rationalPadicCharacter (PlaceTraceAdapter.prime F v)
    (PlaceTraceAdapter.trace F v x) = 1
  exact (rationalPadicCharacter_eq_one_iff _ _).mpr
    (PlaceTraceAdapter.trace_mem_padicIntegers F v x hx)

theorem archPhase_eq_trace (A : SArithmeticData F) (x : InfiniteAdeleRing F) :
    ProbeAdditive.archPhase F x = ∏ w, (archTraceCharacter w (x w) : ℂ) := by
  simp only [archTraceCharacter_of_isComplex _ (A.complex_place _), Circle.coe_exp,
    InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
  rw [ProbeAdditive.archPhase, ← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_ofNat]
  apply Finset.sum_congr rfl
  intro w hw
  ring

theorem phase_eq_fieldTraceCharacter (A : SArithmeticData F) (x : F) :
    phase A x = (A.fieldTraceCharacter x : ℂ) := by
  unfold phase ProbeAdditive.phase
  rw [archPhase_eq_trace A]
  change _ = Circle.coeHom (_ * _)
  rw [map_mul, map_prod, map_prod]
  rfl

theorem canonical_trace_compatible (A : SArithmeticData F) :
    ProbeAdditive.TraceCompatible F A.Sf (finiteTrace A) := by
  intro r
  have hout (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
      ResidueTrace.localTraceCharacter v
        (algebraMap F (v.adicCompletion F) (r : F)) = 1 := by
    apply localTraceCharacter_eq_one_of_integral
    rw [HeightOneSpectrum.mem_adicCompletionIntegers,
      HeightOneSpectrum.algebraMap_adicCompletion]
    simp only [Function.comp_apply, Algebra.algebraMap_self]
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact Set.integer_valuation_le_one _ _ r hv
  have hprod := finprod_eq_prod_of_mulSupport_subset
    (fun v : HeightOneSpectrum (𝓞 F) =>
      ResidueTrace.localTraceCharacter v (algebraMap F (v.adicCompletion F) (r : F)))
    (s := A.Sf) (by
      intro v hv
      by_contra hn
      exact hv (hout v hn))
  have hglobal := ResidueTrace.diagonal_product_formula (r : F)
  rw [hprod] at hglobal
  have heq := Finset.prod_coe_sort A.Sf (fun v : HeightOneSpectrum (𝓞 F) =>
    ResidueTrace.localTraceCharacter v (algebraMap F (v.adicCompletion F) (r : F)))
  have hc : A.fieldTraceCharacter (r : F) = 1 := by
    change (∏ w : InfinitePlace F, archTraceCharacter w (algebraMap F w.Completion (r : F))) *
      (∏ v : A.Sf, ResidueTrace.localTraceCharacter v.1
        (algebraMap F (v.1.adicCompletion F) (r : F))) = 1
    exact (congrArg (fun t : Circle =>
      (∏ w : InfinitePlace F, archTraceCharacter w (algebraMap F w.Completion (r : F))) * t)
      heq).trans hglobal
  rw [sIntegerDiagonal_apply]
  change phase A (r : F) = 1
  rw [phase_eq_fieldTraceCharacter, hc, Circle.coe_one]

theorem mem_codifferent_iff_of_span (A : SArithmeticData F) (δ : A.R)
    (hspan : Ideal.span {δ} = different A) (x : F) :
    x ∈ codifferent A ↔ (δ : F) * x ∈ A.R := by
  constructor
  · intro h
    exact h δ (hspan ▸ Ideal.subset_span (Set.mem_singleton δ))
  · intro h d hd
    rw [← hspan] at hd
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hd
    change (t : F) * (δ : F) * x ∈ A.R
    rw [mul_assoc]
    exact A.R.mul_mem t.property h

theorem residue_of_trace_dual (A : SArithmeticData F)
    (hdual : ∀ x : F, (∀ m : A.R, phase A (x * (m : F)) = 1) ↔ x ∈ codifferent A)
    (δ : A.R) (hδ : δ ≠ 0) (hspan : Ideal.span {δ} = different A)
    (q : Ideal A.R) (a : A.R) (ha : a ≠ 0) (hspanq : Ideal.span {a} = q) :
    ∃ psi : AddChar (A.R ⧸ q) ℂ, psi.IsPrimitive ∧
      ∀ m : A.R, psi (Ideal.Quotient.mk q m) =
        phase A (-((m : F) / ((δ : F) * (a : F)))) := by
  have hδF : (δ : F) ≠ 0 := by exact_mod_cast hδ
  have haF : (a : F) ≠ 0 := by exact_mod_cast ha
  let c : F := -((δ : F) * (a : F))⁻¹
  let e : AddChar A.R ℂ := Circle.coeHom.compAddChar
    (A.fieldTraceCharacter.compAddMonoidHom
      ((LinearMap.mulLeft F c).toAddMonoidHom.comp A.R.val.toAddMonoidHom))
  have he (m : A.R) : e m = phase A (c * (m : F)) := by
    exact (phase_eq_fieldTraceCharacter A _).symm
  have hc (m : A.R) : c * (m : F) = -((m : F) / ((δ : F) * (a : F))) := by
    dsimp [c]
    ring
  have hker (m : A.R) (hm : m ∈ q) : e m = 1 := by
    rw [← hspanq] at hm
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hm
    rw [he]
    have hmem : c * ((t * a : A.R) : F) ∈ codifferent A := by
      rw [mem_codifferent_iff_of_span A δ hspan]
      have hcalc : (δ : F) * (c * ((t * a : A.R) : F)) = -(t : F) := by
        dsimp [c]
        push_cast
        field_simp
        <;> ring
      rw [hcalc]
      exact A.R.neg_mem t.property
    simpa using ((hdual _).mpr hmem) (1 : A.R)
  let psi : AddChar (A.R ⧸ q) ℂ := AddChar.toAddMonoidHomEquiv.symm <|
    QuotientAddGroup.lift q.toAddSubgroup e.toAddMonoidHom (by
      intro m hm
      change Additive.ofMul (e m) = 0
      rw [hker m hm]
      rfl)
  have hpsi (m : A.R) : psi (Ideal.Quotient.mk q m) = e m := rfl
  refine ⟨psi, ?_, ?_⟩
  · intro k hk hshift
    obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective k
    have hall : ∀ t : A.R, phase A ((c * (m : F)) * (t : F)) = 1 := by
      intro t
      have h := DFunLike.congr_fun hshift (Ideal.Quotient.mk q t)
      simp only [AddChar.mulShift_apply, AddChar.one_apply, ← map_mul, hpsi, he] at h
      simpa only [Subalgebra.coe_mul, mul_assoc] using h
    have hmem := (mem_codifferent_iff_of_span A δ hspan _).mp ((hdual _).mp hall)
    have hcalc : (δ : F) * (c * (m : F)) = -((m : F) / (a : F)) := by
      dsimp [c]
      field_simp
      <;> ring
    rw [hcalc] at hmem
    let t : A.R := ⟨(m : F) / (a : F), by simpa using A.R.neg_mem hmem⟩
    apply hk
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← hspanq]
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨t, ?_⟩
    apply Subtype.ext
    change ((m : F) / (a : F)) * (a : F) = (m : F)
    exact div_mul_cancel₀ _ haF
  · intro m
    rw [hpsi, he, hc]

theorem codiff_global_test (A : SArithmeticData F) (x : F) :
    x ∈ codifferent A ↔ ∀ d : 𝓞 F, d ∈ differentIdeal ℤ (𝓞 F) → (d : F) * x ∈ A.R := by
  constructor
  · intro h d hd
    have hm := Ideal.mem_map_of_mem (algebraMap (𝓞 F) A.R) hd
    simpa only [Subalgebra.coe_algebraMap] using h _ hm
  · intro h d hd
    change d ∈ Ideal.map (algebraMap (𝓞 F) A.R) (differentIdeal ℤ (𝓞 F)) at hd
    induction hd using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨t, ht, rfl⟩ := hd
      simpa only [Subalgebra.coe_algebraMap] using h t ht
    | zero => simp
    | add d e hd he ihd ihe =>
      simpa only [Subalgebra.coe_add, add_mul] using A.R.add_mem ihd ihe
    | smul t d hd ih =>
      change (t : F) * (d : F) * x ∈ A.R
      rw [mul_assoc]
      exact A.R.mul_mem t.property ih

set_option backward.isDefEq.respectTransparency false in

theorem local_codiff_global_test (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    algebraMap F (v.adicCompletion F) x ∈ localCodifferent F v ↔
      ∀ d : 𝓞 F, d ∈ differentIdeal ℤ (𝓞 F) →
        algebraMap F (v.adicCompletion F) ((d : F) * x) ∈ v.adicCompletionIntegers F := by
  rw [localCodifferent_eq_inverse_different, Submodule.mem_div_iff_forall_mul_mem]
  have hone (y : v.adicCompletion F) :
      y ∈ (1 : Submodule (LocalConductor.target F v).valuationSubring (v.adicCompletion F)) ↔
        y ∈ v.adicCompletionIntegers F := by
    rw [Submodule.mem_one]
    change (∃ z : (LocalConductor.target F v).valuationSubring, (z : v.adicCompletion F) = y) ↔ _
    have hr := congrArg (fun s : Set (v.adicCompletion F) => y ∈ s)
      (LocalConductor.target_integerRing_eq F v)
    exact ⟨fun ⟨z,hz⟩ => hr.mp (hz ▸ z.property),
      fun hy => ⟨⟨y,hr.mpr hy⟩,rfl⟩⟩
  simp only [hone, IsLocalization.mem_coeSubmodule]
  have hdiff : localDifferent F v = Ideal.map (TraceBaseChange.integerMap F v) (differentIdeal ℤ (𝓞 F)) :=
    (TraceBaseChange.map_globalDifferent_eq_localDifferent F v).symm
  rw [hdiff]
  constructor
  · intro h d hd
    have hh := h _ ⟨TraceBaseChange.integerMap F v d,
      Ideal.mem_map_of_mem _ hd, rfl⟩
    simpa only [ValuationSubring.algebraMap_apply, TraceBaseChange.integerMap_coe, map_mul, mul_comm] using hh
  · intro h y hy
    obtain ⟨d, hd, rfl⟩ := hy
    induction hd using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨t, ht, rfl⟩ := hd
      simpa only [ValuationSubring.algebraMap_apply, TraceBaseChange.integerMap_coe, map_mul, mul_comm] using h t ht
    | zero => simp
    | add d e hd he ihd ihe =>
      simp only [map_add, mul_add] at *
      exact (v.adicCompletionIntegers F).toSubring.add_mem ihd ihe
    | smul t d hd ih =>
      simp only [ValuationSubring.algebraMap_apply] at ih ⊢
      change algebraMap F (v.adicCompletion F) x * ((t : v.adicCompletion F) * (d : v.adicCompletion F)) ∈ _
      rw [mul_left_comm]
      apply (v.adicCompletionIntegers F).toSubring.mul_mem _ ih
      exact (congrArg (fun s : Set (v.adicCompletion F) => (t : v.adicCompletion F) ∈ s)
        (LocalConductor.target_integerRing_eq F v)).mp t.property

theorem codiff_local_test (A : SArithmeticData F) (x : F) :
    x ∈ codifferent A ↔ ∀ v : HeightOneSpectrum (𝓞 F), v ∉ A.Sf →
      algebraMap F (v.adicCompletion F) x ∈ localCodifferent F v := by
  rw [codiff_global_test]
  simp only [local_codiff_global_test]
  constructor
  · intro h v hv d hd
    exact (mem_sIntegerRing_iff F A.Sf _).mp (h d hd) v hv
  · intro h d hd
    exact (mem_sIntegerRing_iff F A.Sf _).mpr (fun v hv => h v hv d hd)

private theorem integral_outside_support (x : F) (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∉ (HeightOneSpectrum.Support.finite (𝓞 F) x).toFinset) :
    algebraMap F (v.adicCompletion F) x ∈ v.adicCompletionIntegers F := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, HeightOneSpectrum.algebraMap_adicCompletion]
  simp only [Function.comp_apply, Algebra.algebraMap_self]
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  simpa only [Set.Finite.mem_toFinset, HeightOneSpectrum.Support, Set.mem_setOf_eq,
    not_lt, RingHom.id_apply] using hv

private theorem phase_outside_product (A : SArithmeticData F) (x : F) (m : A.R) :
    phase A (x * (m : F)) *
      ∏ v ∈ (HeightOneSpectrum.Support.finite (𝓞 F) x).toFinset \ A.Sf,
        (ResidueTrace.localTraceCharacter v
          (algebraMap F (v.adicCompletion F) (x * (m : F))) : ℂ) = 1 := by
  let T := (HeightOneSpectrum.Support.finite (𝓞 F) x).toFinset \ A.Sf
  let f (v : HeightOneSpectrum (𝓞 F)) : Circle :=
    ResidueTrace.localTraceCharacter v (algebraMap F (v.adicCompletion F) (x * (m : F)))
  have hf (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf ∪ T) : f v = 1 := by
    have hvs : v ∉ A.Sf := fun h => hv (Finset.mem_union.mpr (Or.inl h))
    have hvt : v ∉ (HeightOneSpectrum.Support.finite (𝓞 F) x).toFinset := by
      intro h
      apply hv
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨h,hvs⟩))
    apply localTraceCharacter_eq_one_of_integral
    rw [map_mul]
    exact (v.adicCompletionIntegers F).toSubring.mul_mem
      (integral_outside_support x v hvt)
      ((mem_sIntegerRing_iff F A.Sf _).mp m.property v hvs)
  have hprod := finprod_eq_prod_of_mulSupport_subset f
    (s := A.Sf ∪ T) (by
      intro v hv
      by_contra hn
      exact hv (hf v hn))
  have hg := ResidueTrace.diagonal_product_formula (x * (m : F))
  change (∏ w : InfinitePlace F, archTraceCharacter w (algebraMap F w.Completion (x * (m : F)))) *
    (∏ᶠ v, f v) = 1 at hg
  rw [hprod, Finset.prod_union (Finset.disjoint_sdiff)] at hg
  have hc := congrArg Circle.coeHom hg
  rw [map_mul, map_mul, map_prod, map_prod, map_prod, map_one] at hc
  unfold phase ProbeAdditive.phase
  rw [archPhase_eq_trace A]
  change ((∏ w : InfinitePlace F,
      (archTraceCharacter w (algebraMap F w.Completion (x * (m : F))) : ℂ)) *
    (∏ v : A.Sf, (f v.val : ℂ))) * (∏ v ∈ T, (f v : ℂ)) = 1
  rw [Finset.prod_coe_sort A.Sf (fun v => (f v : ℂ))]
  change (∏ w : InfinitePlace F,
    (archTraceCharacter w (algebraMap F w.Completion (x * (m : F))) : ℂ)) *
    ((∏ v ∈ A.Sf, (f v : ℂ)) * (∏ v ∈ T, (f v : ℂ))) = 1 at hc
  exact (mul_assoc _ _ _).trans hc

set_option backward.isDefEq.respectTransparency false in

theorem canonical_trace_dual (A : SArithmeticData F) (x : F) :
    (∀ m : A.R, phase A (x * (m : F)) = 1) ↔ x ∈ codifferent A := by
  let T := (HeightOneSpectrum.Support.finite (𝓞 F) x).toFinset \ A.Sf
  have hloc (v : HeightOneSpectrum (𝓞 F)) :
      algebraMap F (v.adicCompletion F) x ∈ localCodifferent F v ↔
        ∀ o : v.adicCompletionIntegers F, ResidueTrace.localTraceCharacter v
          (algebraMap F (v.adicCompletion F) x * (o : v.adicCompletion F)) = 1 := by
    change algebraMap F (v.adicCompletion F) x ∈
      (localCodifferent F v : Set (v.adicCompletion F)) ↔ _
    rw [← localIntegerAnnihilator_eq_codifferent]
    change (∀ a, a ∈ v.adicCompletionIntegers F → localFiniteCharacter F v
      (algebraMap F (v.adicCompletion F) x * a) = 1) ↔ _
    simp only [localTraceCharacter_eq_localFiniteCharacter]
    exact ⟨fun h o => h o o.property, fun h a ha => h ⟨a,ha⟩⟩
  rw [codiff_local_test]
  constructor
  · intro hphase
    let g (y : finiteIntegralAdeles F) : ℂ := ∏ v ∈ T,
      (ResidueTrace.localTraceCharacter v (algebraMap F (v.adicCompletion F) x *
        (y v : v.adicCompletion F)) : ℂ)
    have hg : Continuous g := by
      apply continuous_finsetProd
      intro v hv
      exact continuous_subtype_val.comp ((ResidueTrace.continuous_localTraceCharacter v).comp
        (continuous_const.mul (continuous_subtype_val.comp (continuous_apply v))))
    have heq : g = fun _ => 1 := (TraceBaseChange.integralProduct_dense F).equalizer hg
      continuous_const (by
        funext d
        have hh := phase_outside_product A x (algebraMap (𝓞 F) A.R d)
        rw [hphase, one_mul] at hh
        change g (integralDiagonal F d) = 1
        convert hh using 1
        apply Finset.prod_congr rfl
        intro v hv
        congr 2
        rw [map_mul, Subalgebra.coe_algebraMap]
        change algebraMap F (v.adicCompletion F) x *
          (algebraMap (𝓞 F) (v.adicCompletionIntegers F) d : v.adicCompletion F) = _
        rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
        rfl)
    intro v hv
    rw [hloc]
    intro o
    by_cases hvt : v ∈ T
    · have hh := congrFun heq (Pi.single v o)
      change (∏ w ∈ T, (ResidueTrace.localTraceCharacter w
        (algebraMap F (w.adicCompletion F) x *
          ((Pi.single v o : finiteIntegralAdeles F) w : w.adicCompletion F)) : ℂ)) = 1 at hh
      rw [Finset.prod_eq_single v] at hh
      · simp only [Pi.single_eq_same] at hh
        exact Subtype.ext hh
      · intro w hw hwv
        simp [Pi.single_eq_of_ne hwv]
      · exact fun hn => False.elim (hn hvt)
    · have hvs : v ∉ (HeightOneSpectrum.Support.finite (𝓞 F) x).toFinset := by
        intro h
        exact hvt (Finset.mem_sdiff.mpr ⟨h,hv⟩)
      exact localTraceCharacter_eq_one_of_integral v _
        ((v.adicCompletionIntegers F).toSubring.mul_mem
          (integral_outside_support x v hvs) o.property)
  · intro hlocal m
    have hh := phase_outside_product A x m
    have hp : (∏ v ∈ T, (ResidueTrace.localTraceCharacter v
      (algebraMap F (v.adicCompletion F) (x * (m : F))) : ℂ)) = 1 := by
      apply Finset.prod_eq_one
      intro v hv
      rw [map_mul]
      have hvs : v ∉ A.Sf := (Finset.mem_sdiff.mp hv).2
      have hm := (mem_sIntegerRing_iff F A.Sf _).mp m.property v hvs
      exact congrArg Circle.coeHom ((hloc v).mp (hlocal v hvs) ⟨_,hm⟩)
    rw [hp, mul_one] at hh
    exact hh

theorem canonical_trace_dual_data (A : SArithmeticData F) : TraceDualData A := by
  have hdual := canonical_trace_dual A
  refine ⟨?_, canonical_trace_compatible A, ?_, hdual, ?_⟩
  · intro v
    exact ResidueTrace.continuous_localTraceCharacter v.val
  · intro hbot
    have hne : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
    have hinj : Function.Injective (algebraMap (𝓞 F) A.R) := by
      intro x y hxy
      have h : ((algebraMap (𝓞 F) A.R x : A.R) : F) =
          ((algebraMap (𝓞 F) A.R y : A.R) : F) := by rw [hxy]
      simpa only [Subalgebra.coe_algebraMap] using
        (IsFractionRing.injective (𝓞 F) F h)
    exact hne ((Ideal.map_eq_bot_iff_of_injective hinj).mp hbot)
  · intro δ hδ hspan q _ a ha hspanq
    exact residue_of_trace_dual A hdual δ hδ hspan q a ha hspanq

end
end DedekindZetaZeroFree.CodifferentResidueSieve

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.DavenportHasse.PrimaryAngularNormPhases
section









section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.DHCubic.ResidueFields

noncomputable section

abbrev Residue (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) := 𝓞 F ⧸ v.asIdeal

instance residueField (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : Field (Residue F v) := Ideal.Quotient.field _

instance residueFintype (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : Fintype (Residue F v) := Fintype.ofFinite _

end
end DedekindZetaZeroFree.DHCubic.ResidueFields

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.DHCubic.ResidueFields

theorem exists_prime_below_exterior
    (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F]
    [Algebra E F] (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
    ∃ q : HeightOneSpectrum (𝓞 E), v.asIdeal.LiesOver q.asIdeal ∧
      q.asIdeal ⊔ Ideal.span {(6 : 𝓞 E)} = ⊤ := by
  let q : Ideal (𝓞 E) := v.asIdeal.under (𝓞 E)
  have hq_ne : q ≠ ⊥ := Ideal.IsIntegral.under_ne_bot (𝓞 E) v.ne_bot
  have hq_prime : q.IsPrime := Ideal.IsPrime.under (𝓞 E) v.asIdeal
  have hq_max : q.IsMaximal := Ideal.IsMaximal.under (𝓞 E) v.asIdeal
  refine ⟨⟨q, hq_prime, hq_ne⟩, ?_, ?_⟩
  · exact Ideal.over_under (A := 𝓞 E) v.asIdeal
  · by_contra h
    have heq : q = q ⊔ Ideal.span {(6 : 𝓞 E)} :=
      Ideal.IsMaximal.eq_of_le hq_max h le_sup_left
    have hle : Ideal.span {(6 : 𝓞 E)} ≤ q := heq ▸ le_sup_right
    have h6 : (6 : 𝓞 E) ∈ q := hle (Ideal.subset_span (by simp))
    have h6v : (6 : 𝓞 F) ∈ v.asIdeal := by
      have := (Ideal.mem_under (𝓞 E) v.asIdeal).mp h6
      simpa only [map_ofNat] using this
    exact hv (A.above_six v h6v)

end DedekindZetaZeroFree.DHCubic.ResidueFields

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.DHCubic.ResidueFields

theorem primary_power_div_sqrt_residue_card
    (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F]
    [IsCyclotomicExtension {3} ℚ E] [Algebra E F]
    (ι : E →+* ℂ) (v : HeightOneSpectrum (𝓞 F))
    (q : HeightOneSpectrum (𝓞 E)) (hq : v.asIdeal.LiesOver q.asIdeal)
    (hq6 : q.asIdeal ⊔ Ideal.span {(6 : 𝓞 E)} = ⊤) :
    letI := hq
    Eisenstein.ιR E ι
        (Eisenstein.primaryGenerator E (Eisenstein.q3 E q.asIdeal q.ne_bot hq6)) ^
          Module.finrank (Residue E q) (Residue F v) /
            (Real.sqrt (Fintype.card (Residue F v)) : ℂ) =
      if hI : Ideal.relNorm (𝓞 E) v.asIdeal ∈ Eisenstein.I3 E then
        Eisenstein.ιR E ι
            (Eisenstein.primaryGenerator E ⟨Ideal.relNorm (𝓞 E) v.asIdeal, hI⟩) /
          (‖Eisenstein.ιR E ι
            (Eisenstein.primaryGenerator E ⟨Ideal.relNorm (𝓞 E) v.asIdeal, hI⟩)‖ : ℂ)
      else 0 := by
  classical
  letI := hq
  let A := Eisenstein.q3 E q.asIdeal q.ne_bot hq6
  let f := Module.finrank (Residue E q) (Residue F v)
  have hrel : Ideal.relNorm (𝓞 E) v.asIdeal = q.asIdeal ^ f := by
    rw [Ideal.relNorm_eq_pow_of_isMaximal v.asIdeal q.asIdeal,
      Ideal.inertiaDeg_eq_of_isMaximal q.asIdeal v.asIdeal]
  have hI : Ideal.relNorm (𝓞 E) v.asIdeal ∈ Eisenstein.I3 E := by
    rw [hrel]
    exact (A ^ f).property
  rw [dif_pos hI]
  have hA : (⟨Ideal.relNorm (𝓞 E) v.asIdeal, hI⟩ : Eisenstein.I3 E) = A ^ f := by
    apply Subtype.ext
    exact hrel
  have hpow : ∀ n : ℕ, Eisenstein.primaryGenerator E (A ^ n) =
      Eisenstein.primaryGenerator E A ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ, ih]
  rw [hA, hpow, map_pow]
  have hn : ‖Eisenstein.ιR E ι (Eisenstein.primaryGenerator E A) ^ f‖ =
      Real.sqrt (Fintype.card (Residue F v)) := by
    have habs := Eisenstein.absNorm_span_eq_normSq E ι
      (Eisenstein.primaryGenerator E (A ^ f))
    rw [Eisenstein.span_primaryGenerator] at habs
    have hcard : Ideal.absNorm ((A ^ f : Eisenstein.I3 E) : Ideal (𝓞 E)) =
        Fintype.card (Residue F v) := by
      change Ideal.absNorm (q.asIdeal ^ f) = _
      rw [← hrel, Ideal.absNorm_relNorm]
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
      exact Nat.card_eq_fintype_card
    rw [hcard, hpow, map_pow, ← Complex.sq_norm] at habs
    rw [habs, Real.sqrt_sq (norm_nonneg _)]
  rw [hn]

end DedekindZetaZeroFree.DHCubic.ResidueFields

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace DedekindZetaZeroFree.DHCubic

noncomputable section

def angular (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

theorem angular_mul (x y : ℂ) : angular (x * y) = angular x * angular y := by
  rw [angular, angular, angular, norm_mul, Complex.ofReal_mul, div_mul_div_comm]

theorem angular_smul_ofReal (z : ℂ) {r : ℝ} (hr : 0 < r) :
    angular ((r : ℂ) * z) = angular z := by
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr
  rw [angular, angular]
  have hnorm : ‖(r : ℂ) * z‖ = r * ‖z‖ := by
    rw [norm_mul]
    congr 1
    exact_mod_cast (abs_of_pos hr : |r| = r)
  rw [hnorm, Complex.ofReal_mul]
  rw [mul_div_mul_left z (‖z‖ : ℂ) hrne]

theorem star_angular (z : ℂ) (hz : z ≠ 0) :
    star (angular z) = angular z ^ (-1 : ℤ) := by
  have hz' : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by
    simpa using norm_ne_zero_iff.mpr hz
  rw [angular, zpow_neg_one, Complex.star_def, map_div₀, Complex.conj_ofReal, inv_div]
  rw [div_eq_div_iff hz' hz]
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  ring

def lambdaBase (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ι : E →+* ℂ)
    (I : Ideal (𝓞 E)) : ℂ :=
  if hI : I ∈ Eisenstein.I3 E then
    angular (Eisenstein.ιR E ι (Eisenstein.primaryGenerator E ⟨I, hI⟩))
  else 0

theorem lambdaBase_mul (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ι : E →+* ℂ) (I J : Ideal (𝓞 E)) :
    lambdaBase E ι (I * J) = lambdaBase E ι I * lambdaBase E ι J := by
  have key : ∀ A B : Ideal (𝓞 E), A * B ∈ Eisenstein.I3 E → A ∈ Eisenstein.I3 E := by
    intro A B h
    rw [Eisenstein.mem_I3] at h ⊢
    have h' : ¬(A = ⊥ ∨ B = ⊥) := fun hc => h.1 (Ideal.mul_eq_bot.mpr hc)
    refine ⟨fun hA => h' (Or.inl hA), ?_⟩
    refine le_antisymm le_top ?_
    rw [← h.2]
    exact sup_le_sup_right (Ideal.mul_le_left (I := A) (J := B)) _
  by_cases hI : I ∈ Eisenstein.I3 E
  · by_cases hJ : J ∈ Eisenstein.I3 E
    · have hIJ : I * J ∈ Eisenstein.I3 E := (Eisenstein.I3 E).mul_mem hI hJ
      unfold lambdaBase
      rw [dif_pos hIJ, dif_pos hI, dif_pos hJ]
      have hsub : (⟨I, hI⟩ : Eisenstein.I3 E) * ⟨J, hJ⟩ = ⟨I * J, hIJ⟩ := Subtype.ext rfl
      have hmul := Eisenstein.primaryGenerator_mul E ⟨I, hI⟩ ⟨J, hJ⟩
      rw [hsub] at hmul
      rw [hmul, map_mul, angular_mul]
    · unfold lambdaBase
      rw [dif_pos hI, dif_neg hJ, mul_zero]
      rw [dif_neg]
      exact fun hIJ => hJ (key J I (by rwa [mul_comm] at hIJ))
  · unfold lambdaBase
    rw [dif_neg hI, zero_mul]
    rw [dif_neg]
    exact fun hIJ => hI (key I J hIJ)

def lambdaF (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F]
    [IsCyclotomicExtension {3} ℚ E] [Algebra E F]
    (ι : E →+* ℂ) (I : Ideal (𝓞 F)) : ℂ :=
  lambdaBase E ι (Ideal.relNorm (𝓞 E) I)

def infinityComponent (E F : Type) [Field E] [NumberField E]
    [Field F] [NumberField F] [Algebra E F]
    (ι : E →+* ℂ) (w : InfinitePlace F) (z : ℂ) : ℂ :=
  if w.embedding.comp (algebraMap E F) = ι then angular z else star (angular z)

abbrev E0 (F : Type) [Field F] [NumberField F] (A : SArithmeticData F) : Type :=
  ↥(IntermediateField.adjoin ℚ ({A.zeta12 ^ 4} : Set F))

instance e0Cyclotomic (F : Type) [Field F] [NumberField F] (A : SArithmeticData F) :
    IsCyclotomicExtension {3} ℚ (E0 F A) :=
  (A.primitive_zeta12.pow (by decide) (by decide : 12 = 4 * 3)).intermediateField_adjoin_isCyclotomicExtension ℚ

def omega0 (F : Type) [Field F] [NumberField F] (A : SArithmeticData F) : E0 F A :=
  ⟨A.zeta12 ^ 4, IntermediateField.mem_adjoin_simple_self ℚ _⟩

theorem omega0_primitive (F : Type) [Field F] [NumberField F] (A : SArithmeticData F) :
    IsPrimitiveRoot (omega0 F A) 3 := by
  apply (IsPrimitiveRoot.map_iff_of_injective
    (RingHom.injective (algebraMap (E0 F A) F))).mp
  exact A.primitive_zeta12.pow (by decide) (by decide : 12 = 4 * 3)

def lambda (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (ι : E0 F A →+* ℂ) (I : Ideal (𝓞 F)) : ℂ := lambdaF (E0 F A) F ι I

abbrev Residue (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) := 𝓞 F ⧸ v.asIdeal

instance residueField (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : Field (Residue F v) :=
  Ideal.Quotient.field _

instance residueFintype (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : Fintype (Residue F v) := Fintype.ofFinite _

def IsNormalizedSextic (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    (χ : MulChar (Residue F v) (𝓞 F)) : Prop :=
  ∀ x : Residue F v, x ≠ 0 →
    (∃ j : ℕ, j < 6 ∧ χ x = A.primitive_zeta12.toInteger ^ (2 * j)) ∧
      Ideal.Quotient.mk v.asIdeal (χ x) = x ^ ((Fintype.card (Residue F v) - 1) / 6)

def gammaTwo (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (σ : F →+* ℂ)
    (χ : MulChar (Residue F v) (𝓞 F)) (ψ : AddChar (Residue F v) ℂ) : ℂ :=
  FiniteGauss.normalizedGaussPower
    (χ.ringHomComp (σ.comp (algebraMap (𝓞 F) F))) ψ 2

private theorem red_sextic_primitive (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
    IsPrimitiveRoot (Ideal.Quotient.mk v.asIdeal (A.primitive_zeta12.toInteger ^ 2)) 6 := by
  let r := Ideal.Quotient.mk v.asIdeal
  let z := A.primitive_zeta12.toInteger ^ 2
  have hp : IsPrimitiveRoot z 6 := A.primitive_zeta12.toInteger_isPrimitiveRoot.pow
    (by decide) (by decide : 12 = 2 * 6)
  have h6 : (6 : Residue F v) ≠ 0 := by
    intro h
    apply hv
    apply A.above_six v
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_ofNat] using h)
  have h2 : (2 : Residue F v) ≠ 0 := by
    intro h
    apply h6
    linear_combination 3 * h
  have h3 : (3 : Residue F v) ≠ 0 := by
    intro h
    apply h6
    linear_combination 2 * h
  have hc : z ^ 3 = -1 := (hp.pow (by decide) (by decide : 6 = 3 * 2)).eq_neg_one_of_two_right
  have hr3 : IsPrimitiveRoot ((r z) ^ 3) 2 := by
    rw [← map_pow, hc, map_neg, map_one]
    apply (IsPrimitiveRoot.iff (by decide : 0 < 2)).mpr
    refine ⟨by simp, ?_⟩
    intro l hl hlt
    have : l = 1 := by omega
    subst l
    intro h
    apply h2
    simp only [pow_one] at h
    linear_combination -h
  have hr2 : IsPrimitiveRoot ((r z) ^ 2) 3 := by
    have hp2 := hp.pow (by decide) (by decide : 6 = 2 * 3)
    have hpow : ((r z) ^ 2) ^ 3 = 1 := by rw [← map_pow, ← map_pow, hp2.pow_eq_one, map_one]
    have hne : (r z) ^ 2 ≠ 1 := by
      intro h
      have hg := congrArg r (hp2.geom_sum_eq_zero (by decide : 1 < 3))
      simp [Finset.sum_range_succ, map_add, map_pow, h] at hg
      exact h3 (by linear_combination hg)
    exact isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 3)
      ((Polynomial.mem_nthRootsFinset (by decide : 0 < 3) 1).mpr hpow) hne
  apply (IsPrimitiveRoot.iff_def _ _).mpr
  refine ⟨by rw [← map_pow, hp.pow_eq_one, map_one], ?_⟩
  intro l hl
  have hd2 : 2 ∣ l := hr3.dvd_of_pow_eq_one l (by rw [pow_right_comm, hl, one_pow])
  have hd3 : 3 ∣ l := hr2.dvd_of_pow_eq_one l (by rw [pow_right_comm, hl, one_pow])
  exact Nat.lcm_dvd hd2 hd3
private theorem sextic_roots_red_bijective (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
    Function.Bijective (restrictRootsOfUnity (Ideal.Quotient.mk v.asIdeal) 6) := by
  let r := Ideal.Quotient.mk v.asIdeal
  let z := A.primitive_zeta12.toInteger ^ 2
  have hp : IsPrimitiveRoot z 6 := A.primitive_zeta12.toInteger_isPrimitiveRoot.pow
    (by decide) (by decide : 12 = 2 * 6)
  have hr : IsPrimitiveRoot (r z) 6 := red_sextic_primitive F A v hv
  constructor
  · intro a b hab
    obtain ⟨i, hi, hai⟩ := hp.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' 6 a.val).mp a.prop)
    obtain ⟨j, hj, hbj⟩ := hp.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' 6 b.val).mp b.prop)
    have he : i = j := hr.pow_inj hi hj (by
      have hv := congrArg (fun z : rootsOfUnity 6 (Residue F v) => (z.val : Residue F v)) hab
      change r (a.val : 𝓞 F) = r (b.val : 𝓞 F) at hv
      simpa only [← hai, ← hbj, map_pow] using hv)
    apply rootsOfUnity.coe_injective
    simpa only [← hai, ← hbj, he]
  · intro a
    obtain ⟨i, hi, hai⟩ := hr.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' 6 a.val).mp a.prop)
    refine ⟨rootsOfUnity.mkOfPowEq (z ^ i) ?_, ?_⟩
    · rw [← pow_mul, Nat.mul_comm i 6, pow_mul, hp.pow_eq_one, one_pow]
    · apply rootsOfUnity.coe_injective
      change r (z ^ i) = (a.val : Residue F v)
      simpa only [map_pow] using hai

theorem existsUnique_normalizedSextic (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
    ∃! χ : MulChar (Residue F v) (𝓞 F), IsNormalizedSextic F A v χ := by
  let r := Ideal.Quotient.mk v.asIdeal
  let z := A.primitive_zeta12.toInteger ^ 2
  let n := (Fintype.card (Residue F v) - 1) / 6
  have hp : IsPrimitiveRoot z 6 := A.primitive_zeta12.toInteger_isPrimitiveRoot.pow
    (by decide) (by decide : 12 = 2 * 6)
  have hr : IsPrimitiveRoot (r z) 6 := red_sextic_primitive F A v hv
  have hd : 6 ∣ Fintype.card (Residue F v) - 1 :=
    hr.dvd_of_pow_eq_one _ (FiniteField.pow_card_sub_one_eq_one _ (hr.ne_zero (by decide)))
  let e := MulEquiv.ofBijective (restrictRootsOfUnity r 6)
    (sextic_roots_red_bijective F A v hv)
  let f : (Residue F v)ˣ →* rootsOfUnity 6 (Residue F v) := {
    toFun := fun x => ⟨x ^ n, by
      rw [mem_rootsOfUnity, ← pow_mul, Nat.div_mul_cancel hd]
      apply Units.ext
      exact FiniteField.pow_card_sub_one_eq_one (x : Residue F v) x.ne_zero⟩
    map_one' := by apply Subtype.ext; simp
    map_mul' := by intros; apply Subtype.ext; simp [mul_pow] }
  let g : (Residue F v)ˣ →* (𝓞 F)ˣ :=
    (rootsOfUnity 6 (𝓞 F)).subtype.comp (e.symm.toMonoidHom.comp f)
  let χ := MulChar.ofUnitHom g
  have hred (x : (Residue F v)ˣ) : r (χ x) = (x : Residue F v) ^ n := by
    have he := e.apply_symm_apply (f x)
    have hv := congrArg (fun z : rootsOfUnity 6 (Residue F v) => (z.val : Residue F v)) he
    change r (g x : 𝓞 F) = (x : Residue F v) ^ n at hv
    simpa only [χ, MulChar.ofUnitHom_coe] using hv
  have hpow (x : (Residue F v)ˣ) : χ x ^ 6 = 1 := by
    change (MulChar.ofUnitHom g) x ^ 6 = 1
    rw [MulChar.ofUnitHom_coe]
    exact (mem_rootsOfUnity' 6 (e.symm (f x)).val).mp (e.symm (f x)).prop
  refine ⟨χ, ?_, ?_⟩
  · intro x hx
    lift x to (Residue F v)ˣ using (isUnit_iff_ne_zero.mpr hx)
    obtain ⟨i, hi, hei⟩ := hp.eq_pow_of_pow_eq_one (hpow x)
    refine ⟨⟨i, hi, ?_⟩, hred x⟩
    simpa only [z, ← pow_mul] using hei.symm
  · intro χ' hχ'
    apply MulChar.ext
    intro x
    obtain ⟨⟨j, hj, hval⟩, hred'⟩ := hχ' x x.ne_zero
    have hpow' : χ' x ^ 6 = 1 := by
      rw [hval, ← pow_mul]
      have : 2 * j * 6 = 12 * j := by omega
      rw [this, pow_mul, A.primitive_zeta12.toInteger_isPrimitiveRoot.pow_eq_one, one_pow]
    have he : restrictRootsOfUnity r 6 (rootsOfUnity.mkOfPowEq (χ' x) hpow') =
        restrictRootsOfUnity r 6 (rootsOfUnity.mkOfPowEq (χ x) (hpow x)) := by
      apply rootsOfUnity.coe_injective
      exact hred'.trans (hred x).symm
    exact congrArg (fun z : rootsOfUnity 6 (𝓞 F) => (z.val : 𝓞 F))
      ((sextic_roots_red_bijective F A v hv).1 he)

theorem orderOf_normalizedSextic (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf)
    (χ : MulChar (Residue F v) (𝓞 F)) (hχ : IsNormalizedSextic F A v χ) :
    orderOf χ = 6 := by
  let q := Fintype.card (Residue F v) - 1
  let n := q / 6
  have hd : 6 ∣ q := by
    have hm := A.exterior_norm_mod_twelve v hv
    have ha : Ideal.absNorm v.asIdeal = Fintype.card (Residue F v) := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    rw [ha] at hm
    omega
  have hqpos : 0 < q := by
    have := Fintype.one_lt_card (α := Residue F v)
    dsimp [q]; omega
  have hn : 0 < n := Nat.div_pos (Nat.le_of_dvd hqpos hd) (by decide)
  have he : n * 6 = q := Nat.div_mul_cancel hd
  apply (orderOf_eq_iff (by decide : 0 < 6)).mpr
  constructor
  · apply MulChar.ext
    intro x
    obtain ⟨⟨j, hj, hv⟩, _⟩ := hχ x x.ne_zero
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, hv, ← pow_mul]
    have he : 2 * j * 6 = 12 * j := by omega
    rw [he, pow_mul, A.primitive_zeta12.toInteger_isPrimitiveRoot.pow_eq_one, one_pow]
  · intro m hm hmpos h
    have hpow : ∀ x : (Residue F v)ˣ, x ^ (n * m) = 1 := by
      intro x
      apply Units.ext
      have hred := (hχ x x.ne_zero).2
      have hval := congrArg (fun c : MulChar (Residue F v) (𝓞 F) => c x) h
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe] at hval
      have hmap := congrArg (Ideal.Quotient.mk v.asIdeal) hval
      simpa only [map_pow, map_one, hred, ← pow_mul, Units.val_pow_eq_pow_val, Units.val_one] using hmap
    have hl := Nat.le_of_dvd (Nat.mul_pos hn hmpos)
      ((FiniteField.forall_pow_eq_one_iff (Residue F v) _).mp hpow)
    change q ≤ n * m at hl
    nlinarith
theorem orderOf_normalizedSextic_complex (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf)
    (σ : F →+* ℂ) (χ : MulChar (Residue F v) (𝓞 F))
    (hχ : IsNormalizedSextic F A v χ) :
    orderOf (χ.ringHomComp (σ.comp (algebraMap (𝓞 F) F))) = 6 := by
  rw [← orderOf_normalizedSextic F A v hv χ hχ]
  exact (orderOf_injective (MulChar.ringHomCompHom (σ.comp (algebraMap (𝓞 F) F)))
    (MulChar.injective_ringHomComp (σ.injective.comp NumberField.RingOfIntegers.coe_injective)) χ)

theorem gammaTwo_cube_eq_jacobi (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf)
    (σ : F →+* ℂ) (χ : MulChar (Residue F v) (𝓞 F))
    (hχ : IsNormalizedSextic F A v χ) (ψ : AddChar (Residue F v) ℂ) (hψ : ψ ≠ 1) :
    gammaTwo F v σ χ ψ ^ 3 =
      jacobiSum ((χ.ringHomComp (σ.comp (algebraMap (𝓞 F) F))) ^ 2)
        ((χ.ringHomComp (σ.comp (algebraMap (𝓞 F) F))) ^ 2) /
          (Real.sqrt (Fintype.card (Residue F v)) : ℂ) := by
  apply FiniteGauss.normalizedGaussPower_two_cube
  · have hm := A.exterior_norm_mod_twelve v hv
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at hm
  · exact orderOf_normalizedSextic_complex F A v hv σ χ hχ
  · exact hψ

private theorem card_sub_one_dvd (k K : Type) [Field k] [Fintype k] [Field K] [Fintype K] [Algebra k K] :
    Fintype.card k - 1 ∣ Fintype.card K - 1 := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := kˣ)
  have ho : orderOf x = Fintype.card k - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hx, Nat.card_eq_fintype_card, Fintype.card_units]
  let hom := Units.map (algebraMap k K).toMonoidHom
  have hi : Function.Injective hom := by
    intro a b h
    apply Units.ext
    exact (algebraMap k K).injective (by simpa [hom] using congrArg Units.val h)
  have he := orderOf_injective hom hi x
  have hd : orderOf (hom x) ∣ Fintype.card K - 1 := by
    rw [← Fintype.card_units]
    exact orderOf_dvd_card
  rwa [he, ho] at hd

theorem normalizedSextic_sq_norm_lift (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F]
    [IsCyclotomicExtension {3} ℚ E] [Algebra E F]
    (A : SArithmeticData F) (ω : E) (hω : IsPrimitiveRoot ω 3)
    (hcompat : algebraMap E F ω = A.zeta12 ^ 4)
    (v : HeightOneSpectrum (𝓞 F)) (q : Ideal (𝓞 E))
    (hq0 : q ≠ ⊥) (hqp : q.IsPrime) (hq6 : q ⊔ Ideal.span {(6 : 𝓞 E)} = ⊤)
    [v.asIdeal.LiesOver q]
    (χ : MulChar (Residue F v) (𝓞 F)) (hχ : IsNormalizedSextic F A v χ)
    (h6 : 6 ∣ Fintype.card (Residue F v) - 1) :
    letI := Eisenstein.residueField E q hq0 hqp
    letI := Eisenstein.residueFintype E q hq0
    ∀ x : Residue F v, χ x ^ 2 = algebraMap (𝓞 E) (𝓞 F)
      (Eisenstein.ρq E ω hω q hq0 hqp hq6 (Algebra.norm (𝓞 E ⧸ q) x)) := by
  letI := Eisenstein.residueField E q hq0 hqp
  letI := Eisenstein.residueFintype E q hq0
  let k := 𝓞 E ⧸ q
  let K := Residue F v
  let r := Ideal.Quotient.mk v.asIdeal
  let z := A.primitive_zeta12.toInteger ^ 4
  have hz : algebraMap (𝓞 E) (𝓞 F) (Eisenstein.η E ω hω) = z := by
    apply NumberField.RingOfIntegers.coe_injective
    change algebraMap E F (hω.toInteger : E) = (A.primitive_zeta12.toInteger : F) ^ 4
    exact hcompat
  have hp : IsPrimitiveRoot (r z) 3 := by
    have hp := (Eisenstein.redq_η_isPrimitiveRoot E ω hω q hq0 hqp hq6).map_of_injective
      (algebraMap k K).injective
    simpa only [k, K, Eisenstein.redq, Ideal.Quotient.algebraMap_mk_of_liesOver, hz] using hp
  intro x
  by_cases hx : x = 0
  · subst x
    have hc0 : χ 0 = 0 := χ.map_nonunit (by simp)
    simp [hc0]
  have hnx : Algebra.norm k x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  obtain ⟨⟨j, hj, hjval⟩, hjred⟩ := hχ x hx
  have hh := Eisenstein.ρq_mem E ω hω q hq0 hqp hq6 (Algebra.norm k x) hnx
  have hpred := Eisenstein.redq_ρq E ω hω q hq0 hqp hq6 (Algebra.norm k x)
  have hexp : ((Fintype.card K - 1) / (Fintype.card k - 1)) *
      ((Fintype.card k - 1) / 3) = 2 * ((Fintype.card K - 1) / 6) := by
    have hd := card_sub_one_dvd k K
    have h3 : 3 ∣ Fintype.card k - 1 :=
      Eisenstein.three_dvd_residueCard_sub_one E q hq0 hqp hq6
    have hb : 0 < Fintype.card k - 1 := by have := Fintype.one_lt_card (α := k); omega
    apply Nat.eq_of_mul_eq_mul_right hb
    calc
      _ = ((Fintype.card K - 1) / (Fintype.card k - 1)) *
          (((Fintype.card k - 1) / 3) * (Fintype.card k - 1)) := by ring
      _ = ((Fintype.card K - 1) / (Fintype.card k - 1)) *
          ((Fintype.card k - 1) * ((Fintype.card k - 1) / 3)) := by ring
      _ = (Fintype.card K - 1) * ((Fintype.card k - 1) / 3) := by
        rw [← mul_assoc, Nat.div_mul_cancel hd]
      _ = 2 * ((Fintype.card K - 1) / 6) * (Fintype.card k - 1) := by
        have ha := Nat.div_mul_cancel h6
        have hc := Nat.div_mul_cancel h3
        nlinarith
  have hred : r (χ x ^ 2) = r (algebraMap (𝓞 E) (𝓞 F)
      (Eisenstein.ρq E ω hω q hq0 hqp hq6 (Algebra.norm k x))) := by
    rw [map_pow, hjred]
    change _ = algebraMap k K (Eisenstein.redq E q
      (Eisenstein.ρq E ω hω q hq0 hqp hq6 (Algebra.norm k x)))
    rw [hpred]
    rw [map_pow, FiniteField.algebraMap_norm_eq_pow, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, ← pow_mul]
    change x ^ (((Fintype.card K - 1) / 6) * 2) =
      (x ^ ((Fintype.card K - 1) / (Fintype.card k - 1))) ^
        ((Fintype.card k - 1) / 3)
    rw [← pow_mul, hexp]
    congr 1
    omega
  have hleft : χ x ^ 2 = z ^ (j % 3) := by
    rw [hjval]
    have hpow : (A.primitive_zeta12.toInteger ^ (2 * j)) ^ 2 = z ^ j := by
      dsimp [z]
      rw [← pow_mul, ← pow_mul]
      congr 1
      omega
    rw [hpow]
    have hpz : IsPrimitiveRoot z 3 := by
      exact A.primitive_zeta12.toInteger_isPrimitiveRoot.pow
        (by decide : 0 < 12) (by decide : 12 = 4 * 3)
    simpa only [hpz.eq_orderOf] using (pow_mod_orderOf z j).symm
  obtain ⟨i, hi, hright⟩ : ∃ i : ℕ, i < 3 ∧
      algebraMap (𝓞 E) (𝓞 F)
        (Eisenstein.ρq E ω hω q hq0 hqp hq6 (Algebra.norm k x)) = z ^ i := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
    rcases hh with h | h | h
    · exact ⟨0, by decide, by rw [h, map_one, pow_zero]⟩
    · exact ⟨1, by decide, by rw [h, hz, pow_one]⟩
    · exact ⟨2, by decide, by rw [h, map_pow, hz]⟩
  rw [hleft, hright]
  congr 1
  apply hp.pow_inj (Nat.mod_lt _ (by decide)) hi
  simpa only [hleft, hright, map_pow] using hred

theorem jacobiSum_norm_pullback
    (k K : Type) [Field k] [Fintype k] [Field K] [Fintype K] [Algebra k K]
    (ρ : MulChar k ℂ) (ρK : MulChar K ℂ)
    (ψ : AddChar k ℂ) (ψK : AddChar K ℂ)
    (hρ : ρ * ρ ≠ 1) (hρK : ρK * ρK ≠ 1)
    (hψ : ψ ≠ 1) (hψK : ψK ≠ 1)
    (hnorm : ∀ x : K, ρK x = ρ (Algebra.norm k x))
    (htrace : ∀ x : K, ψK x = ψ (Algebra.trace k K x)) :
    jacobiSum ρK ρK = -(-jacobiSum ρ ρ) ^ Module.finrank k K := by
  have hex : ∃ x : k, ψ x ≠ 1 := by
    by_contra h
    apply hψ
    ext x
    simpa using (not_exists_not.mp h x)
  have hcard : (Fintype.card k : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcardK : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hg := DedekindZetaZeroFree.davenportHasse k K ρ ψ ρK ψK hex hnorm htrace
  have hh := DedekindZetaZeroFree.davenportHasse k K (ρ * ρ) ψ (ρK * ρK) ψK hex
    (fun x => by simp only [MulChar.mul_apply, hnorm]) htrace
  rw [jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hcardK hρK
    (AddChar.IsPrimitive.of_ne_one hψK),
    jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hcard hρ
    (AddChar.IsPrimitive.of_ne_one hψ), hg, hh]
  rw [neg_mul_neg, div_neg, ← mul_pow, ← div_pow]
  congr 2
  ring

theorem gammaTwo_cube
    (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F]
    [IsCyclotomicExtension {3} ℚ E] [Algebra E F]
    (A : SArithmeticData F) (ω : E) (hω : IsPrimitiveRoot ω 3)
    (hcompat : algebraMap E F ω = A.zeta12 ^ 4)
    (ι : E →+* ℂ) (σ : F →+* ℂ) (hσ : σ.comp (algebraMap E F) = ι)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf)
    (χ : MulChar (Residue F v) (𝓞 F)) (hχ : IsNormalizedSextic F A v χ)
    (ψ : AddChar (Residue F v) ℂ) (hψ : ψ ≠ 1) :
    gammaTwo F v σ χ ψ ^ 3 = -lambdaF E F ι v.asIdeal := by
  obtain ⟨q, hq, hq6⟩ := ResidueFields.exists_prime_below_exterior E F A v hv
  letI := hq
  letI := ResidueFields.residueField E q
  letI := ResidueFields.residueFintype E q
  let ρ := Eisenstein.ρqC E ω hω ι q.asIdeal q.ne_bot q.isPrime hq6
  let ρF := (χ.ringHomComp (σ.comp (algebraMap (𝓞 F) F))) ^ 2
  have h6 : 6 ∣ Fintype.card (Residue F v) - 1 := by
    have hm := A.exterior_norm_mod_twelve v hv
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at hm
    change Fintype.card (Residue F v) % 12 = 1 at hm
    exact dvd_trans (by decide : 6 ∣ 12) (Nat.dvd_of_mod_eq_zero (by omega))
  have hint := normalizedSextic_sq_norm_lift E F A ω hω hcompat v q.asIdeal
    q.ne_bot q.isPrime hq6 χ hχ h6
  have hemb : (σ.comp (algebraMap (𝓞 F) F)).comp (algebraMap (𝓞 E) (𝓞 F)) =
      Eisenstein.ιR E ι := by
    ext x
    change σ (algebraMap E F (x : E)) = ι (x : E)
    exact DFunLike.congr_fun hσ (x : E)
  have hnorm : ∀ x : Residue F v, ρF x = ρ (Algebra.norm (Residue E q) x) := by
    intro x
    by_cases hx : x = 0
    · subst x
      have hc0 : ρF 0 = 0 := ρF.map_nonunit (by simp)
      have hρ0 : ρ 0 = 0 := ρ.map_nonunit (by simp)
      simp only [hc0, Algebra.norm_zero, hρ0]
    · lift x to (Residue F v)ˣ using isUnit_iff_ne_zero.mpr hx
      simp only [ρF, MulChar.pow_apply_coe, MulChar.ringHomComp_apply]
      rw [← map_pow, hint x]
      exact DFunLike.congr_fun hemb _
  have hρ : orderOf ρ = 3 :=
    (Eisenstein.ρqC_facts E ω hω ι q.asIdeal q.ne_bot q.isPrime hq6).1
  have hJ : jacobiSum ρF ρF =
      -(-jacobiSum ρ ρ) ^ Module.finrank (Residue E q) (Residue F v) := by
    obtain ⟨ψbase, hψbase1⟩ :=
      (AddChar.exists_apply_ne_zero (α := Residue E q) (a := 1)).mpr one_ne_zero
    have hψbase : ψbase ≠ 1 := by
      intro h
      simpa [h] using hψbase1
    let ψF := ψbase.compAddMonoidHom
      (Algebra.trace (Residue E q) (Residue F v)).toAddMonoidHom
    have hψF : ψF ≠ 1 := by
      obtain ⟨x, hx⟩ := Algebra.trace_surjective (Residue E q) (Residue F v) 1
      intro h
      have hh := DFunLike.congr_fun h x
      change ψbase (Algebra.trace (Residue E q) (Residue F v) x) = 1 at hh
      rw [hx] at hh
      exact hψbase1 hh
    have hρsq : ρ * ρ ≠ 1 := by
      intro h
      have hd := orderOf_dvd_of_pow_eq_one (show ρ ^ 2 = 1 by simpa [pow_two] using h)
      rw [hρ] at hd
      norm_num at hd
    have hρFsq : ρF * ρF ≠ 1 := by
      intro h
      apply hρsq
      apply MulChar.ext
      intro x
      obtain ⟨y, hy⟩ := FiniteField.norm_surjective (Residue E q) (Residue F v) (x : Residue E q)
      have hh := DFunLike.congr_fun h y
      have hyne : y ≠ 0 := by
        intro hzero
        have : (x : Residue E q) = 0 := by simpa [hzero] using hy.symm
        exact x.ne_zero this
      have hyunit : IsUnit y := isUnit_iff_ne_zero.mpr hyne
      simp only [MulChar.mul_apply, hnorm, hy, MulChar.one_apply hyunit] at hh
      simpa only [MulChar.mul_apply, MulChar.one_apply x.isUnit] using hh
    exact jacobiSum_norm_pullback (Residue E q) (Residue F v) ρ ρF ψbase ψF
      hρsq hρFsq hψbase hψF hnorm (fun _ => rfl)
  have hbase : jacobiSum ρ ρ =
      -Eisenstein.ιR E ι
        (Eisenstein.primaryGenerator E (Eisenstein.q3 E q.asIdeal q.ne_bot hq6)) := by
    exact Eisenstein.jacobiSum_ρqC_eq_neg_primaryGenerator E ω hω ι
      q.asIdeal q.ne_bot q.isPrime hq6
  rw [hbase, neg_neg] at hJ
  rw [gammaTwo_cube_eq_jacobi F A v hv σ χ hχ ψ hψ]
  change jacobiSum ρF ρF / (Real.sqrt (Fintype.card (Residue F v)) : ℂ) = _
  rw [hJ, neg_div]
  congr 1
  exact ResidueFields.primary_power_div_sqrt_residue_card E F ι v q hq hq6

theorem gammaTwo_cube_canonical
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (σ : F →+* ℂ) (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf)
    (χ : MulChar (Residue F v) (𝓞 F)) (hχ : IsNormalizedSextic F A v χ)
    (ψ : AddChar (Residue F v) ℂ) (hψ : ψ ≠ 1) :
    gammaTwo F v σ χ ψ ^ 3 =
      -lambda F A (σ.comp (algebraMap (E0 F A) F)) v.asIdeal := by
  exact gammaTwo_cube (E0 F A) F A (omega0 F A) (omega0_primitive F A)
    rfl (σ.comp (algebraMap (E0 F A) F)) σ rfl v hv χ hχ ψ hψ

theorem lambdaF_mul (E F : Type) [Field E] [NumberField E]
    [Field F] [NumberField F] [IsCyclotomicExtension {3} ℚ E] [Algebra E F]
    (ι : E →+* ℂ) (I J : Ideal (𝓞 F)) :
    lambdaF E F ι (I * J) = lambdaF E F ι I * lambdaF E F ι J := by
  unfold lambdaF
  rw [map_mul]
  exact lambdaBase_mul E ι _ _

private theorem lambdaF_prime_unitary (E F : Type) [Field E] [NumberField E]
    [Field F] [NumberField F] [IsCyclotomicExtension {3} ℚ E] [Algebra E F]
    (A : SArithmeticData F) (ι : E →+* ℂ) (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
    ‖lambdaF E F ι v.asIdeal‖ = 1 := by
  let q := v.asIdeal.under (𝓞 E)
  have hq0 : q ≠ ⊥ := Ideal.under_ne_bot (𝓞 E) v.ne_bot
  have hq3 : q ⊔ Ideal.span {(3 : 𝓞 E)} = ⊤ := by
    by_contra h
    have heq : q = q ⊔ Ideal.span {(3 : 𝓞 E)} :=
      Ideal.IsMaximal.eq_of_le (inferInstance : q.IsMaximal) h le_sup_left
    have hle : Ideal.span {(3 : 𝓞 E)} ≤ q := heq ▸ le_sup_right
    have h3 : (3 : 𝓞 E) ∈ q := hle (Ideal.subset_span (by simp))
    have h3v : (3 : 𝓞 F) ∈ v.asIdeal := by
      have := (Ideal.mem_under (𝓞 E) v.asIdeal).mp h3
      simpa only [map_ofNat] using this
    exact hv (A.above_six v (by convert v.asIdeal.mul_mem_left 2 h3v using 1 <;> norm_num))
  have hq : q ∈ Eisenstein.I3 E := (Eisenstein.mem_I3 E q).mpr ⟨hq0, hq3⟩
  have hn : q ^ v.asIdeal.inertiaDeg (𝓞 E) ∈ Eisenstein.I3 E :=
    (Eisenstein.I3 E).pow_mem hq _
  rw [lambdaF, Ideal.relNorm_eq_pow_of_isMaximal v.asIdeal q]
  rw [lambdaBase, dif_pos hn, angular, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), div_self]
  apply norm_ne_zero_iff.mpr
  intro h
  apply Eisenstein.primaryGenerator_ne_zero E ⟨_, hn⟩
  apply ι.injective.comp NumberField.RingOfIntegers.coe_injective
  simpa only [Eisenstein.ιR, RingHom.comp_apply, Function.comp_apply, map_zero] using h

theorem lambdaF_exterior_norm (E F : Type) [Field E] [NumberField E]
    [Field F] [NumberField F] [IsCyclotomicExtension {3} ℚ E] [Algebra E F]
    (A : SArithmeticData F) (ι : E →+* ℂ) (I : A.Exterior) :
    ‖lambdaF E F ι I.val‖ = 1 := by
  have hfac : ∀ p ∈ normalizedFactors I.val, ‖lambdaF E F ι p‖ = 1 := by
    intro p hp
    have hp0 : p ≠ ⊥ := ne_zero_of_mem_normalizedFactors hp
    obtain ⟨hpp, hIp⟩ := (Ideal.mem_normalizedFactors_iff I.property.1).mp hp
    let v : HeightOneSpectrum (𝓞 F) := ⟨p, hpp, hp0⟩
    have hv : v ∉ A.Sf := by
      intro hmem
      have hc : A.cS ≤ v.asIdeal := by
        change (∏ w ∈ A.Sf, w.asIdeal) ≤ v.asIdeal
        rw [← Ideal.dvd_iff_le]
        exact Finset.dvd_prod_of_mem (fun w => w.asIdeal) hmem
      have ht : (⊤ : Ideal (𝓞 F)) ≤ p := by
        rw [← I.property.2]
        exact sup_le hIp hc
      exact hpp.ne_top (top_le_iff.mp ht)
    exact lambdaF_prime_unitary E F A ι v hv
  rw [← Ideal.prod_normalizedFactors_eq_self I.property.1]
  generalize normalizedFactors I.val = ps at hfac ⊢
  induction ps using Multiset.induction_on with
  | empty =>
    have htop : (⊤ : Ideal (𝓞 E)) ∈ Eisenstein.I3 E := by
      simpa only [Ideal.one_eq_top] using (Eisenstein.I3 E).one_mem
    simp [lambdaF, lambdaBase, angular, Eisenstein.primaryGenerator_ne_zero E ⟨⊤, htop⟩]
  | cons p ps ih =>
    rw [Multiset.prod_cons, lambdaF_mul, norm_mul]
    rw [hfac p (Multiset.mem_cons_self p ps), ih]
    · simp
    · intro q hq
      exact hfac q (Multiset.mem_cons_of_mem hq)

theorem infinity_restriction (E F : Type) [Field E] [NumberField E]
    [Field F] [NumberField F] [IsCyclotomicExtension {3} ℚ E] [Algebra E F]
    (ι : E →+* ℂ) (w : InfinitePlace F) :
    w.embedding.comp (algebraMap E F) = ι ∨
      w.embedding.comp (algebraMap E F) = (starRingEnd ℂ).comp ι := by
  obtain ⟨ω, hω⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ E
    (show 3 ∈ ({3} : Set ℕ) by simp) (by decide)
  have hr : InfinitePlace.nrRealPlaces E = 0 :=
    InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by decide) hω
  have hf : Module.finrank ℚ E = 2 := by
    rw [IsCyclotomicExtension.Rat.finrank 3 E]
    decide
  have hc : InfinitePlace.nrComplexPlaces E = 1 := by
    have h := InfinitePlace.card_add_two_mul_card_eq_rank E
    omega
  have hsub : Subsingleton (InfinitePlace E) :=
    Fintype.card_le_one_iff_subsingleton.mp
      (by rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hr, hc])
  have heq : InfinitePlace.mk (w.embedding.comp (algebraMap E F)) =
      InfinitePlace.mk ι := Subsingleton.elim _ _
  rcases InfinitePlace.mk_eq_iff.mp heq with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [← h]; ext x; simp [ComplexEmbedding.conjugate_coe_eq])

theorem infinity_angular (E F : Type) [Field E] [NumberField E]
    [Field F] [NumberField F] [IsCyclotomicExtension {3} ℚ E] [Algebra E F]
    (A : SArithmeticData F) (ι : E →+* ℂ) (w : InfinitePlace F) :
    w.IsComplex ∧ ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      ∀ z : ℂ, z ≠ 0 → infinityComponent E F ι w z = angular z ^ n := by
  refine ⟨A.complex_place w, ?_⟩
  by_cases h : w.embedding.comp (algebraMap E F) = ι
  · exact ⟨1, Or.inl rfl, fun z _ => by rw [infinityComponent, if_pos h, zpow_one]⟩
  · exact ⟨-1, Or.inr rfl, fun z hz => by
      rw [infinityComponent, if_neg h, star_angular z hz]⟩

theorem infinity_no_radial (E F : Type) [Field E] [NumberField E]
    [Field F] [NumberField F] [Algebra E F]
    (ι : E →+* ℂ) (w : InfinitePlace F) (z : ℂ)
    (r : ℝ) (hr : 0 < r) :
    infinityComponent E F ι w ((r : ℂ) * z) = infinityComponent E F ι w z := by
  unfold infinityComponent
  rw [angular_smul_ofReal z hr]

private theorem norm_primary_congruence (E F : Type) [Field E] [NumberField E]
    [Field F] [NumberField F] [IsCyclotomicExtension {3} ℚ E] [Algebra E F]
    (α : 𝓞 F) (hα3 : α - 1 ∈ Ideal.span {(3 : 𝓞 F)}) :
    Algebra.intNorm (𝓞 E) (𝓞 F) α - 1 ∈ Ideal.span {(3 : 𝓞 E)} := by
  haveI : IsPrincipalIdealRing (𝓞 E) := IsCyclotomicExtension.Rat.three_pid E
  letI : Module.Free (𝓞 E) (𝓞 F) := inferInstance
  rw [Algebra.intNorm_eq_norm]
  let b := Module.Free.chooseBasis (𝓞 E) (𝓞 F)
  let r := Ideal.Quotient.mk (Ideal.span {(3 : 𝓞 E)})
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton.mp hα3
  have hα : α = 1 + (3 : 𝓞 E) • β := by
    simpa only [Algebra.smul_def, map_ofNat] using (eq_add_of_sub_eq' hβ)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, map_one, Algebra.norm_eq_matrix_det b, r.map_det]
  have hm : r.mapMatrix (Algebra.leftMulMatrix b α) = 1 := by
    rw [hα, map_add, map_one, map_smul]
    ext i j
    have h3 : r (3 : 𝓞 E) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (show (3 : 𝓞 E) ∈ ({3} : Set (𝓞 E)) by simp))
    simp only [RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_mul, h3, zero_mul, add_zero]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, h3]
  rw [hm, Matrix.det_one, sub_self]
private theorem auxiliary_embedding_not_real (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ι : E →+* ℂ) :
    ComplexEmbedding.conjugate ι ≠ ι := by
  intro h
  obtain ⟨ω, hω⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ E
    (Set.mem_singleton 3) (by decide : 3 ≠ 0)
  have hp : IsPrimitiveRoot (ι ω) 3 := hω.map_of_injective ι.injective
  have he : star (ι ω) = ι ω := by
    simpa [ComplexEmbedding.conjugate_coe_eq] using DFunLike.congr_fun h ω
  have hn : ‖ι ω‖ = 1 := hp.norm'_eq_one (by decide)
  have hc : (ι ω) ^ 2 = 1 := by
    calc
      (ι ω) ^ 2 = (ι ω) * star (ι ω) := by rw [he, pow_two]
      _ = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
  have hd := hp.dvd_of_pow_eq_one 2 hc
  norm_num at hd

private theorem angular_norm_eq_infinity_product (E F : Type) [Field E] [NumberField E]
    [Field F] [NumberField F] [IsCyclotomicExtension {3} ℚ E] [Algebra E F]
    (ι : E →+* ℂ) (x : F) :
    angular (ι (Algebra.norm E x)) =
      ∏ w : InfinitePlace F, infinityComponent E F ι w (w.embedding x) := by
  letI : Algebra E ℂ := ι.toAlgebra
  let k : InfinitePlace F → (F →ₐ[E] ℂ) := fun w => {
    toRingHom := if w.embedding.comp (algebraMap E F) = ι then
      w.embedding else ComplexEmbedding.conjugate w.embedding
    commutes' := by
      intro y
      split_ifs with h
      · exact DFunLike.congr_fun h y
      · obtain h' | h' := infinity_restriction E F ι w
        · exact False.elim (h h')
        · have hy := DFunLike.congr_fun h' y
          simpa [ComplexEmbedding.conjugate_coe_eq, RingHom.algebraMap_toAlgebra] using congrArg star hy }
  have hkmk (w : InfinitePlace F) : InfinitePlace.mk (k w).toRingHom = w := by
    change InfinitePlace.mk (if _ then _ else _) = w
    split_ifs <;> simp
  have hkinj : Function.Injective k := by
    intro w w' h
    simpa only [hkmk] using congrArg (fun σ : F →ₐ[E] ℂ => InfinitePlace.mk σ.toRingHom) h
  have hksurj : Function.Surjective k := by
    intro σ
    refine ⟨InfinitePlace.mk σ.toRingHom, ?_⟩
    apply AlgHom.ext
    have hmk : InfinitePlace.mk (k (InfinitePlace.mk σ.toRingHom)).toRingHom =
      InfinitePlace.mk σ.toRingHom := hkmk _
    obtain he | he := InfinitePlace.mk_eq_iff.mp hmk
    · intro y; exact DFunLike.congr_fun he y
    · exfalso
      apply auxiliary_embedding_not_real E ι
      ext y
      have hc := DFunLike.congr_fun he (algebraMap E F y)
      simpa [ComplexEmbedding.conjugate_coe_eq, RingHom.algebraMap_toAlgebra] using hc
  rw [show ι (Algebra.norm E x) = ∏ σ : F →ₐ[E] ℂ, σ x from Algebra.norm_eq_prod_embeddings E ℂ x]
  have hap : ∀ s : Finset (F →ₐ[E] ℂ), angular (∏ σ ∈ s, σ x) = ∏ σ ∈ s, angular (σ x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [angular]
    | @insert σ s hσ ih => simp only [Finset.prod_insert hσ, angular_mul, ih]
  rw [show angular (∏ σ : F →ₐ[E] ℂ, σ x) = ∏ σ : F →ₐ[E] ℂ, angular (σ x) from hap Finset.univ]
  symm
  apply Fintype.prod_bijective k ⟨hkinj, hksurj⟩
  intro w
  symm
  change angular ((if w.embedding.comp (algebraMap E F) = ι then w.embedding else
    ComplexEmbedding.conjugate w.embedding) x) = _
  split_ifs with h
  · simp [infinityComponent, h]
  · simp [infinityComponent, h, angular, ComplexEmbedding.conjugate_coe_eq,
      map_div₀, Complex.norm_conj]

theorem lambdaF_principal_congruence (E F : Type) [Field E] [NumberField E]
    [Field F] [NumberField F] [IsCyclotomicExtension {3} ℚ E] [Algebra E F]
    (ι : E →+* ℂ) (α : 𝓞 F) (hα : α ≠ 0)
    (hα3 : α - 1 ∈ Ideal.span {(3 : 𝓞 F)}) :
    lambdaF E F ι (Ideal.span {α}) =
      ∏ w : InfinitePlace F, infinityComponent E F ι w (w.embedding (α : F)) := by
  let β := Algebra.intNorm (𝓞 E) (𝓞 F) α
  have hβ : β ≠ 0 := Algebra.intNorm_ne_zero.mpr hα
  have hβ3 : Eisenstein.red3 E β = 1 := by
    have hm := norm_primary_congruence E F α hα3
    have hr := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    change Ideal.Quotient.mk (Ideal.span {(3 : 𝓞 E)}) β = 1
    simpa only [β, map_sub, map_one, sub_eq_zero] using hr
  have hI := Eisenstein.span_mem_I3_of_red3_eq_one E β hβ hβ3
  rw [lambdaF, Ideal.relNorm_singleton, lambdaBase, dif_pos hI]
  have hgen : Eisenstein.primaryGenerator E ⟨Ideal.span {β}, hI⟩ = β :=
    Eisenstein.primaryGenerator_primaryPrincipalIdeal E β hβ hβ3
  rw [hgen]
  have hnorm : (β : E) = Algebra.norm E (α : F) := Algebra.algebraMap_intNorm (K := E) (L := F) α
  change angular (ι (β : E)) = _
  rw [hnorm]
  exact angular_norm_eq_infinity_product E F ι (α : F)

end
end DedekindZetaZeroFree.DHCubic

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.PrimaryIdealPhase
section









section

open scoped NumberField Classical nonZeroDivisors
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.SArithmeticData.GaussCorrection.EisensteinExtensionArithmetic

noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

 abbrev e (A : SArithmeticData F) := ClassCharacterGluing.exteriorFractionalUnit A
 def prod (A : SArithmeticData F) (I J : A.Exterior) : A.Exterior :=
  ⟨I.val * J.val, mul_ne_zero I.property.1 J.property.1,
    by rw [Ideal.mul_sup_eq_of_coprime_left I.property.2]; exact J.property.2⟩
 def unitIdeal (A : SArithmeticData F) : A.Exterior := ⟨⊤, by simp⟩
private lemma e_inj (A : SArithmeticData F) : Function.Injective (e A) := by
  intro I J h
  apply A.exteriorIdealEquiv.injective
  apply Subtype.ext
  apply (FractionalIdeal.coeIdeal_inj (K := F)).mp
  simpa only [e, ClassCharacterGluing.exteriorFractionalUnit_val, A.exteriorIdealEquiv_apply] using congrArg Units.val h
private lemma e_prod (A : SArithmeticData F) (I J : A.Exterior) :
    e A (prod A I J) = e A I * e A J :=
  ClassCharacterGluing.exteriorFractionalUnit_mul A I J _ rfl
private lemma e_unit (A : SArithmeticData F) : e A (unitIdeal A) = 1 := by
  apply Units.ext
  rw [e, ClassCharacterGluing.exteriorFractionalUnit_val]
  simp [SArithmeticData.extendIdeal, unitIdeal, Ideal.map_top]
private lemma e_ratio (A : SArithmeticData F) (K : (FractionalIdeal A.R⁰ F)ˣ) :
    ∃ I J : A.Exterior, K = e A I / e A J := by
  let k : FractionalIdeal A.R⁰ F := K
  have hn : k.num ≠ ⊥ := by
    intro h
    exact K.ne_zero (FractionalIdeal.num_eq_zero_iff.mp h)
  let d : Ideal A.R := Ideal.span {(k.den : A.R)}
  have hd : d ≠ ⊥ := by
    simpa [d, Ideal.span_singleton_eq_bot] using nonZeroDivisors.coe_ne_zero k.den
  let I := A.exteriorIdealEquiv.symm ⟨k.num, hn⟩
  let J := A.exteriorIdealEquiv.symm ⟨d, hd⟩
  have hI : A.extendIdeal I = k.num := by
    exact congrArg Subtype.val (A.exteriorIdealEquiv.apply_symm_apply ⟨k.num, hn⟩)
  have hJ : A.extendIdeal J = d := by
    exact congrArg Subtype.val (A.exteriorIdealEquiv.apply_symm_apply ⟨d, hd⟩)
  refine ⟨I, J, ?_⟩
  apply (eq_div_iff_mul_eq').mpr
  apply Units.ext
  simp only [Units.val_mul, e, ClassCharacterGluing.exteriorFractionalUnit_val, hI, hJ]
  rw [show d = Ideal.span {(k.den : A.R)} from rfl, FractionalIdeal.coeIdeal_span_singleton,
    mul_comm]
  exact k.den_mul_self_eq_num'
 def phase (A : SArithmeticData F) (ι : DHCubic.E0 F A →+* ℂ)
    (I : A.Exterior) : Circle :=
  ⟨DHCubic.lambda F A ι I.val, by
    change DHCubic.lambda F A ι I.val ∈ Metric.sphere 0 1
    simpa [DHCubic.lambda] using DHCubic.lambdaF_exterior_norm (DHCubic.E0 F A) F A ι I⟩
private lemma phase_prod (A : SArithmeticData F) (ι : DHCubic.E0 F A →+* ℂ)
    (I J : A.Exterior) : phase A ι (prod A I J) = phase A ι I * phase A ι J := by
  apply Subtype.ext
  exact DHCubic.lambdaF_mul (DHCubic.E0 F A) F ι I.val J.val
private lemma phase_unit (A : SArithmeticData F) (ι : DHCubic.E0 F A →+* ℂ) :
    phase A ι (unitIdeal A) = 1 := by
  have h : prod A (unitIdeal A) (unitIdeal A) = unitIdeal A := by
    apply Subtype.ext
    simp [prod, unitIdeal, Ideal.mul_top]
  have hh := phase_prod A ι (unitIdeal A) (unitIdeal A)
  rw [h] at hh
  exact (mul_left_cancel (hh.symm.trans (mul_one _).symm))
private lemma phase_ratio_eq (A : SArithmeticData F) (ι : DHCubic.E0 F A →+* ℂ)
    (I J I' J' : A.Exterior) (h : e A I / e A J = e A I' / e A J') :
    phase A ι I / phase A ι J = phase A ι I' / phase A ι J' := by
  apply (div_eq_div_iff_mul_eq_mul).mpr
  have he : prod A I J' = prod A I' J := e_inj A (by
    rw [e_prod, e_prod]
    exact (div_eq_div_iff_mul_eq_mul).mp h)
  rw [← phase_prod, ← phase_prod, he]

theorem exists_fractional_ideal_character (A : SArithmeticData F)
    (ι : DHCubic.E0 F A →+* ℂ) :
    ∃! κ : (FractionalIdeal A.R⁰ F)ˣ →* Circle,
      ∀ I : A.Exterior,
        (κ (ClassCharacterGluing.exteriorFractionalUnit A I) : ℂ) =
          DHCubic.lambda F A ι I.val := by
  let G := (FractionalIdeal A.R⁰ F)ˣ
  have hr : ∀ K : G, ∃ p : A.Exterior × A.Exterior, K = e A p.1 / e A p.2 := by
    intro K
    obtain ⟨I, J, h⟩ := e_ratio A K
    exact ⟨(I, J), h⟩
  let r (K : G) := Classical.choose (hr K)
  have rs (K : G) : K = e A (r K).1 / e A (r K).2 := Classical.choose_spec (hr K)
  let f (K : G) : Circle := phase A ι (r K).1 / phase A ι (r K).2
  have fs (K : G) (I J : A.Exterior) (h : K = e A I / e A J) :
      f K = phase A ι I / phase A ι J :=
    phase_ratio_eq A ι _ _ I J ((rs K).symm.trans h)
  let κ : G →* Circle := {
    toFun := f
    map_one' := by
      rw [fs 1 (unitIdeal A) (unitIdeal A) (by simp)]
      simp
    map_mul' := by
      intro K L
      have h : K * L = e A (prod A (r K).1 (r L).1) /
          e A (prod A (r K).2 (r L).2) := by
        rw [e_prod, e_prod, mul_div_mul_comm]
        exact congrArg₂ (· * ·) (rs K) (rs L)
      rw [fs _ _ _ h, phase_prod, phase_prod, mul_div_mul_comm] }
  have kval (I : A.Exterior) : κ (e A I) = phase A ι I := by
    change f (e A I) = _
    rw [fs _ I (unitIdeal A) (by rw [e_unit, div_one]), phase_unit, div_one]
  refine ⟨κ, (fun I => congrArg (fun z : Circle => (z : ℂ)) (kval I)), ?_⟩
  intro κ' hκ'
  apply MonoidHom.ext
  intro K
  obtain ⟨I, J, h⟩ := e_ratio A K
  rw [h, map_div, map_div, kval, kval]
  have hI : κ' (e A I) = phase A ι I := Subtype.ext (hκ' I)
  have hJ : κ' (e A J) = phase A ι J := Subtype.ext (hκ' J)
  rw [hI, hJ]

end
end DedekindZetaZeroFree.SArithmeticData.GaussCorrection.EisensteinExtensionArithmetic

end

section

open scoped NumberField Classical Topology
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.SArithmeticData.GaussCorrection.EisensteinExtensionArithmetic.FiniteNormalization

noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

theorem exists_congruence_open_subgroup
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m : 𝓞 F) (hm : m ≠ 0) :
    ∃ K : OpenSubgroup ((v : {v // v ∈ S}) → (v.val.adicCompletion F)ˣ),
      ∀ a : Fˣ,
        (fun v : {v // v ∈ S} =>
          Units.map (algebraMap F (v.val.adicCompletion F)).toMonoidHom a) ∈ K →
        ∀ v ∈ S,
          v.valuation F (a : F) = 1 ∧
          v.valuation F (((a : F) - 1) / (m : F)) ≤ 1 := by
  have hlocal : ∀ v : HeightOneSpectrum (𝓞 F), ∃ n : ℕ,
      ∀ x : (v.adicCompletion F)ˣ,
        x ∈ RayClass.localHigherUnitGroup v n →
        Valued.v (x : v.adicCompletion F) = 1 ∧
        Valued.v (((x : v.adicCompletion F) - 1) /
          algebraMap F (v.adicCompletion F) (m : F)) ≤ 1 := by
    intro v
    have hs : IsOpen {x : v.adicCompletion F | Valued.v x = 1} := by
      simpa only [Valuation.restrict_eq_one_iff] using
        (Valued.isOpen_sphere (v.adicCompletion F) one_ne_zero)
    have hi : IsOpen {x : v.adicCompletion F | Valued.v x ≤ 1} :=
      Valued.isOpen_integer (v.adicCompletion F)
    have hopen : IsOpen {x : (v.adicCompletion F)ˣ |
        Valued.v (x : v.adicCompletion F) = 1 ∧
        Valued.v (((x : v.adicCompletion F) - 1) /
          algebraMap F (v.adicCompletion F) (m : F)) ≤ 1} :=
      (hs.preimage Units.continuous_val).inter
        (hi.preimage ((Units.continuous_val.sub continuous_const).div_const _))
    exact RayClass.exists_localHigherUnitGroup_subset v
      (hopen.mem_nhds (by simp))
  choose n hn using hlocal
  let H : Subgroup ((v : {v // v ∈ S}) → (v.val.adicCompletion F)ˣ) :=
    Subgroup.pi Set.univ (fun v => RayClass.localHigherUnitGroup v.val (n v.val))
  have hH : IsOpen (H : Set ((v : {v // v ∈ S}) → (v.val.adicCompletion F)ˣ)) := by
    have heq : (H : Set ((v : {v // v ∈ S}) → (v.val.adicCompletion F)ˣ)) =
        ⋂ v : {v // v ∈ S},
          (fun x => x v) ⁻¹' (RayClass.localHigherUnitGroup v.val (n v.val) :
            Set (v.val.adicCompletion F)ˣ) := by
      ext x
      simp [H, Subgroup.mem_pi]
    rw [heq]
    exact isOpen_iInter_of_finite fun v =>
      (RayClass.isOpen_localHigherUnitGroup v.val (n v.val)).preimage (continuous_apply v)
  refine ⟨⟨H, hH⟩, ?_⟩
  intro a ha v hv
  have hx := hn v
    (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)
    ((Subgroup.mem_pi Set.univ).mp ha ⟨v, hv⟩ (Set.mem_univ _))
  change Valued.v (algebraMap F (v.adicCompletion F) (a : F)) = 1 ∧
    Valued.v ((algebraMap F (v.adicCompletion F) (a : F) - 1) /
      algebraMap F (v.adicCompletion F) (m : F)) ≤ 1 at hx
  have hmap : (algebraMap F (v.adicCompletion F) (a : F) - 1) /
      algebraMap F (v.adicCompletion F) (m : F) =
      algebraMap F (v.adicCompletion F) (((a : F) - 1) / (m : F)) := by
    simp
  rw [hmap] at hx
  simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
    Algebra.algebraMap_self_apply,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] using hx

end
end DedekindZetaZeroFree.SArithmeticData.GaussCorrection.EisensteinExtensionArithmetic.FiniteNormalization

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.SArithmeticData.GaussCorrection.EisensteinExtensionArithmetic.FiniteNormalization

noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

 def clearingIdeal (x : F) : Ideal (𝓞 F) where
  carrier := {r | ∃ n : 𝓞 F, x * (r : F) = (n : F)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro r s ⟨n, hn⟩ ⟨p, hp⟩
    exact ⟨n + p, by simp only [map_add, map_add, mul_add, hn, hp]⟩
  smul_mem' := by
    rintro r s ⟨n, hn⟩
    refine ⟨r * n, ?_⟩
    change x * ((r * s : 𝓞 F) : F) = ((r * n : 𝓞 F) : F)
    simp only [map_mul]
    rw [← mul_assoc, mul_comm x, mul_assoc, hn]

private theorem clearing_coprime (x : F) (v : HeightOneSpectrum (𝓞 F))
    (hx : v.valuation F x ≤ 1) : clearingIdeal x ⊔ v.asIdeal = ⊤ := by
  obtain ⟨n, d, hd⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
  have hdmem : (d : 𝓞 F) ∈ clearingIdeal x := ⟨n, hd⟩
  have hdnot : (d : 𝓞 F) ∉ v.asIdeal := d.prop
  by_contra h
  have heq := v.isMaximal.eq_of_le h le_sup_right
  have hmem : (d : 𝓞 F) ∈ clearingIdeal x ⊔ v.asIdeal :=
    (show clearingIdeal x ≤ clearingIdeal x ⊔ v.asIdeal from le_sup_left) hdmem
  exact hdnot (Eq.mp (congrArg (fun I : Ideal (𝓞 F) => (d : 𝓞 F) ∈ I) heq.symm) hmem)

private theorem clearing_ne_bot (x : F) : clearingIdeal x ≠ ⊥ := by
  obtain ⟨⟨n, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 F)) x
  intro h
  have : (d : 𝓞 F) ∈ clearingIdeal x := ⟨n, hd⟩
  rw [h, Ideal.mem_bot] at this
  exact (nonZeroDivisors.ne_zero d.prop) this

private theorem nonzero_congruent (D J : Ideal (𝓞 F)) (hD : D ≠ ⊥)
    (h : D ⊔ J = ⊤) : ∃ b ∈ D, b ≠ 0 ∧ b - 1 ∈ J := by
  have h1 : (1 : 𝓞 F) ∈ D ⊔ J := by rw [h]; trivial
  obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp h1
  by_cases hb0 : b = 0
  · have hc1 : c = 1 := by simpa [hb0] using hbc
    have hJ : J = ⊤ := (Ideal.eq_top_iff_one J).mpr (hc1 ▸ hc)
    obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
    exact ⟨d, hd, hd0, by simp [hJ]⟩
  · refine ⟨b, hb, hb0, ?_⟩
    have : b - 1 = -c := by rw [← hbc]; ring
    rw [this]
    exact J.neg_mem hc

private theorem clearing_modulus_coprime (S : Finset (HeightOneSpectrum (𝓞 F)))
    (m : 𝓞 F) (hm : m ≠ 0)
    (hSm : ∀ v : HeightOneSpectrum (𝓞 F), m ∈ v.asIdeal → v ∈ S)
    (x : F) (hx : ∀ v ∈ S, v.valuation F x ≤ 1) :
    clearingIdeal x ⊔ Ideal.span {m} = ⊤ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.ne_top_iff_exists_maximal.mp h
  have hmM : m ∈ M := hle ((show Ideal.span {m} ≤ clearingIdeal x ⊔ Ideal.span {m} from le_sup_right) (Ideal.subset_span (by simp)))
  have hM0 : M ≠ ⊥ := by
    intro heq
    exact hm (Ideal.mem_bot.mp (heq ▸ hmM))
  let v : HeightOneSpectrum (𝓞 F) := ⟨M, hM.isPrime, hM0⟩
  have hcop := clearing_coprime x v (hx v (hSm v hmM))
  have : clearingIdeal x ⊔ v.asIdeal ≤ M := sup_le (le_trans le_sup_left hle) le_rfl
  rw [hcop] at this
  exact hM.ne_top (top_unique this)

private theorem prime_not_mem_of_congruent (S : Finset (HeightOneSpectrum (𝓞 F)))
    (m b : 𝓞 F) (hb : b - 1 ∈ Ideal.span {m} * (∏ v ∈ S, v.asIdeal)) :
    ∀ v ∈ S, b ∉ v.asIdeal := by
  intro v hv hbv
  have hp : (∏ w ∈ S, w.asIdeal) ≤ v.asIdeal := by
    exact le_trans Ideal.prod_le_inf (Finset.inf_le hv)
  have hb1 : b - 1 ∈ v.asIdeal := hp (Ideal.mul_le_right hb)
  have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by
    have := v.asIdeal.sub_mem hbv hb1
    simpa using this
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

private theorem exterior_of_not_mem (S : Finset (HeightOneSpectrum (𝓞 F)))
    (b : 𝓞 F) (hb : ∀ v ∈ S, b ∉ v.asIdeal) :
    Ideal.span {b} ⊔ (∏ v ∈ S, v.asIdeal) = ⊤ := by
  apply Ideal.sup_prod_eq_top
  intro v hv
  by_contra h
  have heq := v.isMaximal.eq_of_le h le_sup_right
  have hmem : b ∈ Ideal.span {b} ⊔ v.asIdeal :=
    (show Ideal.span {b} ≤ Ideal.span {b} ⊔ v.asIdeal from le_sup_left) (Ideal.subset_span (by simp))
  exact hb v hv (heq.symm ▸ hmem)

theorem exists_primary_exterior_ratio
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m : 𝓞 F) (hm : m ≠ 0)
    (hSm : ∀ v : HeightOneSpectrum (𝓞 F), m ∈ v.asIdeal → v ∈ S)
    (a : Fˣ)
    (ha : ∀ v ∈ S, v.valuation F (a : F) = 1 ∧
      v.valuation F (((a : F) - 1) / (m : F)) ≤ 1) :
    ∃ α β : 𝓞 F,
      α ≠ 0 ∧ β ≠ 0 ∧
      α - 1 ∈ Ideal.span {m} ∧ β - 1 ∈ Ideal.span {m} ∧
      Ideal.span {α} ⊔ (∏ v ∈ S, v.asIdeal) = ⊤ ∧
      Ideal.span {β} ⊔ (∏ v ∈ S, v.asIdeal) = ⊤ ∧
      (a : F) = (α : F) / (β : F) := by
  let x : F := ((a : F) - 1) / (m : F)
  let D := clearingIdeal x
  let P : Ideal (𝓞 F) := ∏ v ∈ S, v.asIdeal
  have hDm : D ⊔ Ideal.span {m} = ⊤ :=
    clearing_modulus_coprime S m hm hSm x (fun v hv => (ha v hv).2)
  have hDP : D ⊔ P = ⊤ :=
    Ideal.sup_prod_eq_top (fun v hv => clearing_coprime x v (ha v hv).2)
  have hDmp : D ⊔ Ideal.span {m} * P = ⊤ := by
    rw [Ideal.sup_mul_eq_of_coprime_left hDm]
    exact hDP
  obtain ⟨β, hβD, hβ0, hβcon⟩ :=
    nonzero_congruent D (Ideal.span {m} * P) (clearing_ne_bot x) hDmp
  obtain ⟨n, hn⟩ := hβD
  let α : 𝓞 F := β + m * n
  have hmF : (m : F) ≠ 0 := by exact_mod_cast hm
  have hβF : (β : F) ≠ 0 := by exact_mod_cast hβ0
  have hα : (α : F) = (a : F) * (β : F) := by
    change ((β + m * n : 𝓞 F) : F) = (a : F) * (β : F)
    simp only [map_add, map_mul]
    change (β : F) + (m : F) * (n : F) = (a : F) * (β : F)
    rw [← hn]
    dsimp [x]
    field_simp
    <;> ring
  have hα0 : α ≠ 0 := by
    intro h
    have : (α : F) = 0 := by simp [h]
    rw [hα] at this
    exact (mul_ne_zero a.ne_zero hβF) this
  have hβm : β - 1 ∈ Ideal.span {m} := Ideal.mul_le_left hβcon
  have hαm : α - 1 ∈ Ideal.span {m} := by
    have hmn : m * n ∈ Ideal.span {m} :=
      (Ideal.span {m}).mul_mem_right n (Ideal.subset_span (by simp))
    have heq : α - 1 = (β - 1) + m * n := by dsimp [α]; ring
    rw [heq]
    exact (Ideal.span {m}).add_mem hβm hmn
  have hβnot := prime_not_mem_of_congruent S m β hβcon
  have hαnot : ∀ v ∈ S, α ∉ v.asIdeal := by
    intro v hv
    apply (v.valuation_eq_one_iff_notMem (K := F)).mp
    change v.valuation F (α : F) = 1
    rw [hα, map_mul, (ha v hv).1, one_mul]
    exact (v.valuation_eq_one_iff_notMem (K := F)).mpr (hβnot v hv)
  refine ⟨α, β, hα0, hβ0, hαm, hβm, exterior_of_not_mem S α hαnot,
    exterior_of_not_mem S β hβnot, ?_⟩
  exact (eq_div_iff hβF).mpr hα.symm

end
end DedekindZetaZeroFree.SArithmeticData.GaussCorrection.EisensteinExtensionArithmetic.FiniteNormalization

end

section

open scoped NumberField Classical nonZeroDivisors
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.SArithmeticData.GaussCorrection.EisensteinExtensionArithmetic

noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

namespace FiniteNormalizationTopology

open Filter Topology

variable {H G : Type*} [Group H] [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem extend_dense_character (e : H →* G) (he : DenseRange e)
    (d : H →* Circle) (K : OpenSubgroup G)
    (hK : ∀ a : H, e a ∈ K → d a = 1) :
    ∃ τ : G →* Circle, Continuous τ ∧ ∀ a : H, τ (e a) = d a := by
  let q := QuotientGroup.mk' K.toSubgroup
  let f := q.comp e
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K.toSubgroup x
    have hopen : IsOpen (q ⁻¹' {q g}) := by
      exact (isOpen_discrete {q g}).preimage continuous_quotient_mk'
    have hn : (q ⁻¹' {q g}).Nonempty := ⟨g, rfl⟩
    obtain ⟨a, ha⟩ := he.exists_mem_open hopen hn
    exact ⟨a, ha⟩
  have hk : f.ker ≤ d.ker := by
    intro a ha
    apply hK a
    exact (QuotientGroup.eq_one_iff _).mp ha
  let l := MonoidHom.liftOfSurjective f hs ⟨d, hk⟩
  let τ := l.comp q
  refine ⟨τ, ?_, ?_⟩
  · exact (continuous_of_discreteTopology : Continuous l).comp
      (continuous_quotient_mk' : Continuous q)
  · intro a
    exact MonoidHom.liftOfRightInverse_comp_apply f (Function.surjInv hs)
      (Function.rightInverse_surjInv hs) ⟨d, hk⟩ a

open scoped NumberField
open NumberField IsDedekindDomain
variable {F : Type} [Field F] [NumberField F]

theorem finite_diagonal_dense (A : SArithmeticData F) :
    DenseRange (fun a : Fˣ => (A.diagonal a).2) := by
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  let val : ((v : ↥A.Sf) → (v.val.adicCompletion F)ˣ) →
      ((v : ↥A.Sf) → v.val.adicCompletion F) := fun u v => (u v : v.val.adicCompletion F)
  have hv : IsOpenEmbedding val :=
    IsOpenEmbedding.piMap (fun v => IsOpenUnits.isOpenEmbedding_unitsVal)
  have hd : DenseRange (fun x : F => fun v : ↥A.Sf =>
      algebraMap F (v.val.adicCompletion F) x) := by
    have h := PoissonSFiniteDensity.diagonal_denseRange F A.Sf
    exact h.mono (by rintro x ⟨r, rfl⟩; exact ⟨(r : F), rfl⟩)
  obtain ⟨x, hx⟩ := hd.exists_mem_open (hv.isOpenMap _ hU) (hUne.image val)
  obtain ⟨u, hu, hux⟩ := hx
  by_cases hSf : A.Sf.Nonempty
  · obtain ⟨v, hv⟩ := hSf
    have hx0 : x ≠ 0 := by
      intro he
      have hh := congrFun hux ⟨v, hv⟩
      simp only [val, he, map_zero] at hh
      exact (u ⟨v, hv⟩).ne_zero hh
    refine ⟨(A.diagonal (Units.mk0 x hx0)).2, ?_, ⟨Units.mk0 x hx0, rfl⟩⟩
    convert hu using 1
    funext v
    apply Units.ext
    exact (congrFun hux v).symm
  · haveI : IsEmpty ↥A.Sf := ⟨fun v => hSf ⟨v.val, v.property⟩⟩
    obtain ⟨u, hu⟩ := hUne
    refine ⟨(A.diagonal (1 : Fˣ)).2, ?_, ⟨1, rfl⟩⟩
    convert hu using 1

end FiniteNormalizationTopology
 def infinityDiagonal (A : SArithmeticData F) (ι : DHCubic.E0 F A →+* ℂ)
    (w : InfinitePlace F) : Fˣ →* Circle :=
  if w.embedding.comp (algebraMap (DHCubic.E0 F A) F) = ι then
    Eisenstein.archimedeanAngular.comp (Units.map w.embedding.toMonoidHom)
  else (Eisenstein.archimedeanAngular.comp (Units.map w.embedding.toMonoidHom))⁻¹
private theorem infinityDiagonal_apply (A : SArithmeticData F)
    (ι : DHCubic.E0 F A →+* ℂ) (w : InfinitePlace F) (a : Fˣ) :
    (infinityDiagonal A ι w a : ℂ) =
      DHCubic.infinityComponent (DHCubic.E0 F A) F ι w (w.embedding (a : F)) := by
  unfold infinityDiagonal DHCubic.infinityComponent
  split_ifs
  · rfl
  · rw [DHCubic.star_angular _ ((map_ne_zero w.embedding).mpr a.ne_zero), zpow_neg_one]
    rfl
 def infinityDiagonalProduct (A : SArithmeticData F)
    (ι : DHCubic.E0 F A →+* ℂ) : Fˣ →* Circle :=
  ∏ w : InfinitePlace F, infinityDiagonal A ι w
private theorem infinityDiagonalProduct_apply (A : SArithmeticData F)
    (ι : DHCubic.E0 F A →+* ℂ) (a : Fˣ) :
    (infinityDiagonalProduct A ι a : ℂ) =
      ∏ w : InfinitePlace F,
        DHCubic.infinityComponent (DHCubic.E0 F A) F ι w (w.embedding (a : F)) := by
  change Circle.coeHom ((∏ w : InfinitePlace F, infinityDiagonal A ι w) a) = _
  rw [MonoidHom.finsetProd_apply, map_prod]
  exact Finset.prod_congr rfl (fun w _ => infinityDiagonal_apply A ι w a)

def principalDiscrepancy (A : SArithmeticData F) (ι : DHCubic.E0 F A →+* ℂ) :
    Fˣ →* Circle :=
  ((Classical.choose (exists_fractional_ideal_character A ι).exists).comp
    (ClassCharacterSteps.principalIdealMap A)) * (infinityDiagonalProduct A ι)⁻¹

theorem principalDiscrepancy_apply (A : SArithmeticData F)
    (ι : DHCubic.E0 F A →+* ℂ) (a : Fˣ) :
    (principalDiscrepancy A ι a : ℂ) =
      ((Classical.choose (exists_fractional_ideal_character A ι).exists)
        (ClassCharacterSteps.principalIdealMap A a) : ℂ) *
      (∏ w : InfinitePlace F,
        DHCubic.infinityComponent (DHCubic.E0 F A) F ι w
          (w.embedding (a : F)))⁻¹ := by
  simp only [principalDiscrepancy, MonoidHom.mul_apply, MonoidHom.comp_apply,
    MonoidHom.inv_apply, Circle.coe_mul, Circle.coe_inv, infinityDiagonalProduct_apply]

theorem principalDiscrepancy_primary_congruence (A : SArithmeticData F)
    (ι : DHCubic.E0 F A →+* ℂ) (α : 𝓞 F) (hα : α ≠ 0)
    (hα3 : α - 1 ∈ Ideal.span {(3 : 𝓞 F)})
    (I : A.Exterior) (hI : I.val = Ideal.span {α})
    (a : Fˣ) (ha : (a : F) = (α : F)) :
    principalDiscrepancy A ι a = 1 := by
  let r : A.R := algebraMap (𝓞 F) A.R α
  have hr : A.Generates I r := by
    constructor
    · intro h
      apply hα
      apply (IsFractionRing.injective (𝓞 F) F)
      have h' := congrArg (fun x : A.R => (x : F)) h
      simpa [r] using h'
    · change Ideal.span {algebraMap (𝓞 F) A.R α} = Ideal.map _ I.val
      rw [hI, Ideal.map_span, Set.image_singleton]
  have har : (a : F) = (r : F) := by simpa [r] using ha
  have hp : ClassCharacterGluing.exteriorFractionalUnit A I =
      ClassCharacterSteps.principalIdealMap A a :=
    ClassCharacterGluing.exteriorFractionalUnit_generator A I a r hr har
  have hk := Classical.choose_spec (exists_fractional_ideal_character A ι).exists I
  rw [hp] at hk
  have hl := DHCubic.lambdaF_principal_congruence (DHCubic.E0 F A) F ι α hα hα3
  change DHCubic.lambda F A ι (Ideal.span {α}) = _ at hl
  rw [hI, hl] at hk
  apply Circle.ext
  rw [principalDiscrepancy_apply, hk, ha]
  have hn : (∏ w : InfinitePlace F,
      DHCubic.infinityComponent (DHCubic.E0 F A) F ι w (w.embedding (α : F))) ≠ 0 := by
    rw [← ha, ← infinityDiagonalProduct_apply A ι a]
    exact Circle.coe_ne_zero _
  simpa using mul_inv_cancel₀ hn

theorem principalDiscrepancy_primary_ratio (A : SArithmeticData F)
    (ι : DHCubic.E0 F A →+* ℂ)
    (α β : 𝓞 F) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hα3 : α - 1 ∈ Ideal.span {(3 : 𝓞 F)})
    (hβ3 : β - 1 ∈ Ideal.span {(3 : 𝓞 F)})
    (I J : A.Exterior) (hI : I.val = Ideal.span {α})
    (hJ : J.val = Ideal.span {β}) (a : Fˣ)
    (ha : (a : F) = (α : F) / (β : F)) :
    principalDiscrepancy A ι a = 1 := by
  have hα0 : (α : F) ≠ 0 := fun h => hα ((IsFractionRing.injective (𝓞 F) F) (by simpa using h))
  have hβ0 : (β : F) ≠ 0 := fun h => hβ ((IsFractionRing.injective (𝓞 F) F) (by simpa using h))
  let aα : Fˣ := Units.mk0 (α : F) hα0
  let aβ : Fˣ := Units.mk0 (β : F) hβ0
  have ha' : a = aα / aβ := by
    apply Units.ext
    simpa [aα, aβ, Units.val_div_eq_div_val] using ha
  rw [ha', map_div]
  rw [principalDiscrepancy_primary_congruence A ι α hα hα3 I hI aα rfl,
    principalDiscrepancy_primary_congruence A ι β hβ hβ3 J hJ aβ rfl]
  simp

theorem finite_normalization_of_open_conductor (A : SArithmeticData F)
    (ι : DHCubic.E0 F A →+* ℂ)
    (K : OpenSubgroup ((v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ))
    (hK : ∀ a : Fˣ, (A.diagonal a).2 ∈ K → principalDiscrepancy A ι a = 1) :
    ∃ τ : ((v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ) →* Circle,
      Continuous τ ∧ ∀ a : Fˣ,
        (τ ((A.diagonal a).2) : ℂ) =
          ((Classical.choose (exists_fractional_ideal_character A ι).exists)
            (ClassCharacterSteps.principalIdealMap A a) : ℂ) *
            (∏ w : InfinitePlace F,
              DHCubic.infinityComponent (DHCubic.E0 F A) F ι w
                (w.embedding (a : F)))⁻¹ := by
  obtain ⟨τ, hτ, hd⟩ := FiniteNormalizationTopology.extend_dense_character
    ((MonoidHom.snd _ _).comp A.diagonal)
    (FiniteNormalizationTopology.finite_diagonal_dense A) (principalDiscrepancy A ι) K hK
  refine ⟨τ, hτ, ?_⟩
  intro a
  exact (congrArg (fun z : Circle => (z : ℂ)) (hd a)).trans
    (principalDiscrepancy_apply A ι a)

theorem exists_finite_normalization (A : SArithmeticData F)
    (ι : DHCubic.E0 F A →+* ℂ) :
    let κ := Classical.choose (exists_fractional_ideal_character A ι).exists
    ∃ τ : ((v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ) →* Circle,
      Continuous τ ∧ ∀ a : Fˣ,
        (τ ((A.diagonal a).2) : ℂ) =
          (κ (ClassCharacterSteps.principalIdealMap A a) : ℂ) *
            (∏ w : InfinitePlace F,
              DHCubic.infinityComponent (DHCubic.E0 F A) F ι w
                (w.embedding (a : F)))⁻¹ := by
  have h3 : (3 : 𝓞 F) ≠ 0 := by norm_num
  obtain ⟨K, hK⟩ := FiniteNormalization.exists_congruence_open_subgroup A.Sf 3 h3
  apply finite_normalization_of_open_conductor A ι K
  intro a ha
  have hS3 : ∀ v : HeightOneSpectrum (𝓞 F), (3 : 𝓞 F) ∈ v.asIdeal → v ∈ A.Sf := by
    intro v hv
    apply A.above_six v
    have h6 := v.asIdeal.mul_mem_left (2 : 𝓞 F) hv
    norm_num at h6 ⊢
    exact h6
  obtain ⟨α, β, hα, hβ, hα3, hβ3, hαS, hβS, hab⟩ :=
    FiniteNormalization.exists_primary_exterior_ratio A.Sf 3 h3 hS3 a (hK a ha)
  let I : A.Exterior := ⟨Ideal.span {α}, by
    simpa only [Ideal.span_singleton_eq_bot, ne_eq] using hα, hαS⟩
  let J : A.Exterior := ⟨Ideal.span {β}, by
    simpa only [Ideal.span_singleton_eq_bot, ne_eq] using hβ, hβS⟩
  exact principalDiscrepancy_primary_ratio A ι α β hα hβ hα3 hβ3 I J rfl rfl a hab

end
end DedekindZetaZeroFree.SArithmeticData.GaussCorrection.EisensteinExtensionArithmetic

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SArithmeticData.GaussCorrection
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

namespace EisensteinInfinityRecipe

def angularCompletion (w : InfinitePlace F) : w.Completionˣ →* Circle :=
  Eisenstein.archimedeanAngular.comp
    (Units.map (InfinitePlace.Completion.extensionEmbedding w).toMonoidHom)

theorem continuous_angularCompletion (w : InfinitePlace F) :
    Continuous (angularCompletion w) := by
  exact Eisenstein.continuous_archimedeanAngular.comp
    ((InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.units_map _)

def character (A : SArithmeticData F) (σ : F →+* ℂ) (w : InfinitePlace F) :
    w.Completionˣ →* Circle :=
  if w.embedding.comp (algebraMap (DHCubic.E0 F A) F) =
      σ.comp (algebraMap (DHCubic.E0 F A) F) then
    (angularCompletion w)⁻¹ else angularCompletion w

theorem character_apply (A : SArithmeticData F) (σ : F →+* ℂ)
    (w : InfinitePlace F) (z : w.Completionˣ) :
    (character A σ w z : ℂ) =
      (DHCubic.infinityComponent (DHCubic.E0 F A) F
        (σ.comp (algebraMap (DHCubic.E0 F A) F)) w
        (InfinitePlace.Completion.extensionEmbedding w (z : w.Completion)))⁻¹ := by
  have hz : InfinitePlace.Completion.extensionEmbedding w (z : w.Completion) ≠ 0 :=
    (map_ne_zero (InfinitePlace.Completion.extensionEmbedding w)).mpr z.ne_zero
  unfold character DHCubic.infinityComponent
  split_ifs
  · simp [angularCompletion, DHCubic.angular]
  · rw [DHCubic.star_angular _ hz, zpow_neg_one, inv_inv]
    rfl

theorem continuous_character (A : SArithmeticData F) (σ : F →+* ℂ)
    (w : InfinitePlace F) : Continuous (character A σ w) := by
  unfold character
  split_ifs
  · exact (continuous_angularCompletion w).inv
  · exact continuous_angularCompletion w

def product (A : SArithmeticData F) (σ : F →+* ℂ) : A.G →* Circle where
  toFun y := ∏ w : InfinitePlace F, character A σ w (y.1 w)
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]

theorem continuous_product (A : SArithmeticData F) (σ : F →+* ℂ) :
    Continuous (product A σ) := by
  apply continuous_finsetProd
  intro w _
  exact (continuous_character A σ w).comp ((continuous_apply w).comp continuous_fst)

theorem character_diagonal (A : SArithmeticData F) (σ : F →+* ℂ)
    (w : InfinitePlace F) (a : Fˣ) :
    (character A σ w ((A.diagonal a).1 w) : ℂ) =
      (DHCubic.infinityComponent (DHCubic.E0 F A) F
        (σ.comp (algebraMap (DHCubic.E0 F A) F)) w (w.embedding (a : F)))⁻¹ := by
  rw [character_apply]
  congr 2
  change InfinitePlace.Completion.extensionEmbedding w
    (algebraMap F (NumberField.InfiniteAdeleRing F) (a : F) w) = _
  rw [NumberField.InfiniteAdeleRing.algebraMap_apply]
  simp

end EisensteinInfinityRecipe

namespace EisensteinIdelicDescent

open scoped nonZeroDivisors

theorem continuous_glue (A : SArithmeticData F) (χ : A.G →* Circle)
    (κ : (FractionalIdeal A.R⁰ F)ˣ →* Circle)
    (hχ : Continuous χ)
    (hprincipal : ∀ a : Fˣ,
      κ (ClassCharacterSteps.principalIdealMap A a) = χ (A.diagonal a)) :
    ∃ Φ : A.ArithmeticIdeleClasses →* Circle,
      Continuous Φ ∧ ∀ x : NumberField.IdeleGroup (𝓞 F) F,
        Φ (QuotientGroup.mk x) = ClassCharacterSteps.rawCharacter A χ κ x := by
  have hs (a : Fˣ) :
      ClassCharacterSteps.sRestriction A
        (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a) = A.diagonal a := by
    ext <;> rfl
  have hi (a : Fˣ) :
      ClassCharacterSteps.exteriorIdealMap A
        (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a) =
          ClassCharacterSteps.principalIdealMap A a := by
    change Units.map (FractionalIdeal.extendedHom (K := F) F A.R).toMonoidHom
      (_root_.IdeleGroup.fractionalIdeal (_root_.IdeleGroup.principalIdele F a)) = _
    rw [_root_.IdeleGroup.fractionalIdeal_principalIdele]
    apply Units.ext
    simp only [Units.coe_map, MonoidHom.coe_coe, coe_toPrincipalIdeal]
    change (FractionalIdeal.extendedHom F A.R)
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F)) =
        FractionalIdeal.spanSingleton A.R⁰ (a : F)
    rw [FractionalIdeal.extendedHom_spanSingleton (A := 𝓞 F) (K := F) F A.R]
    congr 1
    have hm : (IsFractionRing.map (K := F) (L := F)
        (FaithfulSMul.algebraMap_injective (𝓞 F) A.R)) = RingHom.id F := by
      apply IsLocalization.ringHom_ext (𝓞 F)⁰
      ext x
      simp only [RingHom.comp_apply, RingHom.id_apply, IsFractionRing.map,
        IsLocalization.map_eq]
      exact (IsScalarTower.algebraMap_apply (𝓞 F) A.R F x).symm
    rw [hm]
    rfl
  have hker : NumberField.IdeleGroup.principalSubgroup (𝓞 F) F ≤
      (ClassCharacterSteps.rawCharacter A χ κ).ker := by
    rintro x ⟨a, rfl⟩
    change κ (ClassCharacterSteps.exteriorIdealMap A _) *
      (χ (ClassCharacterSteps.sRestriction A _))⁻¹ = 1
    rw [hi, hs, hprincipal]
    exact mul_inv_cancel _
  let Φ : A.ArithmeticIdeleClasses →* Circle :=
    QuotientGroup.lift _ (ClassCharacterSteps.rawCharacter A χ κ) hker
  have heval : ∀ x : NumberField.IdeleGroup (𝓞 F) F,
      Φ (QuotientGroup.mk x) = ClassCharacterSteps.rawCharacter A χ κ x :=
    fun _ => rfl
  exact ⟨Φ, ClassCharacterSteps.glued_character_continuous A χ κ Φ heval hχ, heval⟩

theorem glued_infinity (A : SArithmeticData F) (χ : A.G →* Circle)
    (κ : (FractionalIdeal A.R⁰ F)ˣ →* Circle)
    (Φ : A.ArithmeticIdeleClasses →* Circle)
    (heval : ∀ x : NumberField.IdeleGroup (𝓞 F) F,
      Φ (QuotientGroup.mk x) = ClassCharacterSteps.rawCharacter A χ κ x)
    (w : InfinitePlace F) (z : w.Completionˣ) :
    A.ideleInfiniteComponent Φ w z = (χ (Pi.mulSingle w z, 1))⁻¹ := by
  have h := (ClassCharacterSteps.glued_character_local_components A χ κ Φ heval).1
    (Pi.mulSingle w z, 1)
  simp only [Pi.mulSingle_apply, map_one, inv_one, Finset.prod_const_one,
    mul_one] at h
  have hp : (∏ x : InfinitePlace F,
      Φ (NumberField.IdeleClassGroup.ofCompletion (𝓞 F) F x (Pi.mulSingle (M := fun u : InfinitePlace F => u.Completionˣ) w z x))) =
        A.ideleInfiniteComponent Φ w z := by
    rw [Finset.prod_eq_single w]
    · simp [ideleInfiniteComponent]
    · intro u _ hu
      rw [Pi.mulSingle_eq_of_ne hu, map_one, map_one]
    · simp
  simpa only [Finset.prod_inv_distrib, inv_inv, hp, Pi.one_apply, map_one,
    Finset.prod_const_one, inv_one, mul_one] using congrArg Inv.inv h

def sCharacter (A : SArithmeticData F) (σ : F →+* ℂ)
    (τ : ((v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ) →* Circle) :
    A.G →* Circle :=
  (τ.comp (MonoidHom.snd _ _)) * (EisensteinInfinityRecipe.product A σ)⁻¹

theorem continuous_sCharacter (A : SArithmeticData F) (σ : F →+* ℂ)
    (τ : ((v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ) →* Circle)
    (hτ : Continuous τ) : Continuous (sCharacter A σ τ) := by
  exact (hτ.comp continuous_snd).mul (EisensteinInfinityRecipe.continuous_product A σ).inv

theorem sCharacter_infinity (A : SArithmeticData F) (σ : F →+* ℂ)
    (τ : ((v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ) →* Circle)
    (w : InfinitePlace F) (z : w.Completionˣ) :
    (sCharacter A σ τ (Pi.mulSingle w z, 1))⁻¹ =
      EisensteinInfinityRecipe.character A σ w z := by
  change (τ 1 * (∏ u : InfinitePlace F, EisensteinInfinityRecipe.character A σ u
    (Pi.mulSingle (M := fun u : InfinitePlace F => u.Completionˣ) w z u))⁻¹)⁻¹ = _
  rw [map_one, one_mul, inv_inv]
  rw [Finset.prod_eq_single w]
  · simp
  · intro u _ h
    rw [Pi.mulSingle_eq_of_ne h, map_one]
  · simp

theorem assemble (A : SArithmeticData F) (σ : F →+* ℂ)
    (κ : (FractionalIdeal A.R⁰ F)ˣ →* Circle)
    (τ : ((v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ) →* Circle)
    (hτ : Continuous τ)
    (hprincipal : ∀ a : Fˣ,
      τ ((A.diagonal a).2) = κ (ClassCharacterSteps.principalIdealMap A a) *
        EisensteinInfinityRecipe.product A σ (A.diagonal a))
    (hideal : ∀ I : A.Exterior,
      (κ (ClassCharacterGluing.exteriorFractionalUnit A I) : ℂ) =
        DHCubic.lambda F A (σ.comp (algebraMap (DHCubic.E0 F A) F)) I.val) :
    ∃ Λ : A.ArithmeticIdeleClasses →* Circle,
      Continuous Λ ∧ A.IdeleCharacterUnramifiedOutside Λ ∧
      (∀ (I : A.Exterior) (x : NumberField.IdeleGroup (𝓞 F) F),
        A.RepresentsExteriorIdeal I x →
          (Λ (QuotientGroup.mk x) : ℂ) =
            DHCubic.lambda F A (σ.comp (algebraMap (DHCubic.E0 F A) F)) I.val) ∧
      (∀ (w : InfinitePlace F) (z : w.Completionˣ),
        (A.ideleInfiniteComponent Λ w z : ℂ) =
          (DHCubic.infinityComponent (DHCubic.E0 F A) F
            (σ.comp (algebraMap (DHCubic.E0 F A) F)) w
            (InfinitePlace.Completion.extensionEmbedding w (z : w.Completion)))⁻¹) := by
  have hp (a : Fˣ) : κ (ClassCharacterSteps.principalIdealMap A a) =
      sCharacter A σ τ (A.diagonal a) := by
    change _ = τ ((A.diagonal a).2) *
      (EisensteinInfinityRecipe.product A σ (A.diagonal a))⁻¹
    rw [hprincipal, mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨Λ, hΛ, heval⟩ := continuous_glue A (sCharacter A σ τ) κ
    (continuous_sCharacter A σ τ hτ) hp
  refine ⟨Λ, hΛ,
    (ClassCharacterSteps.glued_character_local_components A (sCharacter A σ τ) κ Λ heval).2,
    ?_, ?_⟩
  · intro I x hx
    obtain ⟨hs, hi⟩ := ClassCharacterSteps.exterior_representative_maps A I x hx.1 hx.2.1 hx.2.2
    rw [heval]
    change ((κ (ClassCharacterSteps.exteriorIdealMap A x) *
      (sCharacter A σ τ (ClassCharacterSteps.sRestriction A x))⁻¹ : Circle) : ℂ) = _
    rw [hs, map_one, inv_one, mul_one, hi]
    exact hideal I
  · intro w z
    rw [glued_infinity A (sCharacter A σ τ) κ Λ heval, sCharacter_infinity]
    exact EisensteinInfinityRecipe.character_apply A σ w z

end EisensteinIdelicDescent

theorem eisensteinExtension (A : SArithmeticData F) (σ : F →+* ℂ) :
    ∃ Λ : A.ArithmeticIdeleClasses →* Circle,
      Continuous Λ ∧ A.IdeleCharacterUnramifiedOutside Λ ∧
      (∀ (I : A.Exterior) (x : NumberField.IdeleGroup (𝓞 F) F),
        A.RepresentsExteriorIdeal I x →
          (Λ (QuotientGroup.mk x) : ℂ) =
            DHCubic.lambda F A (σ.comp (algebraMap (DHCubic.E0 F A) F)) I.val) ∧
      (∀ (w : InfinitePlace F) (z : w.Completionˣ),
        (A.ideleInfiniteComponent Λ w z : ℂ) =
          (DHCubic.infinityComponent (DHCubic.E0 F A) F
            (σ.comp (algebraMap (DHCubic.E0 F A) F)) w
            (InfinitePlace.Completion.extensionEmbedding w (z : w.Completion)))⁻¹) := by
  let ι := σ.comp (algebraMap (DHCubic.E0 F A) F)
  let κ := Classical.choose
    (EisensteinExtensionArithmetic.exists_fractional_ideal_character A ι).exists
  have hideal : ∀ I : A.Exterior,
      (κ (ClassCharacterGluing.exteriorFractionalUnit A I) : ℂ) =
        DHCubic.lambda F A ι I.val :=
    Classical.choose_spec
      (EisensteinExtensionArithmetic.exists_fractional_ideal_character A ι).exists
  obtain ⟨τ, hτ, hprincipal⟩ :=
    EisensteinExtensionArithmetic.exists_finite_normalization A ι
  apply EisensteinIdelicDescent.assemble A σ κ τ hτ ?_ hideal
  intro a
  apply Circle.coe_injective
  rw [Circle.coe_mul, hprincipal]
  congr 1
  change _ = Circle.coeHom
    (∏ w : InfinitePlace F, EisensteinInfinityRecipe.character A σ w ((A.diagonal a).1 w))
  rw [map_prod]
  change (∏ w, DHCubic.infinityComponent (DHCubic.E0 F A) F ι w
    (w.embedding (a : F)))⁻¹ =
      ∏ w, (EisensteinInfinityRecipe.character A σ w ((A.diagonal a).1 w) : ℂ)
  simp_rw [EisensteinInfinityRecipe.character_diagonal]
  rw [Finset.prod_inv_distrib]

end
end DedekindZetaZeroFree.SArithmeticData.GaussCorrection

end

end
