-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.ThreeThresholdOptimization
section






namespace DedekindZetaZeroFree.LargeSieve.Sieve

private lemma key_sqrt_le (A b P₁ P₂ : ℝ) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hP₁ : 1 ≤ P₁) (hP₂ : 1 ≤ P₂) :
    Real.sqrt ((2*A + b*P₁) * (2*A + b*P₂)) ≤ 2*A + b*(P₁*P₂) := by
  have hP₁0 : 0 ≤ P₁ := le_trans zero_le_one hP₁
  have hP₂0 : 0 ≤ P₂ := le_trans zero_le_one hP₂
  have hZ : 0 ≤ 2*A + b*(P₁*P₂) := by
    have := mul_nonneg hb (mul_nonneg hP₁0 hP₂0); linarith
  rw [Real.sqrt_le_left hZ]
  have hsum : P₁ + P₂ ≤ 2*(P₁*P₂) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hP₁) (sub_nonneg.mpr hP₂)]
  have hmul1 : 2*A*b*(P₁+P₂) ≤ 2*A*b*(2*(P₁*P₂)) :=
    mul_le_mul_of_nonneg_left hsum (by nlinarith [mul_nonneg hA hb])
  have hmul2 : 0 ≤ b^2*(P₁*P₂)*(P₁*P₂-1) := by
    have : 0 ≤ P₁*P₂-1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hP₁) (sub_nonneg.mpr hP₂)]
    positivity
  nlinarith [hmul1, hmul2]

private lemma envelope (A b P₁ P₂ U₁ U₂ L : ℝ)
    (hA : 0 < A) (hb : 0 ≤ b) (hP₁ : 1 ≤ P₁) (hP₂ : 1 ≤ P₂)
    (hP₁A : P₁ ≤ 2*A) (hP₂A : P₂ ≤ 2*A)
    (hU₁ : 0 ≤ U₁) (hU₂ : 0 ≤ U₂) (hL : 0 ≤ L)
    (hb₁ : U₁ ≤ L*(max 1 (A/P₁)+b)) (hb₂ : U₂ ≤ L*(max 1 (A/P₂)+b)) :
    Real.sqrt (U₁*U₂) ≤ L*(2*A + b*(P₁*P₂))/Real.sqrt (P₁*P₂) := by
  have hP₁0 : 0 < P₁ := lt_of_lt_of_le zero_lt_one hP₁
  have hP₂0 : 0 < P₂ := lt_of_lt_of_le zero_lt_one hP₂
  have hP0 : 0 < P₁*P₂ := mul_pos hP₁0 hP₂0
  have hmax₁ : max 1 (A/P₁) ≤ 2*A/P₁ := by
    rw [max_le_iff]
    exact ⟨by rw [le_div_iff₀ hP₁0]; linarith,
           div_le_div_of_nonneg_right (by linarith) hP₁0.le⟩
  have hmax₂ : max 1 (A/P₂) ≤ 2*A/P₂ := by
    rw [max_le_iff]
    exact ⟨by rw [le_div_iff₀ hP₂0]; linarith,
           div_le_div_of_nonneg_right (by linarith) hP₂0.le⟩
  have hU₁' : U₁ ≤ L*(2*A/P₁ + b) :=
    le_trans hb₁ (mul_le_mul_of_nonneg_left (by linarith [hmax₁]) hL)
  have hU₂' : U₂ ≤ L*(2*A/P₂ + b) :=
    le_trans hb₂ (mul_le_mul_of_nonneg_left (by linarith [hmax₂]) hL)
  have hx0 : 0 ≤ 2*A/P₁ + b := by positivity
  have hy0 : 0 ≤ 2*A/P₂ + b := by positivity
  have hprod : Real.sqrt (U₁*U₂) ≤ L*Real.sqrt ((2*A/P₁+b)*(2*A/P₂+b)) := by
    have hmul : U₁*U₂ ≤ (L*(2*A/P₁+b))*(L*(2*A/P₂+b)) :=
      mul_le_mul hU₁' hU₂' hU₂ (mul_nonneg hL hx0)
    have hs := Real.sqrt_le_sqrt hmul
    have heq : Real.sqrt ((L*(2*A/P₁+b))*(L*(2*A/P₂+b)))
        = L*Real.sqrt ((2*A/P₁+b)*(2*A/P₂+b)) := by
      rw [show (L*(2*A/P₁+b))*(L*(2*A/P₂+b)) = L*L*((2*A/P₁+b)*(2*A/P₂+b)) by ring,
          Real.sqrt_mul (mul_nonneg hL hL), Real.sqrt_mul_self hL]
    rw [heq] at hs
    exact hs
  have hsplit : Real.sqrt ((2*A/P₁+b)*(2*A/P₂+b))
      = Real.sqrt ((2*A+b*P₁)*(2*A+b*P₂))/Real.sqrt (P₁*P₂) := by
    have heq : (2*A/P₁+b)*(2*A/P₂+b) = (2*A+b*P₁)*(2*A+b*P₂)/(P₁*P₂) := by
      field_simp <;> ring
    rw [heq, Real.sqrt_div (by positivity : (0:ℝ) ≤ (2*A+b*P₁)*(2*A+b*P₂)) (P₁*P₂)]
  have hkey : Real.sqrt ((2*A+b*P₁)*(2*A+b*P₂)) ≤ 2*A + b*(P₁*P₂) :=
    key_sqrt_le A b P₁ P₂ hA.le hb hP₁ hP₂
  have hfin : Real.sqrt ((2*A/P₁+b)*(2*A/P₂+b)) ≤ (2*A + b*(P₁*P₂))/Real.sqrt (P₁*P₂) := by
    rw [hsplit]
    exact div_le_div_of_nonneg_right hkey (Real.sqrt_nonneg _)
  calc Real.sqrt (U₁*U₂) ≤ L*Real.sqrt ((2*A/P₁+b)*(2*A/P₂+b)) := hprod
    _ ≤ L*((2*A + b*(P₁*P₂))/Real.sqrt (P₁*P₂)) := mul_le_mul_of_nonneg_left hfin hL
    _ = L*(2*A + b*(P₁*P₂))/Real.sqrt (P₁*P₂) := by rw [mul_div_assoc]

private lemma sqrt_div_mul_sqrt (M B : ℝ) (hM : 0 < M) (hB : 0 < B) :
    Real.sqrt (M/B) * Real.sqrt (B*M) = M := by
  have h1 : Real.sqrt (M/B) * Real.sqrt (B*M) = Real.sqrt ((M/B)*(B*M)) :=
    (Real.sqrt_mul (div_nonneg hM.le hB.le) (B*M)).symm
  have h2 : (M/B)*(B*M) = M*M := by field_simp <;> ring
  rw [h1, h2, Real.sqrt_mul_self hM.le]

private lemma rpow_mul_sqrt_div (M B α : ℝ) (hM : 0 < M) (hB : 0 < B) :
    B^α * Real.sqrt (M/B) = Real.sqrt M * B^(α - 1/2) := by
  have h1 : Real.sqrt (M/B) = Real.sqrt M / Real.sqrt B := Real.sqrt_div hM.le B
  rw [h1]
  simp only [Real.sqrt_eq_rpow]
  rw [Real.rpow_sub hB, mul_div_assoc', mul_div_assoc']
  ring

private lemma mul_rpow_div_sqrt (M B α : ℝ) (hM : 0 < M) (hB : 0 < B) :
    M * B^α / Real.sqrt (B*M) = Real.sqrt M * B^(α - 1/2) := by
  have h := sqrt_div_mul_sqrt M B hM hB
  have hne : Real.sqrt (B*M) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos hB hM))
  have hstep : (Real.sqrt (M/B) * Real.sqrt (B*M)) * B^α / Real.sqrt (B*M)
      = Real.sqrt (M/B) * B^α := by
    rw [mul_assoc, mul_div_assoc, mul_div_cancel_left₀ (B^α) hne]
  calc M * B^α / Real.sqrt (B*M)
      = (Real.sqrt (M/B) * Real.sqrt (B*M)) * B^α / Real.sqrt (B*M) :=
        congrArg (fun z => z * B^α / Real.sqrt (B*M)) h.symm
    _ = Real.sqrt (M/B) * B^α := hstep
    _ = B^α * Real.sqrt (M/B) := by ring
    _ = Real.sqrt M * B^(α - 1/2) := rpow_mul_sqrt_div M B α hM hB

theorem bilinear_rectangle_three_thresholds
    (M N n B α P₁ P₂ U₁ U₂ L : ℝ)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hn : 1 ≤ n) (hB : 1 ≤ B)
    (hnN : n ≤ 2 * N) (hα : α ∈ Set.Icc (1 : ℝ) 2)
    (hP₁ : P₁ ∈ Set.Icc (1 : ℝ) (2 * (N / n)))
    (hP₂ : P₂ ∈ Set.Icc (1 : ℝ) (2 * (N / n)))
    (hU₁ : 0 ≤ U₁) (hU₂ : 0 ≤ U₂) (hL : 0 ≤ L)
    (hbound₁ : U₁ ≤ L * (max 1 ((N / n) / P₁) + Real.rpow B α))
    (hbound₂ : U₂ ≤ L * (max 1 ((N / n) / P₂) + Real.rpow B α)) :
    (∀ c : ℝ, 0 < c →
      c * N / (n * Real.sqrt (B * M)) ≤ P₁ * P₂ →
      Real.sqrt (M / B) * Real.sqrt (U₁ * U₂ / (P₁ * P₂)) ≤
        L * (2 * M / c + Real.sqrt M * Real.rpow B (α - 1 / 2))) ∧
    (∀ c t : ℝ, 0 < c → 1 ≤ t →
      c * Real.sqrt (M / B) / (n * t) ≤ P₁ * P₂ →
      Real.sqrt (M / B) * Real.sqrt (U₁ * U₂ / (P₁ * P₂)) ≤
        L * (2 * N * t / c + Real.sqrt M * Real.rpow B (α - 1 / 2))) ∧
    (∀ t : ℝ, 1 ≤ t →
      P₁ * P₂ ≤ t * N / Real.sqrt (B * M) →
      (n * M / N) * Real.sqrt ((P₁ * P₂) * U₁ * U₂) ≤
        L * (2 * M + n * t * (Real.sqrt M * Real.rpow B (α - 1 / 2)))) ∧
    (∀ t k : ℝ, 1 ≤ t → 0 ≤ k → k ≤ n * M / N →
      P₁ * P₂ ≤ t * N / Real.sqrt (B * M) →
      k * Real.sqrt ((P₁ * P₂) * U₁ * U₂) ≤
        L * (2 * M + n * t * (Real.sqrt M * Real.rpow B (α - 1 / 2)))) := by
  have hMpos : 0 < M := by linarith
  have hNpos : 0 < N := by linarith
  have hnpos : 0 < n := by linarith
  have hBpos : 0 < B := by linarith
  have hP₁1 : 1 ≤ P₁ := hP₁.1
  have hP₂1 : 1 ≤ P₂ := hP₂.1
  have hP₁le : P₁ ≤ 2*(N/n) := hP₁.2
  have hP₂le : P₂ ≤ 2*(N/n) := hP₂.2
  have hP₁pos : 0 < P₁ := by linarith
  have hP₂pos : 0 < P₂ := by linarith
  have hPpos : 0 < P₁*P₂ := mul_pos hP₁pos hP₂pos
  have hb : 0 ≤ Real.rpow B α := Real.rpow_nonneg hBpos.le α
  have hA : 0 < N/n := div_pos hNpos hnpos
  have henv : Real.sqrt (U₁*U₂) ≤ L*(2*(N/n) + Real.rpow B α*(P₁*P₂))/Real.sqrt (P₁*P₂) :=
    envelope (N/n) (Real.rpow B α) P₁ P₂ U₁ U₂ L hA hb hP₁1 hP₂1 hP₁le hP₂le hU₁ hU₂ hL hbound₁ hbound₂
  have hst : Real.sqrt (M/B)*Real.sqrt (B*M) = M := sqrt_div_mul_sqrt M B hMpos hBpos
  have hbs : Real.rpow B α * Real.sqrt (M/B) = Real.sqrt M * Real.rpow B (α - 1/2) :=
    rpow_mul_sqrt_div M B α hMpos hBpos
  have hbP : M * Real.rpow B α / Real.sqrt (B*M) = Real.sqrt M * Real.rpow B (α - 1/2) :=
    mul_rpow_div_sqrt M B α hMpos hBpos
  have hsplit : Real.sqrt (U₁*U₂/(P₁*P₂)) = Real.sqrt (U₁*U₂)/Real.sqrt (P₁*P₂) :=
    Real.sqrt_div (mul_nonneg hU₁ hU₂) (P₁*P₂)
  have hsqrtPpos : 0 < Real.sqrt (P₁*P₂) := Real.sqrt_pos.mpr hPpos
  have hboundU : Real.sqrt (U₁*U₂)/Real.sqrt (P₁*P₂)
      ≤ L*(2*(N/n)+Real.rpow B α*(P₁*P₂))/(P₁*P₂) := by
    have h := div_le_div_of_nonneg_right henv (Real.sqrt_nonneg (P₁*P₂))
    rw [div_div, Real.mul_self_sqrt hPpos.le] at h
    exact h
  have hsp : Real.sqrt ((P₁*P₂)*U₁*U₂) = Real.sqrt (P₁*P₂)*Real.sqrt (U₁*U₂) := by
    rw [show (P₁*P₂)*U₁*U₂ = (P₁*P₂)*(U₁*U₂) by ring, Real.sqrt_mul hPpos.le]
  have hterm2 : Real.sqrt (M/B)*Real.rpow B α ≤ Real.sqrt M*Real.rpow B (α - 1/2) := by
    rw [mul_comm (Real.sqrt (M/B)) (Real.rpow B α)]
    exact le_of_eq hbs
  have henvR : Real.sqrt (M/B)*(L*(2*(N/n)+Real.rpow B α*(P₁*P₂))/(P₁*P₂))
      = L*(Real.sqrt (M/B)*(2*(N/n)/(P₁*P₂) + Real.rpow B α)) := by
    field_simp <;> ring
  have hiii : ∀ t : ℝ, 1 ≤ t →
      P₁*P₂ ≤ t*N/Real.sqrt (B*M) →
      (n*M/N)*Real.sqrt ((P₁*P₂)*U₁*U₂) ≤
        L*(2*M + n*t*(Real.sqrt M*Real.rpow B (α - 1/2))) := by
    intro t ht hthr
    have henv3 : Real.sqrt (P₁*P₂)*Real.sqrt (U₁*U₂) ≤ L*(2*(N/n)+Real.rpow B α*(P₁*P₂)) := by
      have h := mul_le_mul_of_nonneg_left henv (Real.sqrt_nonneg (P₁*P₂))
      have heq : Real.sqrt (P₁*P₂)*(L*(2*(N/n)+Real.rpow B α*(P₁*P₂))/Real.sqrt (P₁*P₂))
          = L*(2*(N/n)+Real.rpow B α*(P₁*P₂)) := by
        rw [mul_div_assoc',
            mul_div_cancel_left₀ (L*(2*(N/n)+Real.rpow B α*(P₁*P₂))) (ne_of_gt hsqrtPpos)]
      rw [heq] at h
      exact h
    have hbP2 : (n*M/N)*Real.rpow B α*(P₁*P₂) ≤ n*t*(Real.sqrt M*Real.rpow B (α - 1/2)) := by
      have h1 : (n*M/N)*Real.rpow B α*(P₁*P₂)
          ≤ (n*M/N)*Real.rpow B α*(t*N/Real.sqrt (B*M)) :=
        mul_le_mul_of_nonneg_left hthr (by positivity)
      refine le_trans h1 ?_
      have heq : (n*M/N)*Real.rpow B α*(t*N/Real.sqrt (B*M))
          = n*t*(M*Real.rpow B α/Real.sqrt (B*M)) := by
        field_simp <;> ring
      rw [heq, hbP]
    have hfin3 : (n*M/N)*(2*(N/n)+Real.rpow B α*(P₁*P₂))
        ≤ 2*M + n*t*(Real.sqrt M*Real.rpow B (α - 1/2)) := by
      have heq : (n*M/N)*(2*(N/n)+Real.rpow B α*(P₁*P₂))
          = 2*M + (n*M/N)*Real.rpow B α*(P₁*P₂) := by
        field_simp <;> ring
      rw [heq]; linarith [hbP2]
    rw [hsp]
    refine le_trans (mul_le_mul_of_nonneg_left henv3 (by positivity : (0:ℝ) ≤ n*M/N)) ?_
    have heq : (n*M/N)*(L*(2*(N/n)+Real.rpow B α*(P₁*P₂)))
        = L*((n*M/N)*(2*(N/n)+Real.rpow B α*(P₁*P₂))) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hfin3 hL
  refine ⟨?_, ?_, hiii, ?_⟩
  · intro c hc hthr
    have hcN : c*N ≤ n*Real.sqrt (B*M)*(P₁*P₂) := by
      have h0 : 0 < n*Real.sqrt (B*M) := by positivity
      rw [div_le_iff₀ h0] at hthr
      linarith [hthr]
    have hstep : 2*(N/n)/(P₁*P₂) ≤ 2*Real.sqrt (B*M)/c := by
      have hL2 : 2*(N/n)/(P₁*P₂) = 2*N/(n*(P₁*P₂)) := by field_simp <;> ring
      rw [hL2, div_le_iff₀ (by positivity : (0:ℝ) < n*(P₁*P₂)),
          div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith [hcN]
    have hterm1 : Real.sqrt (M/B)*(2*(N/n)/(P₁*P₂)) ≤ 2*M/c := by
      refine le_trans (mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg _)) ?_
      have heq : Real.sqrt (M/B)*(2*Real.sqrt (B*M)/c) = 2*M/c := by
        rw [show Real.sqrt (M/B)*(2*Real.sqrt (B*M)/c)
            = 2*(Real.sqrt (M/B)*Real.sqrt (B*M))/c by ring, hst]
      rw [heq]
    have hfin : Real.sqrt (M/B)*(2*(N/n)/(P₁*P₂) + Real.rpow B α)
        ≤ 2*M/c + Real.sqrt M*Real.rpow B (α - 1/2) := by
      rw [mul_add]; linarith [hterm1, hterm2]
    rw [hsplit]
    refine le_trans (mul_le_mul_of_nonneg_left hboundU (Real.sqrt_nonneg _)) ?_
    rw [henvR]
    exact mul_le_mul_of_nonneg_left hfin hL
  · intro c t hc ht hthr
    have hcs : c*Real.sqrt (M/B) ≤ n*t*(P₁*P₂) := by
      have h0 : 0 < n*t := by positivity
      rw [div_le_iff₀ h0] at hthr
      linarith [hthr]
    have hstep : 2*(N/n)/(P₁*P₂) ≤ 2*N*t/(c*Real.sqrt (M/B)) := by
      have hL2 : 2*(N/n)/(P₁*P₂) = 2*N/(n*(P₁*P₂)) := by field_simp <;> ring
      rw [hL2, div_le_iff₀ (by positivity : (0:ℝ) < n*(P₁*P₂)),
          div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < c*Real.sqrt (M/B))]
      have hmul : 2*N*(c*Real.sqrt (M/B)) ≤ 2*N*(n*t*(P₁*P₂)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity : (0:ℝ) ≤ 2*N)
      linarith [hmul]
    have hterm1 : Real.sqrt (M/B)*(2*(N/n)/(P₁*P₂)) ≤ 2*N*t/c := by
      refine le_trans (mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg _)) ?_
      have heq : Real.sqrt (M/B)*(2*N*t/(c*Real.sqrt (M/B))) = 2*N*t/c := by
        field_simp <;> ring
      rw [heq]
    have hfin : Real.sqrt (M/B)*(2*(N/n)/(P₁*P₂) + Real.rpow B α)
        ≤ 2*N*t/c + Real.sqrt M*Real.rpow B (α - 1/2) := by
      rw [mul_add]; linarith [hterm1, hterm2]
    rw [hsplit]
    refine le_trans (mul_le_mul_of_nonneg_left hboundU (Real.sqrt_nonneg _)) ?_
    rw [henvR]
    exact mul_le_mul_of_nonneg_left hfin hL
  · intro t k ht hk0 hk hthr
    exact le_trans (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _)) (hiii t ht hthr)

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.ExponentAndRecursiveEnvelope
section






/-
https://github.com/openai/math
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/OAI/NumberTheory/DirichletL/QuadraticSieve/PoissonComparison.lean.
Source: lean/OAI/NumberTheory/DirichletL/QuadraticSieve/LogarithmicLoss.lean.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/

namespace DedekindZetaZeroFree.LargeSieve

def HasExponent (B : ℝ → ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
      B M N ≤ C * (M * N) ^ ε * (M + N ^ α)

def HasRecursiveEnvelope (B : ℝ → ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
      B M N ≤ C * (M * N) ^ ε *
        (M + N + N ^ (2 * α - 1) * M ^ (1 - α))

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.LogarithmicCrossoverBounds
section






/-
https://github.com/openai/math
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/OAI/NumberTheory/DirichletL/QuadraticSieve/SelectedExponents.lean.
Source: lean/OAI/NumberTheory/DirichletL/QuadraticSieve/PoissonComparison.lean.
Source: lean/OAI/NumberTheory/DirichletL/QuadraticSieve/LogarithmicLoss.lean.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/

namespace DedekindZetaZeroFree.LargeSieve

theorem crossover_identity (α M N : ℝ) (hα : 1 ≤ α) (hα₂ : α ≤ 2)
    (hM : 1 ≤ M) (hN : 1 ≤ N) :
    N ^ (2 * α - 1) * (N ^ (2 - 1 / α)) ^ (1 - α) = N ^ (2 - 1 / α) := by
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
  have hβ : 2 * α - 1 + (2 - 1 / α) * (1 - α) = 2 - 1 / α := by
    field_simp; ring
  rw [hβ]

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.MaximalEstimateLogAbsorption
section






namespace DedekindZetaZeroFree
namespace LogAbsorption

open Real

lemma one_add_log_le_mul_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → 1 + Real.log x ≤ C * x ^ δ := by
  refine ⟨1 + 1 / δ, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have h1 : Real.log x ≤ x ^ δ / δ := Real.log_le_rpow_div hx0.le hδ
  have h2 : (1 : ℝ) ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  have h3 : 1 + x ^ δ / δ ≤ (1 + 1 / δ) * x ^ δ := by
    have : (1 + 1 / δ) * x ^ δ = x ^ δ + x ^ δ / δ := by ring
    rw [this]
    linarith
  linarith

lemma one_add_log_two_mul_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → 1 + Real.log (2 * N) ≤ C * N ^ δ := by
  obtain ⟨C, hC, h⟩ := one_add_log_le_mul_rpow hδ
  refine ⟨C * (2 : ℝ) ^ δ, ?_, fun N hN => ?_⟩
  · have h2 : 0 < (2 : ℝ) ^ δ := Real.rpow_pos_of_pos (by norm_num) δ
    positivity
  · have h2N : (1 : ℝ) ≤ 2 * N := by linarith
    have h1 := h (2 * N) h2N
    have h2 : (2 * N) ^ δ = (2 : ℝ) ^ δ * N ^ δ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_trans zero_le_one hN)]
    rw [h2] at h1
    calc 1 + Real.log (2 * N) ≤ C * (2 ^ δ * N ^ δ) := h1
      _ = C * (2 : ℝ) ^ δ * N ^ δ := by ring

lemma one_add_log_succ_le_poly (d : ℕ) (A : ℝ) (hA : 0 ≤ A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (N : ℝ), 2 ≤ N → (m : ℝ) ≤ A * N ^ d →
      1 + Real.log ((m : ℝ) + 1) ≤ C * N ^ δ := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := one_add_log_le_mul_rpow hδ
  let B : ℝ := 2 * (A + 1)
  have hB1 : (1 : ℝ) ≤ B := by dsimp [B]; linarith
  have hBpos : 0 < B := lt_of_lt_of_le one_pos hB1
  refine ⟨C₁ * B ^ δ / (2 : ℝ) ^ δ + (d : ℝ) / δ, ?_, ?_⟩
  · have h1 : 0 < C₁ * B ^ δ / (2 : ℝ) ^ δ := by
      have hb := Real.rpow_pos_of_pos hBpos δ
      have h2 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) δ
      positivity
    have h2 : 0 ≤ (d : ℝ) / δ := by positivity
    linarith
  · intro m N hN hm
    have hN1 : (1 : ℝ) ≤ N := by linarith
    have hNpos : 0 < N := by linarith
    have hNd : (1 : ℝ) ≤ N ^ d := one_le_pow₀ hN1
    have hm1 : (m : ℝ) + 1 ≤ B * N ^ d := by
      have h1 : (m : ℝ) + 1 ≤ A * N ^ d + 1 := by linarith
      have h2 : A * N ^ d + 1 ≤ A * N ^ d + N ^ d := by linarith
      have h3 : A * N ^ d + N ^ d = (A + 1) * N ^ d := by ring
      have hAB : A + 1 ≤ B := by dsimp [B]; linarith
      have h4 : (A + 1) * N ^ d ≤ B * N ^ d :=
        mul_le_mul_of_nonneg_right hAB (by positivity)
      linarith
    have hmpos : 0 < (m : ℝ) + 1 := by positivity
    have hlog : Real.log ((m : ℝ) + 1) ≤ Real.log (B * N ^ d) :=
      Real.log_le_log hmpos hm1
    have hsplit : Real.log (B * N ^ d) = Real.log B + (d : ℝ) * Real.log N := by
      rw [Real.log_mul (ne_of_gt hBpos) (by positivity : (N : ℝ) ^ d ≠ 0), Real.log_pow]
    have hlogN : Real.log N ≤ N ^ δ / δ := Real.log_le_rpow_div hNpos.le hδ
    have hBbound : 1 + Real.log B ≤ C₁ * B ^ δ := hC₁ B hB1
    have hmain : 1 + Real.log ((m : ℝ) + 1) ≤ C₁ * B ^ δ + (d : ℝ) / δ * N ^ δ := by
      rw [hsplit] at hlog
      have hdl : (d : ℝ) * Real.log N ≤ (d : ℝ) * (N ^ δ / δ) :=
        mul_le_mul_of_nonneg_left hlogN (by positivity)
      have hdδ : (d : ℝ) * (N ^ δ / δ) = (d : ℝ) / δ * N ^ δ := by ring
      linarith [hlog, hBbound, hdl, hdδ.le, hdδ.ge]
    have h2δ : 0 < (2 : ℝ) ^ δ := Real.rpow_pos_of_pos (by norm_num) δ
    have hNδ : (2 : ℝ) ^ δ ≤ N ^ δ := Real.rpow_le_rpow (by norm_num) hN hδ.le
    have hK : C₁ * B ^ δ ≤ (C₁ * B ^ δ / (2 : ℝ) ^ δ) * N ^ δ := by
      have hge : (1 : ℝ) ≤ N ^ δ / 2 ^ δ := by
        rw [← div_self (ne_of_gt h2δ)]
        exact div_le_div_of_nonneg_right hNδ h2δ.le
      have hKnn : 0 ≤ C₁ * B ^ δ := by positivity
      calc C₁ * B ^ δ = (C₁ * B ^ δ) * 1 := by ring
        _ ≤ (C₁ * B ^ δ) * (N ^ δ / 2 ^ δ) := mul_le_mul_of_nonneg_left hge hKnn
        _ = (C₁ * B ^ δ / (2 : ℝ) ^ δ) * N ^ δ := by ring
    calc 1 + Real.log ((m : ℝ) + 1) ≤ C₁ * B ^ δ + (d : ℝ) / δ * N ^ δ := hmain
      _ ≤ (C₁ * B ^ δ / (2 : ℝ) ^ δ) * N ^ δ + (d : ℝ) / δ * N ^ δ := by linarith
      _ = (C₁ * B ^ δ / (2 : ℝ) ^ δ + (d : ℝ) / δ) * N ^ δ := by ring

theorem log_absorption_polynomial_sq (d : ℕ) (A : ℝ) (hA : 0 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (N U : ℝ), 2 ≤ N → 2 ≤ U →
      (m : ℝ) ≤ A * N ^ d →
      (1 + Real.log ((m : ℝ) + 1)) ^ 2 * (1 + Real.log (2 * N)) ^ 2 * (N * U) ^ (ε / 2)
        ≤ C * (N * U) ^ ε := by
  have hδ : 0 < ε / 16 := by linarith
  obtain ⟨C₁, hC₁pos, hC₁⟩ := one_add_log_succ_le_poly d A hA hδ
  obtain ⟨C₂, hC₂pos, hC₂⟩ := one_add_log_two_mul_le hδ
  refine ⟨(C₁ * C₂) ^ 2, by positivity, ?_⟩
  intro m N U hN hU hm
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNpos : 0 < N := by linarith
  have hNU1 : (1 : ℝ) ≤ N * U := by nlinarith
  have hNUpos : 0 < N * U := by nlinarith
  have ha : 1 + Real.log ((m : ℝ) + 1) ≤ C₁ * N ^ (ε / 16) := hC₁ m N hN hm
  have hb : 1 + Real.log (2 * N) ≤ C₂ * N ^ (ε / 16) := hC₂ N hN1
  have ha0 : 0 ≤ 1 + Real.log ((m : ℝ) + 1) := by
    have hle : (1 : ℝ) ≤ (m : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have := Real.log_nonneg hle
    linarith
  have hb0 : 0 ≤ 1 + Real.log (2 * N) := by
    have hle : (1 : ℝ) ≤ 2 * N := by linarith
    have := Real.log_nonneg hle
    linarith
  have hsq1 : (1 + Real.log ((m : ℝ) + 1)) ^ 2 ≤ (C₁ * N ^ (ε / 16)) ^ 2 :=
    pow_le_pow_left₀ ha0 ha 2
  have hsq2 : (1 + Real.log (2 * N)) ^ 2 ≤ (C₂ * N ^ (ε / 16)) ^ 2 :=
    pow_le_pow_left₀ hb0 hb 2
  have hprod : (1 + Real.log ((m : ℝ) + 1)) ^ 2 * (1 + Real.log (2 * N)) ^ 2
      ≤ (C₁ * N ^ (ε / 16)) ^ 2 * (C₂ * N ^ (ε / 16)) ^ 2 :=
    mul_le_mul hsq1 hsq2 (sq_nonneg _) (sq_nonneg _)
  have hkey : (C₁ * N ^ (ε / 16)) ^ 2 * (C₂ * N ^ (ε / 16)) ^ 2
      ≤ (C₁ * C₂) ^ 2 * (N * U) ^ (ε / 4) := by
    have hN4 : (N ^ (ε / 16)) ^ 4 = N ^ (ε / 4) := by
      rw [← Real.rpow_mul_natCast hNpos.le (ε / 16) 4]
      congr 1
      ring
    have hNU : N ^ (ε / 4) ≤ (N * U) ^ (ε / 4) :=
      Real.rpow_le_rpow hNpos.le (by nlinarith) (by linarith : (0 : ℝ) ≤ ε / 4)
    calc (C₁ * N ^ (ε / 16)) ^ 2 * (C₂ * N ^ (ε / 16)) ^ 2
        = (C₁ * C₂) ^ 2 * (N ^ (ε / 16)) ^ 4 := by ring
      _ = (C₁ * C₂) ^ 2 * N ^ (ε / 4) := by rw [hN4]
      _ ≤ (C₁ * C₂) ^ 2 * (N * U) ^ (ε / 4) :=
          mul_le_mul_of_nonneg_left hNU (by positivity)
  have hstep : (1 + Real.log ((m : ℝ) + 1)) ^ 2 * (1 + Real.log (2 * N)) ^ 2
        * (N * U) ^ (ε / 2)
      ≤ (C₁ * C₂) ^ 2 * (N * U) ^ (ε / 4) * (N * U) ^ (ε / 2) :=
    mul_le_mul_of_nonneg_right (le_trans hprod hkey) (Real.rpow_nonneg hNUpos.le _)
  have hcomb : (C₁ * C₂) ^ 2 * (N * U) ^ (ε / 4) * (N * U) ^ (ε / 2)
      = (C₁ * C₂) ^ 2 * (N * U) ^ (3 * ε / 4) := by
    have hexp : ε / 4 + ε / 2 = 3 * ε / 4 := by ring
    rw [mul_assoc, ← Real.rpow_add hNUpos, hexp]
  have hfin : (C₁ * C₂) ^ 2 * (N * U) ^ (3 * ε / 4) ≤ (C₁ * C₂) ^ 2 * (N * U) ^ ε :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hNU1 (by linarith)) (by positivity)
  linarith [hstep, hcomb.le, hcomb.ge, hfin]

theorem log_absorption_polynomial (d : ℕ) (A : ℝ) (hA : 0 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (N U : ℝ), 2 ≤ N → 2 ≤ U →
      (m : ℝ) ≤ A * N ^ d →
      (1 + Real.log ((m : ℝ) + 1)) ^ 2 * (1 + Real.log (2 * N) ^ 2) * (N * U) ^ (ε / 2)
        ≤ C * (N * U) ^ ε := by
  obtain ⟨C, hC, h⟩ := log_absorption_polynomial_sq d A hA hε
  refine ⟨C, hC, fun m N U hN hU hm => ?_⟩
  have hNUpos : 0 < N * U := by nlinarith
  have hb : 1 + Real.log (2 * N) ^ 2 ≤ (1 + Real.log (2 * N)) ^ 2 := by
    have hlog : (0 : ℝ) ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    nlinarith
  have hstep : (1 + Real.log ((m : ℝ) + 1)) ^ 2 * (1 + Real.log (2 * N) ^ 2)
      ≤ (1 + Real.log ((m : ℝ) + 1)) ^ 2 * (1 + Real.log (2 * N)) ^ 2 :=
    mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have hstep2 := mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hNUpos.le (ε / 2))
  linarith [hstep2, h m N U hN hU hm]

theorem log_absorption_linear (D : ℝ) (hD : 0 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (N U : ℝ), 2 ≤ N → 2 ≤ U → (m : ℝ) ≤ D * N →
      (1 + Real.log ((m : ℝ) + 1)) ^ 2 * (1 + Real.log (2 * N) ^ 2) * (N * U) ^ (ε / 2)
        ≤ C * (N * U) ^ ε := by
  obtain ⟨C, hC, h⟩ := log_absorption_polynomial 1 D hD hε
  exact ⟨C, hC, fun m N U hN hU hm => h m N U hN hU (by simpa using hm)⟩

theorem log_absorption_linear_two (D : ℝ) (hD : 0 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (N U : ℝ), 2 ≤ N → 2 ≤ U → (m : ℝ) ≤ D * N →
      (1 + Real.log ((m : ℝ) + 1)) ^ 2 * (1 + Real.log (2 * N) ^ 2) * (2 * N * U) ^ (ε / 2)
        ≤ C * (N * U) ^ ε := by
  obtain ⟨C, hC, h⟩ := log_absorption_linear D hD hε
  refine ⟨(2 : ℝ) ^ (ε / 2) * C, ?_, fun m N U hN hU hm => ?_⟩
  · have h2 : 0 < (2 : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  · have hNUpos : 0 < N * U := by nlinarith
    have h2 : 0 < (2 : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hsplit : (2 * N * U) ^ (ε / 2) = (2 : ℝ) ^ (ε / 2) * (N * U) ^ (ε / 2) := by
      rw [show (2 * N * U : ℝ) = 2 * (N * U) by ring,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hNUpos.le]
    calc (1 + Real.log ((m : ℝ) + 1)) ^ 2 * (1 + Real.log (2 * N) ^ 2) * (2 * N * U) ^ (ε / 2)
        = (2 : ℝ) ^ (ε / 2)
            * ((1 + Real.log ((m : ℝ) + 1)) ^ 2 * (1 + Real.log (2 * N) ^ 2)
              * (N * U) ^ (ε / 2)) := by rw [hsplit]; ring
      _ ≤ (2 : ℝ) ^ (ε / 2) * (C * (N * U) ^ ε) :=
          mul_le_mul_of_nonneg_left (h m N U hN hU hm) h2.le
      _ = ((2 : ℝ) ^ (ε / 2) * C) * (N * U) ^ ε := by ring

end LogAbsorption
end DedekindZetaZeroFree

end
