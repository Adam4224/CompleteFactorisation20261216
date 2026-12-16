-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0408
public import DZ436.P0404
public import DZ436.P0405
public import Mathlib

@[expose] public section

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.FourierRectangles.ReflectedRowInversionAndExpansion
section








section

noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.FiniteFourierRectangles.FourierExpansion
open ExplicitTerms
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

private lemma bucket_partition_sum (C : Context Q)
    (hN : 1 ≤ C.N) (hK : 1 ≤ C.K) (hnN : norm C.d ≤ 2 * C.N)
    (u : Ideal (𝓞 F)) (hu : u ∈ C.columns) (H : Ideal (𝓞 F) → ℂ) :
    (∑ f ∈ idealDivisors u, H f) =
      ∑ j ∈ Finset.range (Vendor.dyadicLength (2 * C.N / norm C.d) + 1),
        ∑ f ∈ divisorBucket F (2 * C.N / norm C.d) j,
          if f ∣ u then H f else 0 := by
  let J := Finset.range (Vendor.dyadicLength (2 * C.N / norm C.d) + 1)
  let blk := fun j => (divisorBucket F (2 * C.N / norm C.d) j).filter (fun f => f ∣ u)
  have hu0 : u ≠ ⊥ := ((Sieve.mem_idealAdmissibleFinset _ _ _ _).mp
    (Finset.mem_filter.mp hu).1).1.ne_zero
  have hex := (inclusive_divisor_endpoint_energy C hN hK hnN).2.1 u hu
  have heq : J.biUnion blk = idealDivisors u := by
    ext f
    constructor
    · intro hf
      obtain ⟨j, hj, hf⟩ := Finset.mem_biUnion.mp hf
      exact (mem_idealDivisors hu0).mpr (Finset.mem_filter.mp hf).2
    · intro hf
      obtain ⟨j, ⟨hj, hfj⟩, _⟩ := hex f hf
      exact Finset.mem_biUnion.mpr ⟨j, hj,
        Finset.mem_filter.mpr ⟨hfj, (mem_idealDivisors hu0).mp hf⟩⟩
  have hdis : (↑J : Set ℕ).PairwiseDisjoint blk := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro f hfi hfj
    have hf : f ∈ idealDivisors u := (mem_idealDivisors hu0).mpr (Finset.mem_filter.mp hfi).2
    obtain ⟨k, hk, huniq⟩ := hex f hf
    exact hij ((huniq i ⟨hi, (Finset.mem_filter.mp hfi).1⟩).trans
      (huniq j ⟨hj, (Finset.mem_filter.mp hfj).1⟩).symm)
  rw [← heq, Finset.sum_biUnion hdis]
  apply Finset.sum_congr rfl
  intro j hj
  exact Finset.sum_filter _ _

theorem sum_divisors_rectangles (C : Context Q)
    (hN : 1 ≤ C.N) (hK : 1 ≤ C.K) (hnN : norm C.d ≤ 2 * C.N)
    (B Cq : ℝ) (hThreshold : Threshold C B Cq)
    (e : Ideal (𝓞 F)) (he : e ∈ C.mobiusDivisors)
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : p ∈ C.pairs)
    (H : Ideal (𝓞 F) → ℂ)
    (hH : ∀ f, ¬(C.Y1 B e < ExplicitTerms.norm f ∧ ExplicitTerms.norm f ≤ C.Z1 B e) → H f = 0) :
    (∑ f ∈ idealDivisors (p.1 * p.2), H f) =
      ∑ ij ∈ rectangles F B C.M C.N (norm C.d) (Real.rpow (C.M * C.N) C.δ) Cq,
        ∑ f₁ ∈ divisorBucket F (2 * C.N / norm C.d) ij.1,
          ∑ f₂ ∈ divisorBucket F (2 * C.N / norm C.d) ij.2,
            if f₁ ∣ p.1 ∧ f₂ ∣ p.2 then H (f₁ * f₂) else 0 := by
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  have hvalid := (Finset.mem_filter.mp hp).2
  let J := Finset.range (Vendor.dyadicLength (2 * C.N / norm C.d) + 1)
  let cell := fun ij : ℕ × ℕ =>
    ∑ f₁ ∈ divisorBucket F (2 * C.N / norm C.d) ij.1,
      ∑ f₂ ∈ divisorBucket F (2 * C.N / norm C.d) ij.2,
        if f₁ ∣ p.1 ∧ f₂ ∣ p.2 then H (f₁ * f₂) else 0
  have hall : (∑ f ∈ idealDivisors (p.1 * p.2), H f) = ∑ ij ∈ J ×ˢ J, cell ij := by
    rw [LargeDirectDictionary.sum_divisors_mul p.1 p.2 hvalid.hu0 hvalid.hv0 hvalid.huv]
    rw [bucket_partition_sum C hN hK hnN p.1 hu]
    simp_rw [bucket_partition_sum C hN hK hnN p.2 hv]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i hi
    have hmove (x : Ideal (𝓞 F)) :
        (if x ∣ p.1 then ∑ j ∈ J, ∑ f ∈ divisorBucket F (2 * C.N / norm C.d) j,
          if f ∣ p.2 then H (x*f) else 0 else 0) =
        ∑ j ∈ J, ∑ f ∈ divisorBucket F (2 * C.N / norm C.d) j,
          if x ∣ p.1 ∧ f ∣ p.2 then H (x*f) else 0 := by
      by_cases hx : x ∣ p.1 <;> simp [hx]
    change (∑ x ∈ divisorBucket F (2 * C.N / norm C.d) i,
      if x ∣ p.1 then ∑ j ∈ J, ∑ f ∈ divisorBucket F (2 * C.N / norm C.d) j,
        if f ∣ p.2 then H (x*f) else 0 else 0) = _
    simp_rw [hmove]
    rw [Finset.sum_comm]
  rw [hall]
  change _ = ∑ ij ∈ (J ×ˢ J).filter _, cell ij
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro ij hij hnot
  dsimp [cell]
  apply Finset.sum_eq_zero
  intro f₁ hf₁
  apply Finset.sum_eq_zero
  intro f₂ hf₂
  split_ifs with hd
  · by_contra hn
    have hwindow : C.Y1 B e < ExplicitTerms.norm (f₁*f₂) ∧
        ExplicitTerms.norm (f₁*f₂) ≤ C.Z1 B e := by
      by_contra hw
      exact hn (hH _ hw)
    obtain ⟨hb1, hf10, hl1, hh1⟩ := Finset.mem_filter.mp hf₁
    obtain ⟨hb2, hf20, hl2, hh2⟩ := Finset.mem_filter.mp hf₂
    have hu1 : ExplicitTerms.norm f₁ ≤ 2 * C.N / norm C.d :=
      mem_boundedNormIdeals.mp hb1
    have hu2 : ExplicitTerms.norm f₂ ≤ 2 * C.N / norm C.d :=
      mem_boundedNormIdeals.mp hb2
    have hp1 : 0 ≤ divisorScale ij.1 := by unfold divisorScale; positivity
    have hp2 : 0 ≤ divisorScale ij.2 := by unfold divisorScale; positivity
    have hn1 : 0 ≤ ExplicitTerms.norm f₁ := Nat.cast_nonneg _
    have hprod : divisorScale ij.1 * divisorScale ij.2 ≤ ExplicitTerms.norm (f₁*f₂) := by
      rw [ExplicitTerms.norm, map_mul, Nat.cast_mul]
      exact mul_le_mul hl1 hl2 hp2 hn1
    apply hnot
    apply Finset.mem_filter.mpr
    refine ⟨hij, le_trans hl1 hu1, le_trans hl2 hu2, ?_, ⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩
    exact hprod.trans (hwindow.2.trans (hThreshold e he))
  · rfl

end DedekindZetaZeroFree.LargeSieve.Bilinear.FiniteFourierRectangles.FourierExpansion

end

end

section

noncomputable section
open scoped NumberField Classical BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.FiniteFourierRectangles.FourierExpansion
open ExplicitTerms
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

def rowScale (C : Context Q) (e a f₁ f₂ : Ideal (𝓞 F)) : ℝ :=
  (C.N / norm C.d) * Real.sqrt (norm e) /
    (norm (f₁ * f₂) * Real.sqrt (C.M * norm a))

def rowCoefficient (C : Context Q) (χ : ℝ → ℝ)
    (e a f₁ f₂ b : Ideal (𝓞 F)) (t s : ℝ) : ℂ :=
  MiddleLogKernel.fourierCoefficient C.reflectedKernel χ (rowScale C e a f₁ f₂) (norm b) t s

def FourierInversion (C : Context Q) (χ : ℝ → ℝ) : Prop :=
  ∀ h b : ℝ, 0 < h → 1 ≤ b →
    Integrable (fun p : ℝ × ℝ => MiddleLogKernel.fourierCoefficient C.reflectedKernel χ h b p.1 p.2) ∧
    ∀ x y : ℝ, MiddleLogKernel.normalizedKernel C.reflectedKernel χ h b x y =
      ∫ p : ℝ × ℝ, MiddleLogKernel.fourierCoefficient C.reflectedKernel χ h b p.1 p.2 *
        Complex.exp (((2 * Real.pi * (p.1 * x + p.2 * y) : ℝ) : ℂ) * Complex.I)

private lemma reflectedRowIdealNorm_pos_of_ne_bot {a : Ideal (𝓞 F)} (ha : a ≠ ⊥) : 0 < norm a := by
  unfold ExplicitTerms.norm
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr ha)
private lemma norm_mul (a b : Ideal (𝓞 F)) : norm (a * b) = norm a * norm b := by
  simp [ExplicitTerms.norm, map_mul]

theorem normalizedKernel_eq (K : ℝ → ℂ) (χ : ℝ → ℝ)
    (hχ : ∀ x ∈ Set.Icc 0 (Real.log 2), χ x = 1)
    (M X E A f b u v : ℝ) (hM : 0 < M) (hX : 0 < X)
    (hE : 0 < E) (hA : 0 < A) (hf : 0 < f)
    (hu : X < u) (hu2 : u ≤ 2 * X) (hv : X < v) (hv2 : v ≤ 2 * X) :
    MiddleLogKernel.normalizedKernel K χ (X * Real.sqrt E / (f * Real.sqrt (M * A))) b
      (Real.log (u / X)) (Real.log (v / X)) =
      (Real.sqrt (E * (u * v) / M / A) / f : ℂ) *
        K (b * Real.sqrt (E * (u * v) / M / A) / f) := by
  have hu0 := hX.trans hu
  have hv0 := hX.trans hv
  have huq := div_pos hu0 hX
  have hvq := div_pos hv0 hX
  have hx : Real.log (u / X) ∈ Set.Icc 0 (Real.log 2) :=
    ⟨Real.log_nonneg ((le_div_iff₀ hX).mpr (by simpa using hu.le)),
      Real.log_le_log huq ((div_le_iff₀ hX).mpr hu2)⟩
  have hy : Real.log (v / X) ∈ Set.Icc 0 (Real.log 2) :=
    ⟨Real.log_nonneg ((le_div_iff₀ hX).mpr (by simpa using hv.le)),
      Real.log_le_log hvq ((div_le_iff₀ hX).mpr hv2)⟩
  have he : Real.exp ((Real.log (u / X) + Real.log (v / X)) / 2) = Real.sqrt (u * v) / X := by
    rw [← Real.log_mul huq.ne' hvq.ne', Real.exp_half, Real.exp_log (mul_pos huq hvq)]
    rw [show u / X * (v / X) = (u * v) / X ^ 2 by ring,
      Real.sqrt_div (mul_pos hu0 hv0).le, Real.sqrt_sq hX.le]
  have ht : Real.sqrt (E * (u * v) / M / A) =
      Real.sqrt E * Real.sqrt (u * v) / Real.sqrt (M * A) := by
    rw [show E * (u * v) / M / A = (E * (u * v)) / (M * A) by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul hE.le]
  have hs : Real.sqrt (M * A) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hM hA)).ne'
  have hscale : (X * Real.sqrt E / (f * Real.sqrt (M * A))) * (Real.sqrt (u * v) / X) =
      Real.sqrt (E * (u * v) / M / A) / f := by
    rw [ht]
    field_simp
  simp only [MiddleLogKernel.normalizedKernel, hχ _ hx, hχ _ hy, one_mul, he]
  rw [hscale]
  push_cast
  congr 1
  congr 1
  rw [mul_assoc, hscale]
  ring

theorem coefficient_prefactor (C : Context Q) (e : Ideal (𝓞 F))
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p) :
    C.coefficient p * C.prefactor e p hp =
      (UniqueFactorizationMonoid.moebius e : ℂ) * (C.M / norm e : ℂ) *
        (weightedColumn C p.1 * star (weightedColumn C p.2)) * C.primitive p hp e := by
  have hu := reflectedRowIdealNorm_pos_of_ne_bot hp.hu0
  have hv := reflectedRowIdealNorm_pos_of_ne_bot hp.hv0
  have hs : Real.sqrt (norm (p.1 * p.2)) = Real.sqrt (norm p.1) * Real.sqrt (norm p.2) := by
    rw [norm_mul, Real.sqrt_mul hu.le]
  simp only [Context.coefficient, Context.prefactor, weightedColumn, star_div₀,
    star_mul, star_inv₀, RCLike.star_def, Complex.conj_ofReal, hs, Complex.ofReal_mul, Complex.ofReal_div]
  ring

theorem row_fourier_identity (C : Context Q) (χ : ℝ → ℝ)
    (hχ : ∀ x ∈ Set.Icc 0 (Real.log 2), χ x = 1) (hFourier : FourierInversion C χ)
    (hM : 0 < C.M) (hN : 0 < C.N)
    (e a f₁ f₂ b : Ideal (𝓞 F)) (he : e ≠ ⊥) (ha : a ≠ ⊥)
    (hf₁ : f₁ ≠ ⊥) (hf₂ : f₂ ≠ ⊥) (hb : b ≠ ⊥)
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p)
    (hu : C.N / norm C.d < norm p.1) (hu2 : norm p.1 ≤ 2 * (C.N / norm C.d))
    (hv : C.N / norm C.d < norm p.2) (hv2 : norm p.2 ≤ 2 * (C.N / norm C.d)) :
    C.coefficient p * C.prefactor e p hp * C.primitive p hp a *
      (Real.sqrt (C.dualScale e p / norm a) / norm (f₁ * f₂) : ℂ) *
      C.reflectedKernel (norm b * Real.sqrt (C.dualScale e p / norm a) / norm (f₁ * f₂)) =
    (UniqueFactorizationMonoid.moebius e : ℂ) * (C.M / norm e : ℂ) *
      (weightedColumn C p.1 * star (weightedColumn C p.2) *
        C.primitive p hp e * C.primitive p hp a) *
      ∫ q : ℝ × ℝ, frequencyPhase C p q.1 q.2 * rowCoefficient C χ e a f₁ f₂ b q.1 q.2 := by
  have hX : 0 < C.N / norm C.d := div_pos hN (reflectedRowIdealNorm_pos_of_ne_bot C.hd0)
  have hE := reflectedRowIdealNorm_pos_of_ne_bot he
  have hA := reflectedRowIdealNorm_pos_of_ne_bot ha
  have hf : 0 < norm (f₁ * f₂) := by rw [norm_mul]; exact mul_pos (reflectedRowIdealNorm_pos_of_ne_bot hf₁) (reflectedRowIdealNorm_pos_of_ne_bot hf₂)
  have hscale : 0 < rowScale C e a f₁ f₂ := by unfold rowScale; positivity
  have hb1 : 1 ≤ norm b := by
    unfold ExplicitTerms.norm
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hb)
  have hnorm := normalizedKernel_eq C.reflectedKernel χ hχ C.M (C.N / norm C.d)
    (norm e) (norm a) (norm (f₁ * f₂)) (norm b) (norm p.1) (norm p.2)
    hM hX hE hA hf hu hu2 hv hv2
  rw [← norm_mul] at hnorm
  change MiddleLogKernel.normalizedKernel C.reflectedKernel χ (rowScale C e a f₁ f₂) (norm b)
    (Real.log (norm p.1 / (C.N / norm C.d))) (Real.log (norm p.2 / (C.N / norm C.d))) =
    (Real.sqrt (C.dualScale e p / norm a) / norm (f₁ * f₂) : ℂ) *
      C.reflectedKernel (norm b * Real.sqrt (C.dualScale e p / norm a) / norm (f₁ * f₂)) at hnorm
  have hInv := (hFourier _ _ hscale hb1).2
    (Real.log (norm p.1 / (C.N / norm C.d))) (Real.log (norm p.2 / (C.N / norm C.d)))
  have heq : (Real.sqrt (C.dualScale e p / norm a) / norm (f₁ * f₂) : ℂ) *
      C.reflectedKernel (norm b * Real.sqrt (C.dualScale e p / norm a) / norm (f₁ * f₂)) =
      ∫ q : ℝ × ℝ, frequencyPhase C p q.1 q.2 * rowCoefficient C χ e a f₁ f₂ b q.1 q.2 := by
    rw [← hnorm, hInv]
    unfold frequencyPhase rowCoefficient
    apply integral_congr_ae
    filter_upwards with q
    exact mul_comm _ _
  rw [coefficient_prefactor]
  calc
    _ = (UniqueFactorizationMonoid.moebius e : ℂ) * (C.M / norm e : ℂ) *
      (weightedColumn C p.1 * star (weightedColumn C p.2) * C.primitive p hp e * C.primitive p hp a) *
      ((Real.sqrt (C.dualScale e p / norm a) / norm (f₁ * f₂) : ℂ) *
      C.reflectedKernel (norm b * Real.sqrt (C.dualScale e p / norm a) / norm (f₁ * f₂))) := by ring
    _ = _ := by rw [heq]

end DedekindZetaZeroFree.LargeSieve.Bilinear.FiniteFourierRectangles.FourierExpansion

end

end

section
noncomputable section
open scoped NumberField Classical BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.FiniteFourierRectangles.FourierExpansion
open ExplicitTerms
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
private lemma fourier_rectangles_nonzero_ideal_norm_pos {a : Ideal (𝓞 F)} (ha : a ≠ ⊥) : 0 < norm a := by
  unfold ExplicitTerms.norm
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr ha)
private lemma row_nonzero (C : Context Q) (B : ℝ) (unit : Bool)
    (a : Ideal (𝓞 F)) (ha : a ∈ C.reflectedRows B unit) : a ≠ ⊥ := by
  obtain ⟨tr, ht, rfl⟩ := Finset.mem_image.mp ha
  exact (Finset.mem_filter.mp ht).2.2.2
private lemma column_range (C : Context Q) (hN : 1 ≤ C.N) (u : Ideal (𝓞 F)) (hu : u ∈ C.columns) :
    C.N / norm C.d < norm u ∧ norm u ≤ 2 * (C.N / norm C.d) := by
  have hs := (Finset.mem_filter.mp hu).2.1
  have h := (Sieve.mem_paperShell F c C.N (C.d*u)).mp hs
  have he : norm (C.d*u) = norm C.d * norm u := by simp [ExplicitTerms.norm, map_mul]
  have hn : C.N < norm (C.d*u) ∧ norm (C.d*u) ≤ 2*C.N := h.2.2
  rw [he] at hn
  constructor
  · exact (div_lt_iff₀ (fourier_rectangles_nonzero_ideal_norm_pos C.hd0)).mpr (by simpa [mul_comm] using hn.1)
  · rw [show 2 * (C.N / norm C.d) = 2*C.N / norm C.d by ring]
    exact (le_div_iff₀ (fourier_rectangles_nonzero_ideal_norm_pos C.hd0)).mpr (by simpa [mul_comm] using hn.2)

private lemma pairSum_sum {α : Type*} (C : Context Q) (s : Finset α)
    (f : α → (p : Ideal (𝓞 F) × Ideal (𝓞 F)) → C.ValidPair p → ℂ) :
    C.pairSum (fun p hp => ∑ i ∈ s, f i p hp) = ∑ i ∈ s, C.pairSum (f i) := by
  unfold Context.pairSum
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs <;> simp
private lemma pairSum_mul (C : Context Q) (z : ℂ)
    (f : (p : Ideal (𝓞 F) × Ideal (𝓞 F)) → C.ValidPair p → ℂ) :
    C.pairSum (fun p hp => z * f p hp) = z * C.pairSum f := by
  unfold Context.pairSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs <;> simp
private lemma pairSum_congr (C : Context Q)
    (f g : (p : Ideal (𝓞 F) × Ideal (𝓞 F)) → C.ValidPair p → ℂ)
    (h : ∀ p ∈ C.pairs, ∀ hp, f p hp = g p hp) : C.pairSum f = C.pairSum g := by
  unfold Context.pairSum
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs with hv
  · exact h p hp hv
  · rfl

private lemma phase_norm (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (t s : ℝ) :
    ‖frequencyPhase C p t s‖ = 1 := by
  simp [frequencyPhase, Complex.norm_exp]
private lemma phase_integrable (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F))
    (A : ℝ × ℝ → ℂ) (hA : Integrable A) (z : ℂ) :
    Integrable (fun q : ℝ × ℝ => z * (frequencyPhase C p q.1 q.2 * A q)) := by
  apply Integrable.const_mul
  apply Integrable.mono' hA.norm
  · exact ((show Continuous (fun q : ℝ × ℝ => frequencyPhase C p q.1 q.2) by
      unfold frequencyPhase; fun_prop).aestronglyMeasurable.mul hA.aestronglyMeasurable)
  · filter_upwards with q
    simp only [_root_.norm_mul, phase_norm, one_mul]
    exact le_refl _

private lemma pair_integral (C : Context Q) (e a f₁ f₂ : Ideal (𝓞 F))
    (A : ℝ × ℝ → ℂ) (hA : Integrable A) :
    C.pairSum (fun p hp => if f₁ ∣ p.1 ∧ f₂ ∣ p.2 then
      (weightedColumn C p.1 * star (weightedColumn C p.2) * C.primitive p hp e * C.primitive p hp a) *
        ∫ q : ℝ × ℝ, frequencyPhase C p q.1 q.2 * A q else 0) =
      ∫ q : ℝ × ℝ, frequencyCell C e a f₁ f₂ q.1 q.2 * A q := by
  unfold frequencyCell Context.pairSum
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun p hp => ?_)]
  · apply Finset.sum_congr rfl
    intro p hp
    split_ifs with hv hd <;> simp [integral_const_mul, mul_assoc]
  · by_cases hv : C.ValidPair p
    · by_cases hd : f₁ ∣ p.1 ∧ f₂ ∣ p.2
      · simpa only [dif_pos hv, if_pos hd, mul_assoc] using
          phase_integrable C p A hA (weightedColumn C p.1 * star (weightedColumn C p.2) *
            C.primitive p hv e * C.primitive p hv a)
      · simp [hv, hd]
    · simp [hv]

private lemma middle_rectangles (C : Context Q) (hN : 1 ≤ C.N) (hK : 1 ≤ C.K)
    (hnN : norm C.d ≤ 2*C.N) (B Cq : ℝ) (ht : Threshold C B Cq)
    (e : Ideal (𝓞 F)) (he : e ∈ C.mobiusDivisors)
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : p ∈ C.pairs) (T : ℝ) :
    Context.middle C.reflectedKernel (p.1*p.2) T (C.Y1 B e) (C.Z1 B e) C.L1 =
    ∑ ij ∈ rectangles F B C.M C.N (norm C.d) (Real.rpow (C.M*C.N) C.δ) Cq,
      ∑ f₁ ∈ divisorBucket F (2*C.N/norm C.d) ij.1,
        ∑ f₂ ∈ divisorBucket F (2*C.N/norm C.d) ij.2,
          if f₁ ∣ p.1 ∧ f₂ ∣ p.2 then
            if C.Y1 B e < norm (f₁*f₂) ∧ norm (f₁*f₂) ≤ C.Z1 B e then
              (UniqueFactorizationMonoid.moebius (f₁*f₂) : ℂ) * (T / norm (f₁*f₂) : ℂ) *
                ∑ b ∈ (boundedNormIdeals F C.L1).filter (fun b => b ≠ ⊥),
                  C.reflectedKernel (norm b * T / norm (f₁*f₂))
            else 0
          else 0 := by
  unfold Context.middle
  rw [Finset.sum_filter]
  exact sum_divisors_rectangles C hN hK hnN B Cq ht e he p hp _ (by intro f hf; simp [hf])

private lemma cell_identity (C : Context Q) (χ : ℝ → ℝ)
    (hχ : ∀ x ∈ Set.Icc 0 (Real.log 2), χ x = 1) (hFourier : FourierInversion C χ)
    (hM : 1 ≤ C.M) (hN : 1 ≤ C.N)
    (e a f₁ f₂ : Ideal (𝓞 F)) (he : e ≠ ⊥) (ha : a ≠ ⊥)
    (hf₁ : f₁ ≠ ⊥) (hf₂ : f₂ ≠ ⊥) (B : ℝ) :
    C.pairSum (fun p hp => C.coefficient p * C.prefactor e p hp * C.primitive p hp a *
      (if f₁ ∣ p.1 ∧ f₂ ∣ p.2 then
        if C.Y1 B e < norm (f₁*f₂) ∧ norm (f₁*f₂) ≤ C.Z1 B e then
          (UniqueFactorizationMonoid.moebius (f₁*f₂) : ℂ) *
            (Real.sqrt (C.dualScale e p / norm a) / norm (f₁*f₂) : ℂ) *
            ∑ b ∈ (boundedNormIdeals F C.L1).filter (fun b => b ≠ ⊥),
              C.reflectedKernel (norm b * Real.sqrt (C.dualScale e p / norm a) / norm (f₁*f₂))
        else 0
      else 0)) =
    (UniqueFactorizationMonoid.moebius e : ℂ) * (C.M / norm e : ℂ) *
      (if C.Y1 B e < norm (f₁*f₂) ∧ norm (f₁*f₂) ≤ C.Z1 B e then
        (UniqueFactorizationMonoid.moebius (f₁*f₂) : ℂ) *
          ∑ b ∈ (boundedNormIdeals F C.L1).filter (fun b => b ≠ ⊥),
            ∫ q : ℝ × ℝ, frequencyCell C e a f₁ f₂ q.1 q.2 * rowCoefficient C χ e a f₁ f₂ b q.1 q.2
      else 0) := by
  by_cases hw : C.Y1 B e < norm (f₁*f₂) ∧ norm (f₁*f₂) ≤ C.Z1 B e
  · simp only [if_pos hw]
    have hrewrite := pairSum_congr C
      (fun p hp => C.coefficient p * C.prefactor e p hp * C.primitive p hp a *
        (if f₁ ∣ p.1 ∧ f₂ ∣ p.2 then
          (UniqueFactorizationMonoid.moebius (f₁*f₂) : ℂ) *
          (Real.sqrt (C.dualScale e p / norm a) / norm (f₁*f₂) : ℂ) *
          ∑ b ∈ (boundedNormIdeals F C.L1).filter (fun b => b ≠ ⊥),
            C.reflectedKernel (norm b * Real.sqrt (C.dualScale e p / norm a) / norm (f₁*f₂)) else 0))
      (fun p hp => (UniqueFactorizationMonoid.moebius e : ℂ) * (C.M / norm e : ℂ) *
        ((UniqueFactorizationMonoid.moebius (f₁*f₂) : ℂ) *
          ∑ b ∈ (boundedNormIdeals F C.L1).filter (fun b => b ≠ ⊥),
            if f₁ ∣ p.1 ∧ f₂ ∣ p.2 then
              (weightedColumn C p.1 * star (weightedColumn C p.2) * C.primitive p hp e * C.primitive p hp a) *
                ∫ q : ℝ × ℝ, frequencyPhase C p q.1 q.2 * rowCoefficient C χ e a f₁ f₂ b q.1 q.2
            else 0)) (by
        intro p hpv hp
        by_cases hd : f₁ ∣ p.1 ∧ f₂ ∣ p.2
        · simp only [if_pos hd, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          obtain ⟨hu,hv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpv).1
          obtain ⟨hu1,hu2⟩ := column_range C hN _ hu
          obtain ⟨hv1,hv2⟩ := column_range C hN _ hv
          have h := row_fourier_identity C χ hχ hFourier (by linarith) (by linarith)
            e a f₁ f₂ b he ha hf₁ hf₂ (Finset.mem_filter.mp hb).2 p hp hu1 hu2 hv1 hv2
          linear_combination (UniqueFactorizationMonoid.moebius (f₁*f₂) : ℂ) * h
        · simp [hd])
    rw [hrewrite, pairSum_mul, pairSum_mul, pairSum_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro b hb
    apply pair_integral
    have hscale : 0 < rowScale C e a f₁ f₂ := by
      unfold rowScale
      have : 0 < C.N / norm C.d := div_pos (by linarith) (fourier_rectangles_nonzero_ideal_norm_pos C.hd0)
      have : 0 < norm (f₁*f₂) := by simp [ExplicitTerms.norm, map_mul]; exact mul_pos (fourier_rectangles_nonzero_ideal_norm_pos hf₁) (fourier_rectangles_nonzero_ideal_norm_pos hf₂)
      have := fourier_rectangles_nonzero_ideal_norm_pos he
      have := fourier_rectangles_nonzero_ideal_norm_pos ha
      positivity
    have hb1 : 1 ≤ norm b := by
      unfold ExplicitTerms.norm
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (Finset.mem_filter.mp hb).2)
    exact (hFourier _ _ hscale hb1).1
  · simp only [if_neg hw]
    simp [Context.pairSum]

theorem maskedE3_eq_fourier_rectangles (C : Context Q) (χ : ℝ → ℝ)
    (hχ : ∀ x ∈ Set.Icc 0 (Real.log 2), χ x = 1) (hFourier : FourierInversion C χ)
    (hM : 1 ≤ C.M) (hN : 1 ≤ C.N) (hK : 1 ≤ C.K)
    (hnN : norm C.d ≤ 2 * C.N) (B Cq : ℝ) (unit : Bool)
    (hThreshold : Threshold C B Cq) (ρ : Ideal (𝓞 F) → ℂ) :
    maskedE3 C B unit ρ =
      ∑ e ∈ C.mobiusDivisors, (UniqueFactorizationMonoid.moebius e : ℂ) * (C.M / norm e : ℂ) *
        ∑ ij ∈ rectangles F B C.M C.N (norm C.d) (Real.rpow (C.M * C.N) C.δ) Cq,
          ∑ f₁ ∈ divisorBucket F (2 * C.N / norm C.d) ij.1,
            ∑ f₂ ∈ divisorBucket F (2 * C.N / norm C.d) ij.2,
              if C.Y1 B e < norm (f₁ * f₂) ∧ norm (f₁ * f₂) ≤ C.Z1 B e then
                (UniqueFactorizationMonoid.moebius (f₁ * f₂) : ℂ) *
                  ∑ a ∈ C.reflectedRows B unit, ρ a *
                    ∑ b ∈ (boundedNormIdeals F C.L1).filter (fun b => b ≠ ⊥),
                      ∫ q : ℝ × ℝ, frequencyCell C e a f₁ f₂ q.1 q.2 *
                        rowCoefficient C χ e a f₁ f₂ b q.1 q.2
              else 0 := by
  have hrewrite : maskedE3 C B unit ρ =
      C.pairSum (fun p hp => ∑ e ∈ C.mobiusDivisors,
        ∑ ij ∈ rectangles F B C.M C.N (norm C.d) (Real.rpow (C.M*C.N) C.δ) Cq,
          ∑ f₁ ∈ divisorBucket F (2*C.N/norm C.d) ij.1,
            ∑ f₂ ∈ divisorBucket F (2*C.N/norm C.d) ij.2,
              ∑ a ∈ C.reflectedRows B unit,
                ρ a * (C.coefficient p * C.prefactor e p hp * C.primitive p hp a *
                  (if f₁ ∣ p.1 ∧ f₂ ∣ p.2 then
                    if C.Y1 B e < norm (f₁*f₂) ∧ norm (f₁*f₂) ≤ C.Z1 B e then
                      (UniqueFactorizationMonoid.moebius (f₁*f₂) : ℂ) *
                        (Real.sqrt (C.dualScale e p / norm a) / norm (f₁*f₂) : ℂ) *
                          ∑ b ∈ (boundedNormIdeals F C.L1).filter (fun b => b ≠ ⊥),
                            C.reflectedKernel (norm b * Real.sqrt (C.dualScale e p / norm a) / norm (f₁*f₂))
                    else 0
                  else 0))) := by
    unfold maskedE3
    apply pairSum_congr
    intro p hpv hp
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    simp_rw [middle_rectangles C hN hK hnN B Cq hThreshold e he p hpv, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := C.reflectedRows B unit)]
    apply Finset.sum_congr rfl
    intro ij hij
    apply Finset.sum_congr rfl
    intro f₁ hf₁
    apply Finset.sum_congr rfl
    intro f₂ hf₂
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [hrewrite]
  simp_rw [pairSum_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f₁ hf₁
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f₂ hf₂
  simp_rw [pairSum_mul]
  have he0 := ne_bot_of_mem_idealDivisors he
  have hf₁0 := (Finset.mem_filter.mp hf₁).2.1
  have hf₂0 := (Finset.mem_filter.mp hf₂).2.1
  calc
    _ = ∑ a ∈ C.reflectedRows B unit, ρ a *
      ((UniqueFactorizationMonoid.moebius e : ℂ) * (C.M / norm e : ℂ) *
        (if C.Y1 B e < norm (f₁*f₂) ∧ norm (f₁*f₂) ≤ C.Z1 B e then
          (UniqueFactorizationMonoid.moebius (f₁*f₂) : ℂ) *
            ∑ b ∈ (boundedNormIdeals F C.L1).filter (fun b => b ≠ ⊥),
              ∫ q : ℝ × ℝ, frequencyCell C e a f₁ f₂ q.1 q.2 * rowCoefficient C χ e a f₁ f₂ b q.1 q.2
        else 0)) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [cell_identity C χ hχ hFourier hM hN e a f₁ f₂ he0
        (row_nonzero C B unit a ha) hf₁0 hf₂0 B]
    _ = _ := by
      by_cases hw : C.Y1 B e < norm (f₁*f₂) ∧ norm (f₁*f₂) ≤ C.Z1 B e
      · simp only [if_pos hw, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        ring
      · simp [hw]

end DedekindZetaZeroFree.LargeSieve.Bilinear.FiniteFourierRectangles.FourierExpansion

end

end

section

noncomputable section
open scoped NumberField Classical BigOperators ContDiff
open MeasureTheory
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.FiniteFourierRectangles
open ExplicitTerms
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

private lemma row_scale_bounds (Q M B e f a θ q : ℝ) (hQ : 0 < Q) (hM : 0 < M) (hB : 0 < B)
    (he : 0 < e) (hf : 0 < f) (hθ : 1 ≤ θ) (hq : 1 ≤ q)
    (ha : B ≤ a) (haq : a ≤ q*(2*B))
    (hY : Q*Real.sqrt e/(Real.sqrt (2*B*M)*θ) < f)
    (hZ : f ≤ Q*Real.sqrt e*θ/Real.sqrt (B*M)) :
    1/(Real.sqrt 2*(q*θ)) ≤ Q*Real.sqrt e/(f*Real.sqrt (M*a)) ∧
    Q*Real.sqrt e/(f*Real.sqrt (M*a)) ≤ Real.sqrt 2*(q*θ) := by
  have hθ0 : 0 < θ := by linarith
  have hq0 : 0 < q := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le hB ha
  have hse : 0 < Real.sqrt e := Real.sqrt_pos.2 he
  have hsMa : 0 < Real.sqrt (M*a) := by positivity
  have hsBM : 0 < Real.sqrt (B*M) := by positivity
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs2BM : Real.sqrt (2*B*M) = Real.sqrt 2 * Real.sqrt (B*M) := by
    rw [show 2*B*M=2*(B*M) by ring, Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  have hsMa_le : Real.sqrt (M*a) ≤ Real.sqrt 2*q*Real.sqrt (B*M) := by
    have hh : M*a ≤ (Real.sqrt 2*q*Real.sqrt (B*M))^2 := by
      have hsq : (Real.sqrt 2*q*Real.sqrt (B*M))^2 = 2*q^2*(B*M) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (show 0≤B*M by positivity),
          Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]
      rw [hsq]
      nlinarith [mul_nonneg (show 0≤q*(q-1) by positivity) (show 0≤B*M by positivity)]
    exact (Real.sqrt_le_left (by positivity)).2 hh
  have hsBM_le : Real.sqrt (B*M) ≤ Real.sqrt (M*a) := by
    apply Real.sqrt_le_sqrt; nlinarith
  have hfl := (le_div_iff₀ hsBM).mp hZ
  have hfu := (div_lt_iff₀ (mul_pos (by positivity) hθ0)).mp hY
  constructor
  · apply (le_div_iff₀ (mul_pos hf hsMa)).2
    rw [div_mul_eq_mul_div, one_mul]
    apply (div_le_iff₀ (by positivity : 0<Real.sqrt 2*(q*θ))).2
    have h1 := mul_le_mul_of_nonneg_left hsMa_le hf.le
    have h2 := mul_le_mul_of_nonneg_left hfl (mul_pos hs2 hq0).le
    nlinarith
  · apply (div_le_iff₀ (mul_pos hf hsMa)).2
    rw [hs2BM] at hfu
    have h1 := mul_le_mul_of_nonneg_left hsBM_le (mul_pos (mul_pos hf hs2) hθ0).le
    have h2 : Real.sqrt 2*θ ≤ Real.sqrt 2*(q*θ) := by
      have := mul_le_mul_of_nonneg_left hq (mul_pos hs2 hθ0).le
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_pos hf hsMa).le
    nlinarith

 def logBump : ContDiffBump (Real.log 2 / 2) where
  rIn := Real.log 2 / 2
  rOut := 1 + Real.log 2 / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith
 def logCutoff (x : ℝ) : ℝ := logBump x
private lemma logCutoff_smooth : ContDiff ℝ ∞ logCutoff := logBump.contDiff
private lemma logCutoff_one : ∀ x ∈ Set.Icc 0 (Real.log 2), logCutoff x = 1 := by
  intro x hx
  apply logBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff]
  change x - Real.log 2 / 2 ≤ Real.log 2 / 2 ∧ Real.log 2 / 2 - x ≤ Real.log 2 / 2
  constructor <;> linarith [hx.1, hx.2]
private lemma logCutoff_support : Function.support logCutoff ⊆ Set.Icc (-1) (1+Real.log 2) := by
  intro x hx
  have hn : |x - Real.log 2 / 2| < 1 + Real.log 2 / 2 := by
    by_contra hh
    have hz : logCutoff x = 0 := logBump.zero_of_le_dist (by simpa only [Real.dist_eq, logBump] using le_of_not_gt hh)
    exact hx hz
  have hh := abs_lt.mp hn
  constructor <;> linarith [hh.1, hh.2]

private lemma all_positive_rows_inversion {F : Type} [Field F] [NumberField F]
    {c : Ideal (𝓞 F)} {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (C : Context Q) (h b : ℝ) (hh : 0 < h) (hb : 1 ≤ b) :
    Integrable (fun p : ℝ × ℝ => MiddleLogKernel.fourierCoefficient C.reflectedKernel logCutoff h b p.1 p.2) ∧
      ∀ x y, MiddleLogKernel.normalizedKernel C.reflectedKernel logCutoff h b x y =
        ∫ p : ℝ × ℝ, MiddleLogKernel.fourierCoefficient C.reflectedKernel logCutoff h b p.1 p.2 *
          Complex.exp (((2*Real.pi*(p.1*x+p.2*y):ℝ):ℂ)*Complex.I) := by
  obtain ⟨A,hA,henv⟩ := bilinear_middle_log_kernel_envelope
    (principalDiscriminant F) (principalComplexPlaces F) C.source (1/2) (5/2)
    (principalDiscriminant_pos F) (principalComplexPlaces_pos F C.hF)
    (Complex.ofRealCLM.contDiff.comp C.hW.smooth)
    (by intro x hx; by_contra hn; exact hx (by simp [Context.source, C.hW.zero_outside x hn]))
    (by norm_num) (by norm_num) logCutoff logCutoff_smooth logCutoff_one logCutoff_support
  let θ := max 1 (max h h⁻¹)
  have hθ : 1 ≤ θ := le_max_left _ _
  have hθ0 : 0 < θ := by linarith
  have hs : 1 ≤ Real.sqrt 2 := by simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤2 by norm_num)
  have hlow : 1/(Real.sqrt 2*θ) ≤ h := by
    apply (div_le_iff₀ (by positivity : 0<Real.sqrt 2*θ)).2
    have hhθ : h⁻¹ ≤ θ := (le_max_right h h⁻¹).trans (le_max_right 1 _)
    have hhprod : 1 ≤ θ*h := by
      have := mul_le_mul_of_nonneg_right hhθ hh.le
      simpa only [inv_mul_cancel₀ hh.ne'] using this
    have ht : θ ≤ Real.sqrt 2*θ := le_mul_of_one_le_left hθ0.le hs
    nlinarith [mul_le_mul_of_nonneg_right ht hh.le]
  have hhigh : h ≤ Real.sqrt 2*θ :=
    ((le_max_left h h⁻¹).trans (le_max_right 1 _)).trans (le_mul_of_one_le_left hθ0.le hs)
  exact ⟨(henv θ b h hθ hb hlow hhigh).2.2.1, (henv θ b h hθ hb hlow hhigh).2.2.2.1⟩

private lemma reflected_row_bounds {F : Type} [Field F] [NumberField F]
    {c : Ideal (𝓞 F)} {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (C : Context Q) (B : ℝ) (unit : Bool) (hB : 1 ≤ B) (hunit : unit=true→B=1)
    {a : Ideal (𝓞 F)} (ha : a ∈ C.reflectedRows B unit) :
    B ≤ norm a ∧ norm a ≤ ExplicitAssembly.LocalTailGeometry.supportedNormBound c*(2*B) := by
  have hupp := (ExplicitAssembly.LocalTailGeometry.reflected_row_norm C B unit hB ha).2
  refine ⟨?_, hupp⟩
  obtain ⟨⟨t,r⟩,htr,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨htr,hmask⟩ := Finset.mem_filter.mp htr
  obtain ⟨ht,hr⟩ := Finset.mem_product.mp htr
  have ht0 : t ≠ ⊥ := fun hz => hmask.2.2 (by simp [hz])
  have ht1 := ExplicitAssembly.LocalTailGeometry.norm_one_le ht0
  have hrB : B ≤ norm r := by
    cases unit
    · exact ((Sieve.mem_paperShell F c B r).mp (Finset.mem_filter.mp hr).1).2.2.1.le
    · have he := ExplicitAssembly.LocalTailGeometry.unit_row_eq_top hr
      change r = ⊤ at he
      simp [he, hunit rfl, ExplicitTerms.norm]
  rw [ExplicitAssembly.LocalTailGeometry.norm_mul]
  exact hrB.trans (le_mul_of_one_le_left (by unfold ExplicitTerms.norm; positivity) ht1)

private lemma frequencyWeight_integrable : Integrable frequencyWeight := by
  have hh := integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq
  rw [Measure.volume_eq_prod]
  exact hh.congr (Filter.Eventually.of_forall (fun p => by simp [frequencyWeight, mul_inv_rev, mul_comm]))
private lemma frequencyCell_continuous (C : Context Q) (e a f₁ f₂ : Ideal (𝓞 F)) :
    Continuous (fun p : ℝ × ℝ => frequencyCell C e a f₁ f₂ p.1 p.2) := by
  unfold frequencyCell Context.pairSum
  apply continuous_finsetSum
  intro p hp
  split_ifs <;> try fun_prop
  dsimp only
  split_ifs
  · simp only [frequencyPhase]
    fun_prop
  · exact continuous_const
private lemma frequencyCell_bound (C : Context Q) (e a f₁ f₂ : Ideal (𝓞 F)) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ p : ℝ × ℝ, ‖frequencyCell C e a f₁ f₂ p.1 p.2‖ ≤ J := by
  let J := ∑ p ∈ C.pairs, if hp : C.ValidPair p then
    ‖weightedColumn C p.1 * star (weightedColumn C p.2) * C.primitive p hp e * C.primitive p hp a‖ else 0
  refine ⟨J, Finset.sum_nonneg (by intros; split_ifs <;> positivity), ?_⟩
  intro x
  unfold frequencyCell Context.pairSum
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro p hp
  split_ifs <;> try simp
  split_ifs
  · rw [norm_mul]
    have hphase : ‖frequencyPhase C p x.1 x.2‖ = 1 := by
      simp [frequencyPhase, Complex.norm_exp]
    simp only [hphase, mul_one, norm_mul, starRingEnd_apply, norm_star]
    rfl
  · simp; positivity
private lemma weightedCell_integrable (C : Context Q) (e a f₁ f₂ : Ideal (𝓞 F)) :
    Integrable (fun p : ℝ × ℝ => frequencyWeight p * ‖frequencyCell C e a f₁ f₂ p.1 p.2‖) := by
  obtain ⟨J,hJ,hb⟩ := frequencyCell_bound C e a f₁ f₂
  apply Integrable.mono' (frequencyWeight_integrable.mul_const J)
  · have hw : Continuous frequencyWeight := by
      unfold frequencyWeight
      exact (by fun_prop : Continuous (fun p : ℝ × ℝ => (1+p.1^2)*(1+p.2^2))).inv₀
        (fun p => ne_of_gt (by positivity))
    exact hw.aestronglyMeasurable.mul (frequencyCell_continuous C e a f₁ f₂).norm.aestronglyMeasurable
  · filter_upwards with p
    have hw : 0 ≤ frequencyWeight p := by unfold frequencyWeight; positivity
    rw [Real.norm_of_nonneg (mul_nonneg hw (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hb p) hw

private lemma uniform_row_envelope {F : Type} [Field F] [NumberField F]
    {c : Ideal (𝓞 F)} {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (hF : NumberField.IsTotallyComplex F) (W : ℝ → ℝ) (hW : Sieve.SieveWeight W) :
    ∃ A : ℝ, 0 < A ∧ ∀ C : Context Q, C.W = W →
      ∀ (B : ℝ) (unit : Bool), 1 ≤ C.M → 1 ≤ C.N → 0 < C.δ → 1 ≤ B →
        (unit=true→B=1) → ∀ e a f : Ideal (𝓞 F), e ≠ ⊥ → f ≠ ⊥ →
        a ∈ C.reflectedRows B unit → C.Y1 B e < norm f → norm f ≤ C.Z1 B e →
        ∀ b : ℝ, 1 ≤ b → ∀ t s : ℝ,
          ‖MiddleLogKernel.fourierCoefficient C.reflectedKernel logCutoff
            ((C.N/norm C.d)*Real.sqrt (norm e)/(norm f*Real.sqrt (C.M*norm a))) b t s‖ ≤
              A * Real.rpow (C.M*C.N) C.δ * b⁻¹ ^ 2 / ((1+t^2)*(1+s^2)) := by
  obtain ⟨A,hA,henv⟩ := bilinear_middle_log_kernel_envelope
    (principalDiscriminant F) (principalComplexPlaces F) (fun x => (W x:ℂ)) (1/2) (5/2)
    (principalDiscriminant_pos F) (principalComplexPlaces_pos F hF)
    (Complex.ofRealCLM.contDiff.comp hW.smooth)
    (by intro x hx; by_contra hn; exact hx (by simp [hW.zero_outside x hn]))
    (by norm_num) (by norm_num) logCutoff logCutoff_smooth logCutoff_one logCutoff_support
  let q := ExplicitAssembly.LocalTailGeometry.supportedNormBound c
  have hq : 1 ≤ q := ExplicitAssembly.LocalTailGeometry.supportedNormBound_one_le c
  refine ⟨A*q, by positivity, ?_⟩
  intro C hCW B unit hM hN hδ hB hunit e a f he hf ha hY hZ b hb t s
  have hn : 0 < norm C.d := lt_of_lt_of_le zero_lt_one
    (ExplicitAssembly.LocalTailGeometry.norm_one_le C.hd0)
  have he0 : 0 < norm e := lt_of_lt_of_le zero_lt_one
    (ExplicitAssembly.LocalTailGeometry.norm_one_le he)
  have hf0 : 0 < norm f := lt_of_lt_of_le zero_lt_one
    (ExplicitAssembly.LocalTailGeometry.norm_one_le hf)
  let θ := Real.rpow (C.M*C.N) C.δ
  have hθ : 1 ≤ θ := Real.one_le_rpow (by nlinarith : 1 ≤ C.M*C.N) hδ.le
  have hθ0 : 0 < θ := by linarith
  have hrpow : Real.rpow (C.M*C.N) (-C.δ) = θ⁻¹ := Real.rpow_neg (by nlinarith : 0 ≤ C.M*C.N) C.δ
  have hY' : (C.N/norm C.d)*Real.sqrt (norm e)/(Real.sqrt (2*B*C.M)*θ)<norm f := by
    convert hY using 1
    unfold Context.Y1
    rw [hrpow]
    ring
  have hZ' : norm f ≤ (C.N/norm C.d)*Real.sqrt (norm e)*θ/Real.sqrt (B*C.M) := by
    convert hZ using 1
    unfold Context.Z1 θ
    ring
  have hra := reflected_row_bounds C B unit hB hunit ha
  have hs := row_scale_bounds (C.N/norm C.d) C.M B (norm e) (norm f) (norm a) θ q
    (div_pos (by linarith) hn) (by linarith) (by linarith) he0 hf0 hθ hq hra.1 hra.2 hY' hZ'
  have hqθ : 1 ≤ q*θ := by nlinarith
  have hcoeff := (henv (q*θ) b ((C.N/norm C.d)*Real.sqrt (norm e)/(norm f*Real.sqrt (C.M*norm a)))
    hqθ hb hs.1 hs.2).1 t s
  have hk : C.reflectedKernel = SquareSecondPass.reflectedTransform (principalDiscriminant F)
      (principalComplexPlaces F) (fun x => (W x:ℂ)) := by
    have hs : C.source = fun x => (W x:ℂ) := by ext x; simp [Context.source, hCW]
    simp only [Context.reflectedKernel, hs]
  rw [hk]
  convert hcoeff using 1 <;> ring

private lemma moebius_le_one {F : Type} [Field F] [NumberField F] (a : Ideal (𝓞 F)) :
    ‖(UniqueFactorizationMonoid.moebius a : ℂ)‖ ≤ 1 := by
  rw [UniqueFactorizationMonoid.moebius]
  split_ifs
  · rw [Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one, one_pow]
  · simp
private lemma integral_product_bound (f g : ℝ × ℝ → ℂ) (J : ℝ) (hJ : 0 ≤ J)
    (hint : Integrable (fun p => frequencyWeight p * ‖f p‖))
    (hf : AEStronglyMeasurable f) (hg : AEStronglyMeasurable g)
    (hbound : ∀ p, ‖g p‖ ≤ J * frequencyWeight p) :
    ‖∫ p, f p * g p‖ ≤ J * ∫ p, frequencyWeight p * ‖f p‖ := by
  have hw : ∀ p, 0 ≤ frequencyWeight p := fun p => by unfold frequencyWeight; positivity
  have hmul : Integrable (fun p => f p * g p) := by
    apply Integrable.mono' (hint.const_mul J)
    · exact hf.mul hg
    · filter_upwards with p
      rw [norm_mul]
      have hh := mul_le_mul_of_nonneg_left (hbound p) (norm_nonneg (f p))
      nlinarith
  calc
    ‖∫ p, f p*g p‖ ≤ ∫ p, ‖f p*g p‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p, J*(frequencyWeight p*‖f p‖) := by
      apply integral_mono hmul.norm (hint.const_mul J)
      intro p
      dsimp only
      rw [norm_mul]
      have hh := mul_le_mul_of_nonneg_left (hbound p) (norm_nonneg (f p))
      nlinarith
    _ = _ := integral_const_mul _ _

set_option maxHeartbeats 1000000

theorem fourier_rows_bound
    (D : Sieve.AllIndexNormalizedFamilyData Q) (core : D.bad = c)
    (hF : NumberField.IsTotallyComplex F) (W : ℝ → ℝ) (hW : Sieve.SieveWeight W) :
    ∃ A : ℝ, 0 < A ∧
      ∀ C : Context Q, C.D = D → C.W = W →
      1 ≤ C.M → 1 ≤ C.N → 0 < C.δ → 1 ≤ C.K → C.K ≤ C.M →
      norm C.d ≤ 2 * C.N →
      Function.support C.lam ⊆ (Sieve.paperShell F c C.N : Set (Ideal (𝓞 F))) →
      ∀ (B Cq : ℝ) (unit : Bool), 1 ≤ B → B ≤ C.K →
      (unit = true → B = 1) → 1 ≤ Cq → Threshold C B Cq →
      ∀ ρ : Ideal (𝓞 F) → ℂ,
        (∀ a ∈ C.reflectedRows B unit, ‖ρ a‖ ≤ 1) →
        ‖maskedE3 C B unit ρ‖ ≤ A * C.M * Real.rpow (C.M * C.N) C.δ *
          dualNormCost C * integratedCost C B Cq unit := by
  obtain ⟨A,hA,henv⟩ := uniform_row_envelope (Q := Q) hF W hW
  refine ⟨A,hA,?_⟩
  intro C hCD hCW hM hN hδ hK hKM hnN hlam B Cq unit hB hBK hunit hCq hT ρ hρ
  let θ := Real.rpow (C.M*C.N) C.δ
  let I := fun e a f₁ f₂ : Ideal (𝓞 F) =>
    ∫ p : ℝ × ℝ, frequencyWeight p * ‖frequencyCell C e a f₁ f₂ p.1 p.2‖
  have hI : ∀ e a f₁ f₂, 0 ≤ I e a f₁ f₂ := by
    intros
    apply integral_nonneg
    intro p
    exact mul_nonneg (by unfold frequencyWeight; positivity) (norm_nonneg _)
  have hθ : 0 ≤ θ := Real.rpow_nonneg (by nlinarith) _
  have hdual : 0 ≤ dualNormCost C := Finset.sum_nonneg (fun b hb => sq_nonneg _)
  have hfac : 0 ≤ A*θ*dualNormCost C := mul_nonneg (mul_nonneg hA.le hθ) hdual
  have hcell : ∀ e ∈ C.mobiusDivisors, ∀ a ∈ C.reflectedRows B unit,
      ∀ f₁ f₂ : Ideal (𝓞 F), f₁ ≠ ⊥ → f₂ ≠ ⊥ →
      C.Y1 B e < norm (f₁*f₂) → norm (f₁*f₂) ≤ C.Z1 B e →
      ∀ b ∈ (boundedNormIdeals F C.L1).filter (fun b => b ≠ ⊥),
      ‖∫ p : ℝ × ℝ, frequencyCell C e a f₁ f₂ p.1 p.2 *
        FourierExpansion.rowCoefficient C logCutoff e a f₁ f₂ b p.1 p.2‖ ≤
          (A*θ*(norm b)⁻¹ ^ 2) * I e a f₁ f₂ := by
    intro e he a ha f₁ f₂ hf₁ hf₂ hY hZ b hb
    have he0 := ne_bot_of_mem_idealDivisors he
    have hb0 := (Finset.mem_filter.mp hb).2
    have hb1 := ExplicitAssembly.LocalTailGeometry.norm_one_le hb0
    have ha0 : a ≠ ⊥ := by
      have han := (ExplicitAssembly.LocalTailGeometry.reflected_row_norm C B unit hB ha).1
      intro hz; simp [hz, ExplicitTerms.norm] at han; linarith
    have hscale : 0 < FourierExpansion.rowScale C e a f₁ f₂ := by
      unfold FourierExpansion.rowScale
      have hd := ExplicitAssembly.LocalTailGeometry.norm_one_le C.hd0
      have he' := ExplicitAssembly.LocalTailGeometry.norm_one_le he0
      have hf' := ExplicitAssembly.LocalTailGeometry.norm_one_le (mul_ne_zero hf₁ hf₂)
      have ha' := ExplicitAssembly.LocalTailGeometry.norm_one_le ha0
      positivity
    have hcf := (all_positive_rows_inversion C (FourierExpansion.rowScale C e a f₁ f₂) (norm b) hscale hb1).1
    apply integral_product_bound _ _ (A*θ*(norm b)⁻¹ ^ 2) (by positivity)
      (weightedCell_integrable C e a f₁ f₂)
      (frequencyCell_continuous C e a f₁ f₂).aestronglyMeasurable hcf.aestronglyMeasurable
    intro p
    have hh := henv C hCW B unit hM hN hδ hB hunit e a (f₁*f₂) he0
      (mul_ne_zero hf₁ hf₂) ha hY hZ (norm b) hb1 p.1 p.2
    simpa only [FourierExpansion.rowCoefficient, FourierExpansion.rowScale, frequencyWeight, div_eq_mul_inv] using hh
  have hsum_b : ∀ e ∈ C.mobiusDivisors, ∀ a ∈ C.reflectedRows B unit,
      ∀ f₁ f₂ : Ideal (𝓞 F), f₁ ≠ ⊥ → f₂ ≠ ⊥ →
      C.Y1 B e < norm (f₁*f₂) → norm (f₁*f₂) ≤ C.Z1 B e →
      ‖ρ a * ∑ b ∈ (boundedNormIdeals F C.L1).filter (fun b => b ≠ ⊥),
        ∫ p : ℝ × ℝ, frequencyCell C e a f₁ f₂ p.1 p.2 *
          FourierExpansion.rowCoefficient C logCutoff e a f₁ f₂ b p.1 p.2‖ ≤
            A*θ*dualNormCost C*I e a f₁ f₂ := by
    intro e he a ha f₁ f₂ hf₁ hf₂ hY hZ
    rw [norm_mul]
    calc
      _ ≤ 1 * ∑ b ∈ (boundedNormIdeals F C.L1).filter (fun b => b ≠ ⊥),
        ‖∫ p : ℝ × ℝ, frequencyCell C e a f₁ f₂ p.1 p.2 *
          FourierExpansion.rowCoefficient C logCutoff e a f₁ f₂ b p.1 p.2‖ :=
        mul_le_mul (hρ a ha) (norm_sum_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ ∑ b ∈ (boundedNormIdeals F C.L1).filter (fun b => b ≠ ⊥),
        A*θ*(norm b)⁻¹ ^ 2*I e a f₁ f₂ := by
        rw [one_mul]
        exact Finset.sum_le_sum (fun b hb => hcell e he a ha f₁ f₂ hf₁ hf₂ hY hZ b hb)
      _ = _ := by simp only [dualNormCost, Finset.mul_sum, Finset.sum_mul]
  let rect := rectangles F B C.M C.N (norm C.d) θ Cq
  let bucket := divisorBucket F (2*C.N/norm C.d)
  let cost := ∑ e ∈ C.mobiusDivisors, (norm e)⁻¹ *
    ∑ ij ∈ rect, ∑ f₁ ∈ bucket ij.1, ∑ f₂ ∈ bucket ij.2,
      ∑ a ∈ C.reflectedRows B unit, I e a f₁ f₂
  have hcost : integratedCost C B Cq unit = cost := by
    unfold integratedCost frequencyCost rectangleCost
    simp only [Finset.mul_sum]
    have rearr (p : ℝ × ℝ) (e : Ideal (𝓞 F)) (v : ℝ) :
        frequencyWeight p * ((norm e)⁻¹ * v) = (norm e)⁻¹ * (frequencyWeight p * v) := by ring
    simp_rw [rearr]
    simp only [← Finset.mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro e he
      rw [integral_const_mul]
      congr 1
      simp only [Finset.mul_sum]
      rw [integral_finsetSum]
      ·
        apply Finset.sum_congr rfl
        intro ij hij
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro f₁ hf₁
          rw [integral_finsetSum]
          · apply Finset.sum_congr rfl
            intro f₂ hf₂
            rw [integral_finsetSum _ (fun a ha => weightedCell_integrable C e a f₁ f₂)]
          · intro f₂ hf₂
            exact integrable_finsetSum _ (fun a ha => weightedCell_integrable C e a f₁ f₂)
        · intro f₁ hf₁
          exact integrable_finsetSum _ (fun f₂ hf₂ => integrable_finsetSum _ (fun a ha => weightedCell_integrable C e a f₁ f₂))
      · intro ij hij
        exact integrable_finsetSum _ (fun f₁ hf₁ => integrable_finsetSum _ (fun f₂ hf₂ => integrable_finsetSum _ (fun a ha => weightedCell_integrable C e a f₁ f₂)))
    · intro e he
      have hh : Integrable (fun p : ℝ × ℝ =>
          ∑ ij ∈ rect, ∑ f₁ ∈ bucket ij.1, ∑ f₂ ∈ bucket ij.2,
            ∑ a ∈ C.reflectedRows B unit, frequencyWeight p * ‖frequencyCell C e a f₁ f₂ p.1 p.2‖) :=
        integrable_finsetSum _ (fun ij hij => integrable_finsetSum _ (fun f₁ hf₁ => integrable_finsetSum _ (fun f₂ hf₂ => integrable_finsetSum _ (fun a ha => weightedCell_integrable C e a f₁ f₂))))
      have hh' := hh.const_mul (norm e)⁻¹
      simpa only [rect, bucket, θ, ← Finset.mul_sum] using hh'
  rw [FourierExpansion.maskedE3_eq_fourier_rectangles C logCutoff logCutoff_one
    (all_positive_rows_inversion C) hM hN hK hnN B Cq unit hT ρ]
  rw [hcost]
  calc
    _ ≤ ∑ e ∈ C.mobiusDivisors, (C.M*(norm e)⁻¹) *
        ∑ ij ∈ rect, ∑ f₁ ∈ bucket ij.1, ∑ f₂ ∈ bucket ij.2,
          ∑ a ∈ C.reflectedRows B unit, A*θ*dualNormCost C*I e a f₁ f₂ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro e he
      rw [norm_mul, norm_mul]
      have he0 := ne_bot_of_mem_idealDivisors he
      have hen := ExplicitAssembly.LocalTailGeometry.norm_one_le he0
      have hpref : ‖(C.M/norm e : ℂ)‖ = C.M*(norm e)⁻¹ := by
        rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
      rw [hpref]
      have hnon : 0 ≤ C.M*(norm e)⁻¹ := by positivity
      apply mul_le_mul (mul_le_of_le_one_left hnon (moebius_le_one e)) ?_ (norm_nonneg _) hnon
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro ij hij
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro f₁ hf₁
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro f₂ hf₂
      have hf₁0 := (Finset.mem_filter.mp hf₁).2.1
      have hf₂0 := (Finset.mem_filter.mp hf₂).2.1
      split_ifs with hw
      · rw [norm_mul]
        apply (mul_le_of_le_one_left (norm_nonneg _) (moebius_le_one (f₁*f₂))).trans
        apply (norm_sum_le _ _).trans
        exact Finset.sum_le_sum (fun a ha => hsum_b e he a ha f₁ f₂ hf₁0 hf₂0 hw.1 hw.2)
      · simp only [norm_zero]
        exact Finset.sum_nonneg (fun a ha => mul_nonneg hfac (hI e a f₁ f₂))
    _ = A*C.M*θ*dualNormCost C*cost := by
      dsimp only [cost]
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro ij hij
      apply Finset.sum_congr rfl
      intro f₁ hf₁
      apply Finset.sum_congr rfl
      intro f₂ hf₂
      apply Finset.sum_congr rfl
      intro a ha
      ring

end DedekindZetaZeroFree.LargeSieve.Bilinear.FiniteFourierRectangles

end

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.Errors.LargeDirectRectangles
section







section

noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDirect

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

private theorem fixed_mass_le (C : Context Q) : fixedDivisorMass C ≤ (idealDivisorCount (c * C.d) : ℝ) := by
  have hc : c ≠ ⊥ := by simpa only [C.core] using C.D.bad_ne_bot
  have hcd : c * C.d ≠ ⊥ := mul_ne_zero hc C.hd0
  have hsub : C.mobiusDivisors ⊆ idealDivisors (c * C.d) := by
    intro f hf
    apply (mem_idealDivisors hcd).mpr
    have hr : (c * C.d).radical ≠ ⊥ := by
      intro h
      have := Ideal.le_radical (I := c * C.d)
      rw [h] at this
      exact hcd (le_bot_iff.mp this)
    exact ((mem_idealDivisors hr).mp hf).trans (Ideal.dvd_iff_le.mpr Ideal.le_radical)
  calc
    fixedDivisorMass C ≤ ∑ f ∈ C.mobiusDivisors, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro f hf
      have hf0 := ne_bot_of_mem_idealDivisors hf
      have hn : 1 ≤ norm f := by
        have hp : 0 < Ideal.absNorm f := Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hf0)
        change 1 ≤ (Ideal.absNorm f : ℝ)
        exact_mod_cast (Nat.succ_le_of_lt hp : 1 ≤ Ideal.absNorm f)
      exact (div_le_one (by linarith : 0 < norm f)).mpr hn
    _ = (C.mobiusDivisors.card : ℝ) := by simp
    _ ≤ (idealDivisorCount (c * C.d) : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
private theorem rectangle_card_le (C : Context Q) (B : ℝ) :
    ((ErrorRectangles.directRectangles C B).card : ℝ) ≤
      (Vendor.dyadicLength (2 * max 1 (C.N / norm C.d)) + 1 : ℝ) ^ 2 := by
  have h12 : (ErrorRectangles.directRectangles C B).card ≤
      ((ErrorRectangles.scales (C.N / norm C.d)) ×ˢ
        (ErrorRectangles.scales (C.N / norm C.d))).card := by
    apply Finset.card_le_card
    intro P hP
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1
  have hs : (ErrorRectangles.scales (C.N / norm C.d)).card ≤
      Vendor.dyadicLength (2 * max 1 (C.N / norm C.d)) + 1 := by
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_image_le).trans (by rw [Finset.card_range])) 1)
  have hd : (ErrorRectangles.directRectangles C B).card ≤
      (Vendor.dyadicLength (2 * max 1 (C.N / norm C.d)) + 1) ^ 2 := by
    exact h12.trans (by
      rw [Finset.card_product, pow_two]
      exact Nat.mul_le_mul hs hs)
  exact_mod_cast hd

theorem fixed_cost_epsilon
    (D : Sieve.AllIndexNormalizedFamilyData Q) (W : ℝ → ℝ)
    (η : ℝ) (hη : 0 < η) :
    ∃ J : ℝ, 0 < J ∧ ∀ C : Context Q, C.D = D → C.W = W →
      1 ≤ C.M → 1 ≤ C.N → 1 ≤ norm C.d → ∀ B : ℝ,
        residueMagnitude C * fixedDivisorMass C *
            ((ErrorRectangles.directRectangles C B).card : ℝ) ≤
          J * Real.rpow (C.M * C.N * norm C.d) η := by
  classical
  by_cases hex : ∃ C₀ : Context Q, C₀.D = D ∧ C₀.W = W
  · obtain ⟨C₀, hD₀, hW₀⟩ := hex
    let e := η / 3
    have he : 0 < e := by dsimp [e]; linarith
    obtain ⟨A, hA, hdiv⟩ := ideal_divisor_count_le_rpow F e he
    let R := residueMagnitude C₀ + 1
    let T := max 1 (norm c)
    let L := 2 + 1 / (e * Real.log 2)
    let H := L * (2 : ℝ) ^ e
    have hR : 0 < R := by dsimp [R, residueMagnitude]; positivity
    have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hL : 0 < L := Vendor.dyadicLength_small_power_constant_pos he
    have hH : 0 < H := mul_pos hL (Real.rpow_pos_of_pos (by norm_num) _)
    refine ⟨R * (A * T ^ e) * H ^ 2, by positivity, ?_⟩
    intro C hD hW hM hN hn B
    let Z := C.M * C.N * norm C.d
    have hMN : 1 ≤ C.M * C.N := one_le_mul_of_one_le_of_one_le hM hN
    have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hMN hn
    have hnZ : norm C.d ≤ Z := le_mul_of_one_le_left (by linarith) hMN
    have hNZ : C.N ≤ Z := by
      dsimp [Z]
      calc C.N ≤ C.M * C.N := le_mul_of_one_le_left (by linarith) hM
        _ ≤ C.M * C.N * norm C.d := le_mul_of_one_le_right (by linarith) hn
    have hr : residueMagnitude C ≤ R := by
      have hk : C.kappa = C₀.kappa := rfl
      have hm : C.mass = C₀.mass := by
        simp only [Context.mass, Context.source, hW, hW₀]
      dsimp [R, residueMagnitude]
      rw [hk, hm]
      linarith
    have hf : fixedDivisorMass C ≤ (A * T ^ e) * Z ^ e := by
      have hnorm : norm (c * C.d) = norm c * norm C.d := by
        simp [norm, map_mul]
      have hb : norm (c * C.d) ≤ T * Z := by
        rw [hnorm]
        exact mul_le_mul (le_max_right _ _) hnZ (by dsimp [norm]; positivity) hT.le
      calc fixedDivisorMass C ≤ (idealDivisorCount (c * C.d) : ℝ) := fixed_mass_le C
        _ ≤ A * (norm (c * C.d)) ^ e := hdiv _
        _ ≤ A * (T * Z) ^ e := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by dsimp [norm]; positivity) hb he.le) (by linarith)
        _ = (A * T ^ e) * Z ^ e := by rw [Real.mul_rpow hT.le (by linarith)]; ring
    have hx : 2 * max 1 (C.N / norm C.d) ≤ 2 * Z := by
      have hd : C.N / norm C.d ≤ C.N := (div_le_self (by linarith) hn)
      exact mul_le_mul_of_nonneg_left (max_le hZ (hd.trans hNZ)) (by norm_num)
    have hl : (Vendor.dyadicLength (2 * max 1 (C.N / norm C.d)) + 1 : ℝ) ≤ H * Z ^ e := by
      calc _ ≤ L * (2 * max 1 (C.N / norm C.d)) ^ e :=
          Vendor.dyadicLength_small_power he (by
            have := le_max_left (1 : ℝ) (C.N / norm C.d); linarith)
        _ ≤ L * (2 * Z) ^ e := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hx he.le) hL.le
        _ = H * Z ^ e := by dsimp [H]; rw [Real.mul_rpow (by norm_num) (by linarith)]; ring
    have hc : ((ErrorRectangles.directRectangles C B).card : ℝ) ≤ (H * Z ^ e) ^ 2 :=
      (rectangle_card_le C B).trans (pow_le_pow_left₀ (by positivity) hl 2)
    have hf0 : 0 ≤ fixedDivisorMass C := by
      unfold fixedDivisorMass
      exact Finset.sum_nonneg (fun f _ => by dsimp [norm]; positivity)
    calc residueMagnitude C * fixedDivisorMass C * ((ErrorRectangles.directRectangles C B).card : ℝ)
        ≤ (R * ((A * T ^ e) * Z ^ e)) * (H * Z ^ e) ^ 2 :=
          mul_le_mul (mul_le_mul hr hf hf0 hR.le) hc (by positivity) (by positivity)
      _ = (R * (A * T ^ e) * H ^ 2) * Z ^ η := by
        have hp : Z ^ e * Z ^ e * Z ^ e = Z ^ η := by
          rw [← Real.rpow_add (by linarith : 0 < Z), ← Real.rpow_add (by linarith : 0 < Z)]
          congr 1
          dsimp [e]
          ring
        calc _ = (R * (A * T ^ e) * H ^ 2) * (Z ^ e * Z ^ e * Z ^ e) := by ring
          _ = _ := by rw [hp]
  · refine ⟨1, zero_lt_one, ?_⟩
    intro C hD hW
    exact False.elim (hex ⟨C, hD, hW⟩)

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDirect

end

end

section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/

noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDirect

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

def incidenceEnergy (C : Context Q) (P : ℝ) : ℝ :=
  ∑ u ∈ C.columns,
    (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors u).toFinset.card *
      (((divisorBin (F := F) P).filter (fun f => f ∣ u)).card : ℝ) *
        ‖C.lam (C.d * u)‖ ^ 2

private lemma col_data (C : Context Q) {u : Ideal (𝓞 F)} (hu : u ∈ C.columns) :
    u ≠ ⊥ ∧ Squarefree u ∧ u ⊔ c = ⊤ ∧ Squarefree (C.d * u) ∧
      (C.d * u) ⊔ c = ⊤ ∧ Q.cls (C.d * u) = C.g := by
  obtain ⟨ha, hb, hg⟩ := Finset.mem_filter.mp hu
  obtain ⟨hs, hc, -⟩ := (Sieve.mem_idealAdmissibleFinset F c _ _).mp ha
  obtain ⟨hds, hdc, -, -⟩ := (Sieve.mem_paperShell F c _ _).mp hb
  exact ⟨hs.ne_zero, hs, hc, hds, hdc, hg⟩

private lemma valid_iff (C : Context Q) {u v : Ideal (𝓞 F)}
    (hu : u ∈ C.columns) (hv : v ∈ C.columns) :
    C.ValidPair (u,v) ↔ u ⊔ v = ⊤ ∧ (u ≠ ⊤ ∨ v ≠ ⊤) := by
  obtain ⟨hu0, hus, huc, hdus, hduc, hgu⟩ := col_data C hu
  obtain ⟨hv0, hvs, hvc, hdvs, hdvc, hgv⟩ := col_data C hv
  constructor
  · intro h
    refine ⟨h.huv, ?_⟩
    by_contra hn
    push Not at hn
    exact h.offDiagonal (by simp [hn.1, hn.2])
  · rintro ⟨huv, hoff⟩
    have hdu := IsRelPrime.of_squarefree_mul hdus
    have hdv := IsRelPrime.of_squarefree_mul hdvs
    have hduv : C.d ⊔ u * v = ⊤ :=
      Ideal.isUnit_iff.mp ((hdu.mul_right hdv)
        (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right))
    have hclass : Q.cls (C.d * u) = Q.cls (C.d * v) := hgu.trans hgv.symm
    have hquot : Q.cls u = Q.cls v := by
      letI := Q.instGroup
      apply mul_left_cancel (a := Q.cls C.d)
      rw [← Q.cls_mul C.d u C.hdc huc, ← Q.cls_mul C.d v C.hdc hvc]
      exact hclass
    refine ⟨hu0, hv0, hus, hvs, huc, hvc, hdus, hdvs, hduc, hdvc,
      huv, hduv, hclass, hquot, ?_⟩
    intro htop
    have hut : u = ⊤ := top_unique (htop.symm.trans_le Ideal.mul_le_left)
    have hvt : v = ⊤ := top_unique (htop.symm.trans_le Ideal.mul_le_right)
    rcases hoff with h | h <;> contradiction

private lemma row_data (C : Context Q) (B : ℝ) (unit : Bool)
    (hunit : unit = true → B = 1) (hB : 1 ≤ B) {a : Ideal (𝓞 F)}
    (ha : a ∈ C.originalRows B unit) :
    a ∈ Sieve.idealAdmissibleFinset F c (2 * B) ∧ a ⊔ (c * C.d) = ⊤ := by
  cases unit
  · obtain ⟨ha, -⟩ := Finset.mem_filter.mp ha
    obtain ⟨hs, hc, -, hn⟩ := (Sieve.mem_paperShell F (c * C.d) B _).mp ha
    refine ⟨(Sieve.mem_idealAdmissibleFinset F c _ _).mpr ⟨hs, ?_, hn⟩, hc⟩
    exact top_unique (hc.symm.trans_le (sup_le_sup_left Ideal.mul_le_left a))
  · have hBeq := hunit rfl
    have hat : a = ⊤ := Finset.mem_singleton.mp (Finset.mem_filter.mp ha).1
    subst a
    constructor
    · apply (Sieve.mem_idealAdmissibleFinset F c _ _).mpr
      refine ⟨by simpa only [← Ideal.one_eq_top] using squarefree_one, by simp, ?_⟩
      simp [hBeq]
    · simp

private lemma pair_sum_as_product (C : Context Q) (B : ℝ) (unit : Bool)
    (hunit : unit = true → B = 1) (hB : 1 ≤ B)
    (a : Ideal (𝓞 F)) (ha : a ∈ C.originalRows B unit) (f₁ f₂ : Ideal (𝓞 F)) :
    C.pairSum (fun p hp => if f₁ ∣ p.1 ∧ f₂ ∣ p.2 then
      C.coefficient p * C.primitive p hp a else 0) =
    ∑ u ∈ C.columns, ∑ v ∈ C.columns,
      if u ⊔ v = ⊤ ∧ (u ≠ ⊤ ∨ v ≠ ⊤) ∧ f₁ ∣ u ∧ f₂ ∣ v then
        C.lam (C.d * u) * starRingEnd ℂ (C.lam (C.d * v)) *
          (Q.χ u) a * starRingEnd ℂ ((Q.χ v) a) else 0 := by
  unfold Context.pairSum Context.pairs
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  have hiff := valid_iff C hu hv
  by_cases hp : C.ValidPair (u,v)
  · have hprim := (C.primitive_spec (u,v) hp).2.2 a (row_data C B unit hunit hB ha).2
    simp only [if_pos hp, dif_pos hp, hiff.mp hp, true_and, and_true]
    rw [hprim.2]
    by_cases hf : f₁ ∣ u ∧ f₂ ∣ v
    · simp only [if_pos hf, Context.coefficient]
      change C.lam (C.d * u) * starRingEnd ℂ (C.lam (C.d * v)) *
        ((Q.χ u) a * starRingEnd ℂ ((Q.χ v) a)) = _
      ring
    · simp [hf]
  · have hn : ¬(u ⊔ v = ⊤ ∧ (u ≠ ⊤ ∨ v ≠ ⊤)) := mt hiff.mpr hp
    simp only [if_neg hp]
    rw [if_neg (by tauto)]

 def coprimeMass (C : Context Q) (B : ℝ) (unit : Bool) (P : ℝ × ℝ)
    (U V : Finset (Ideal (𝓞 F))) : ℝ :=
  Sieve.DivisorSeparation.idealDivisorRectangle F c Q
    (divisorBin P.1) (divisorBin P.2) (C.originalRows B unit) U V
    (fun u => C.lam (C.d * u)) (fun u => C.lam (C.d * u))

private lemma rectangleMass_le (C : Context Q) (B : ℝ) (unit : Bool)
    (hunit : unit = true → B = 1) (hB : 1 ≤ B) (P : ℝ × ℝ) :
    rectangleMass C B unit P ≤
      coprimeMass C B unit P (C.columns.filter (fun u => u ≠ ⊤)) C.columns +
      coprimeMass C B unit P (C.columns.filter (fun u => u = ⊤))
        (C.columns.filter (fun v => v ≠ ⊤)) := by
  unfold rectangleMass coprimeMass Sieve.DivisorSeparation.idealDivisorRectangle
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro f₁ hf₁
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro f₂ hf₂
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha
  rw [pair_sum_as_product C B unit hunit hB a ha]
  rw [Finset.sum_filter, Finset.sum_filter]
  simp only [Finset.sum_filter]
  apply le_trans (b := ‖(∑ u ∈ C.columns, ∑ v ∈ C.columns,
      if u ⊔ v = ⊤ ∧ (u ≠ ⊤ ∨ v ≠ ⊤) ∧ f₁ ∣ u ∧ f₂ ∣ v then
        C.lam (C.d * u) * starRingEnd ℂ (C.lam (C.d * v)) *
          (Q.χ u) a * starRingEnd ℂ ((Q.χ v) a) else 0)‖) (le_refl _)
  have he : (∑ u ∈ C.columns, ∑ v ∈ C.columns,
      if u ⊔ v = ⊤ ∧ (u ≠ ⊤ ∨ v ≠ ⊤) ∧ f₁ ∣ u ∧ f₂ ∣ v then
        C.lam (C.d * u) * starRingEnd ℂ (C.lam (C.d * v)) *
          (Q.χ u) a * starRingEnd ℂ ((Q.χ v) a) else 0) =
      (∑ u ∈ C.columns, if u ≠ ⊤ then ∑ v ∈ C.columns,
        if u ⊔ v = ⊤ ∧ f₁ ∣ u ∧ f₂ ∣ v then
          C.lam (C.d * u) * starRingEnd ℂ (C.lam (C.d * v)) *
            (Q.χ u) a * starRingEnd ℂ ((Q.χ v) a) else 0 else 0) +
      (∑ u ∈ C.columns, if u = ⊤ then ∑ v ∈ C.columns,
        if v ≠ ⊤ then if u ⊔ v = ⊤ ∧ f₁ ∣ u ∧ f₂ ∣ v then
          C.lam (C.d * u) * starRingEnd ℂ (C.lam (C.d * v)) *
            (Q.χ u) a * starRingEnd ℂ ((Q.χ v) a) else 0 else 0 else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    by_cases hut : u = ⊤
    · simp only [hut, ne_eq, not_true_eq_false, if_false, if_true, zero_add]
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hvt : v = ⊤ <;> simp [hvt]
    · simp only [hut, ne_eq, not_false_eq_true, if_false, if_true, add_zero, true_or, true_and]
  rw [he]
  exact norm_add_le _ _

private lemma U_nonneg (B X : ℝ) : 0 ≤ ErrorRectangles.U Q B X := by
  exact Real.sSup_nonneg' ⟨0, Or.inl rfl, le_rfl⟩

private lemma incidence_nonneg (C : Context Q) (P : ℝ) : 0 ≤ incidenceEnergy C P := by
  unfold incidenceEnergy
  positivity

private lemma coprimeMass_bound (C : Context Q) (B : ℝ) (unit : Bool) (P : ℝ × ℝ)
    (hP₁ : 1 ≤ P.1) (hP₂ : 1 ≤ P.2)
    (H K : ℝ) (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hcard : ∀ X : ℝ, 1 ≤ X → ((divisorBin (F := F) X).card : ℝ) ≤ 2 * H * X)
    (hOp : ∀ P₀ ∈ ({P.1, P.2} : Finset ℝ), ∀ f ∈ divisorBin (F := F) P₀,
      ∀ V : Finset (Ideal (𝓞 F)), V ⊆ C.columns → ∀ z : Ideal (𝓞 F) → ℂ,
        (∑ a ∈ C.originalRows B unit, ‖∑ u ∈ V,
          if f ∣ u then z u * (Q.χ u) a else 0‖ ^ 2) ≤
          (K * ErrorRectangles.U Q B (C.N / (norm C.d * P₀))) * ∑ u ∈ V, ‖z u‖ ^ 2)
    (V₁ V₂ : Finset (Ideal (𝓞 F))) (hV₁ : V₁ ⊆ C.columns) (hV₂ : V₂ ⊆ C.columns) :
    coprimeMass C B unit P V₁ V₂ ≤
      2 * H * K * Real.sqrt (P.1 * P.2) *
        Real.sqrt (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
          ErrorRectangles.U Q B (C.N / (norm C.d * P.2))) *
        Real.sqrt (incidenceEnergy C P.1 * incidenceEnergy C P.2) := by
  have hH0 : 0 ≤ H := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hp₁0 : 0 ≤ P.1 := by linarith
  have hp₂0 : 0 ≤ P.2 := by linarith
  have hi₁ := incidence_nonneg C P.1
  have hi₂ := incidence_nonneg C P.2
  have hu₁ := U_nonneg (Q := Q) B (C.N / (norm C.d * P.1))
  have hu₂ := U_nonneg (Q := Q) B (C.N / (norm C.d * P.2))
  let E (X : ℝ) (V : Finset (Ideal (𝓞 F))) : ℝ := ∑ u ∈ V,
    (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors u).toFinset.card *
      (((divisorBin (F := F) X).filter (fun f => f ∣ u)).card : ℝ) *
        ‖C.lam (C.d * u)‖ ^ 2
  have hE0 : ∀ X V, 0 ≤ E X V := by intros; unfold E; positivity
  have hE : ∀ X V, V ⊆ C.columns → E X V ≤ incidenceEnergy C X := by
    intros X V hv
    exact Finset.sum_le_sum_of_subset_of_nonneg hv (by intros; positivity)
  have hh := Sieve.DivisorSeparation.rectangle_operator_bound Q
    (divisorBin P.1) (divisorBin P.2) (C.originalRows B unit) V₁ V₂
    (fun u hu => (col_data C (hV₁ hu)).1) (fun u hu => (col_data C (hV₂ hu)).1)
    (K * ErrorRectangles.U Q B (C.N / (norm C.d * P.1)))
    (K * ErrorRectangles.U Q B (C.N / (norm C.d * P.2)))
    (mul_nonneg hK0 (U_nonneg _ _)) (mul_nonneg hK0 (U_nonneg _ _))
    (fun f hf z => hOp P.1 (by simp) f hf V₁ hV₁ z)
    (fun f hf z => hOp P.2 (by simp) f hf V₂ hV₂ z)
    (fun u => C.lam (C.d * u)) (fun u => C.lam (C.d * u))
  change coprimeMass C B unit P V₁ V₂ ^ 2 ≤ _ at hh
  have hsq : coprimeMass C B unit P V₁ V₂ ^ 2 ≤
      (2 * H * P.1) * (2 * H * P.2) *
        (K * ErrorRectangles.U Q B (C.N / (norm C.d * P.1))) *
        (K * ErrorRectangles.U Q B (C.N / (norm C.d * P.2))) *
        incidenceEnergy C P.1 * incidenceEnergy C P.2 := by
    apply hh.trans
    change _ * E P.1 V₁ * E P.2 V₂ ≤ _
    have hu₁ := U_nonneg (Q := Q) B (C.N / (norm C.d * P.1))
    have hu₂ := U_nonneg (Q := Q) B (C.N / (norm C.d * P.2))
    exact mul_le_mul
      (mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul (hcard _ hP₁) (hcard _ hP₂) (Nat.cast_nonneg _) (by positivity))
            (mul_nonneg hK0 hu₁)) (mul_nonneg hK0 hu₂))
        (hE _ _ hV₁) (hE0 _ _) (by positivity))
      (hE _ _ hV₂) (hE0 _ _) (by positivity)
  apply Real.le_sqrt_of_sq_le at hsq
  calc
    _ ≤ _ := hsq
    _ = _ := by
      rw [show (2 * H * P.1) * (2 * H * P.2) *
        (K * ErrorRectangles.U Q B (C.N / (norm C.d * P.1))) *
        (K * ErrorRectangles.U Q B (C.N / (norm C.d * P.2))) *
        incidenceEnergy C P.1 * incidenceEnergy C P.2 =
        (2 * H * K)^2 * (P.1 * P.2) *
        (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
          ErrorRectangles.U Q B (C.N / (norm C.d * P.2))) *
        (incidenceEnergy C P.1 * incidenceEnergy C P.2) by ring]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private lemma rectangle_bound_from_operators (C : Context Q) (B : ℝ) (unit : Bool)
    (hunit : unit = true → B = 1) (hB : 1 ≤ B) (P : ℝ × ℝ)
    (hP : P ∈ ErrorRectangles.rectangles C)
    (H K : ℝ) (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hcard : ∀ X : ℝ, 1 ≤ X → ((divisorBin (F := F) X).card : ℝ) ≤ 2 * H * X)
    (hOp : ∀ P₀ ∈ ({P.1, P.2} : Finset ℝ), ∀ f ∈ divisorBin (F := F) P₀,
      ∀ V : Finset (Ideal (𝓞 F)), V ⊆ C.columns → ∀ z : Ideal (𝓞 F) → ℂ,
        (∑ a ∈ C.originalRows B unit, ‖∑ u ∈ V,
          if f ∣ u then z u * (Q.χ u) a else 0‖ ^ 2) ≤
          (K * ErrorRectangles.U Q B (C.N / (norm C.d * P₀))) * ∑ u ∈ V, ‖z u‖ ^ 2) :
    rectangleMass C B unit P / (P.1 * P.2) ≤
      4 * H * K * ErrorRectangles.largeScore C B P *
        Real.sqrt (incidenceEnergy C P.1 * incidenceEnergy C P.2) := by
  obtain ⟨hp₁, hp₂, -⟩ := ErrorRectangles.rectangle_endpoints C P hP
  have hb₁ := coprimeMass_bound C B unit P hp₁ hp₂ H K hH hK hcard hOp
    (C.columns.filter (fun u => u ≠ ⊤)) C.columns (Finset.filter_subset _ _) (Finset.Subset.refl _)
  have hb₂ := coprimeMass_bound C B unit P hp₁ hp₂ H K hH hK hcard hOp
    (C.columns.filter (fun u => u = ⊤)) (C.columns.filter (fun u => u ≠ ⊤))
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum := (rectangleMass_le C B unit hunit hB P).trans (add_le_add hb₁ hb₂)
  have hp0 : 0 < P.1 * P.2 := mul_pos (by linarith) (by linarith)
  have hs0 := Real.sqrt_pos.mpr hp0
  have hs2 := Real.sq_sqrt hp0.le
  apply (div_le_iff₀ hp0).mpr
  have he : 4 * H * K * ErrorRectangles.largeScore C B P *
        Real.sqrt (incidenceEnergy C P.1 * incidenceEnergy C P.2) * (P.1 * P.2) =
      2 * (2 * H * K * Real.sqrt (P.1 * P.2) *
        Real.sqrt (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
          ErrorRectangles.U Q B (C.N / (norm C.d * P.2))) *
        Real.sqrt (incidenceEnergy C P.1 * incidenceEnergy C P.2)) := by
    unfold ErrorRectangles.largeScore
    conv_lhs => rw [← hs2, Real.sqrt_sq (Real.sqrt_nonneg _)]
    field_simp
    <;> ring
  rw [he]
  linarith

theorem actual_prefix_rectangle_estimate_of_operators
    (D : Sieve.AllIndexNormalizedFamilyData Q)
    (hhelper : ∀ core : D.bad = c, ∃ K : ℝ, 1 ≤ K ∧
      ∀ C : Context Q, C.D = D → ∀ B P : ℝ, 1 ≤ C.N → 1 ≤ B → 1 ≤ P →
      ∀ f : Ideal (𝓞 F), f ≠ ⊥ → P ≤ norm f →
      ∀ R V : Finset (Ideal (𝓞 F)), R ⊆ Sieve.idealAdmissibleFinset F c (2 * B) →
        V ⊆ C.columns → ∀ z : Ideal (𝓞 F) → ℂ,
        (∑ a ∈ R, ‖∑ u ∈ V, if f ∣ u then z u * (Q.χ u) a else 0‖ ^ 2) ≤
          K * ErrorRectangles.U Q B (C.N / (norm C.d * P)) * ∑ u ∈ V, ‖z u‖ ^ 2) :
      ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
        ∀ C : Context Q, C.D = D →
        ∀ (B : ℝ) (unit : Bool), (unit = true → B = 1) →
          1 ≤ C.M → 1 ≤ C.N → 1 ≤ B → B ≤ C.K → C.K ≤ C.M →
          1 ≤ norm C.d → norm C.d ≤ 2 * C.N →
        ∀ P ∈ ErrorRectangles.rectangles C,
          rectangleMass C B unit P / (P.1 * P.2) ≤
            A * Real.rpow (C.M * C.N * norm C.d) η *
              ErrorRectangles.largeScore C B P *
                Real.sqrt (incidenceEnergy C P.1 * incidenceEnergy C P.2) := by
  intro η hη
  by_cases hcore : D.bad = c
  · obtain ⟨K, hK, hOp⟩ := hhelper hcore
    obtain ⟨H, hH, _, hcount⟩ := exists_ideal_count_bound_finset F
    have hcard : ∀ X : ℝ, 1 ≤ X → ((divisorBin (F := F) X).card : ℝ) ≤ 2 * H * X := by
      intro X hX
      have hh := hcount (2 * X) (by linarith) (divisorBin (F := F) X)
        (fun f hf => (mem_boundedNormIdeals.mp (Finset.mem_filter.mp hf).1))
      linarith
    refine ⟨4 * H * K, by positivity, ?_⟩
    intro C hCD B unit hunit hM hN hB hBK hKM hn hnN P hP
    obtain ⟨hp₁, hp₂, -⟩ := ErrorRectangles.rectangle_endpoints C P hP
    have hop : ∀ P₀ ∈ ({P.1, P.2} : Finset ℝ), ∀ f ∈ divisorBin (F := F) P₀,
      ∀ V : Finset (Ideal (𝓞 F)), V ⊆ C.columns → ∀ z : Ideal (𝓞 F) → ℂ,
        (∑ a ∈ C.originalRows B unit, ‖∑ u ∈ V,
          if f ∣ u then z u * (Q.χ u) a else 0‖ ^ 2) ≤
          (K * ErrorRectangles.U Q B (C.N / (norm C.d * P₀))) * ∑ u ∈ V, ‖z u‖ ^ 2 := by
      intro P₀ hP₀ f hf V hV z
      have hp₀ : 1 ≤ P₀ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hP₀
        rcases hP₀ with rfl | rfl <;> assumption
      obtain ⟨hf0, hlow, -⟩ := (Finset.mem_filter.mp hf).2
      have hlow' : P₀ ≤ norm f := by
        split_ifs at hlow with h
        · simpa [h] using hlow
        · exact hlow.le
      exact hOp C hCD B P₀ hN hB hp₀ f hf0 hlow' (C.originalRows B unit) V
        (fun a ha => (row_data C B unit hunit hB ha).1) hV z
    have hb := rectangle_bound_from_operators C B unit hunit hB P hP H K hH hK hcard hop
    have hpow : 1 ≤ Real.rpow (C.M * C.N * norm C.d) η :=
      Real.one_le_rpow (by nlinarith [mul_le_mul hM hN zero_le_one (by linarith : 0 ≤ C.M)]) hη.le
    apply hb.trans
    have hscore : 0 ≤ ErrorRectangles.largeScore C B P := by
      unfold ErrorRectangles.largeScore; positivity
    have hge := Real.sqrt_nonneg (incidenceEnergy C P.1 * incidenceEnergy C P.2)
    have hHK : 0 ≤ 4 * H * K := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (mul_nonneg hHK hscore) hge)]
  · refine ⟨1, zero_lt_one, ?_⟩
    intro C hCD
    exact False.elim (hcore (hCD ▸ C.core))

theorem actual_prefix_rectangle_estimate
    (D : Sieve.AllIndexNormalizedFamilyData Q) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
      ∀ C : Context Q, C.D = D →
      ∀ (B : ℝ) (unit : Bool), (unit = true → B = 1) →
        1 ≤ C.M → 1 ≤ C.N → 1 ≤ B → B ≤ C.K → C.K ≤ C.M →
        1 ≤ norm C.d → norm C.d ≤ 2 * C.N →
      ∀ P ∈ ErrorRectangles.rectangles C,
        rectangleMass C B unit P / (P.1 * P.2) ≤
          A * Real.rpow (C.M * C.N * norm C.d) η *
            ErrorRectangles.largeScore C B P *
              Real.sqrt (incidenceEnergy C P.1 * incidenceEnergy C P.2) := by
  apply actual_prefix_rectangle_estimate_of_operators D
  intro core
  obtain ⟨K, hK, hop⟩ := DivisiblePrefix.realized_divisible_column_U D core
  refine ⟨K, hK, ?_⟩
  intro C hCD B P hN hB hP f hf0 hPf R V hR hV z
  by_cases hfV : ∃ u ∈ V, f ∣ u
  · obtain ⟨u, hu, hfu⟩ := hfV
    obtain ⟨_, hus, huc, _⟩ := col_data C (hV hu)
    have hfsf := hus.squarefree_of_dvd hfu
    have hfc : f ⊔ c = ⊤ := top_unique
      (huc.symm.trans_le (sup_le_sup_right (Ideal.dvd_iff_le.mp hfu) c))
    have hb := hop C hCD hN B P hB hP f hf0 hfsf hfc hPf R V hR hV
      (fun _ => 1) (fun _ => 1) z (by simp) (by simp)
    simp only [one_mul, mul_one] at hb
    apply hb.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) (U_nonneg _ _))
    apply Finset.sum_le_sum
    intro u hu
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  · have hz : (∑ a ∈ R, ‖∑ u ∈ V,
        if f ∣ u then z u * (Q.χ u) a else 0‖ ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have hs : (∑ u ∈ V, if f ∣ u then z u * (Q.χ u) a else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        exact if_neg (fun hd => hfV ⟨u, hu, hd⟩)
      simp [hs]
    rw [hz]
    exact mul_nonneg (mul_nonneg (by linarith) (U_nonneg _ _)) (by positivity)

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDirect

end

end

section

noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDirect

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

private lemma primeSupportCost_le_divisorCount {F : Type} [Field F] [NumberField F]
    (u : Ideal (𝓞 F)) (hu : u ≠ ⊥) :
    (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors u).toFinset.card ≤ (DedekindZetaZeroFree.LargeSieve.idealDivisorCount u : ℝ) := by
  classical
  set m := UniqueFactorizationMonoid.normalizedFactors u with hm
  set S := m.toFinset with hS
  have hmem : ∀ p : Ideal (𝓞 F), p ∈ S ↔ p ∈ m := fun p => Multiset.mem_toFinset
  have hprime : ∀ p ∈ S, Irreducible p := fun p hp =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor p ((hmem p).mp hp)
  have hnorm : ∀ p ∈ S, normalize p = p := fun p hp =>
    UniqueFactorizationMonoid.normalize_normalized_factor p ((hmem p).mp hp)
  have key : ∀ s : Finset (Ideal (𝓞 F)), s ⊆ S →
      UniqueFactorizationMonoid.normalizedFactors (∏ p ∈ s, p) = s.val := by
    intro s hs
    have hirr : ∀ p ∈ s.val, Irreducible p := by
      intro p hp
      exact hprime p (hs (by simpa using hp))
    have h1 := UniqueFactorizationMonoid.normalizedFactors_prod_eq s.val hirr
    have hprod : (∏ p ∈ s, p) = s.val.prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
    rw [hprod, h1]
    rw [Multiset.map_congr rfl (fun p hp => hnorm p (hs (by simpa using hp))),
      Multiset.map_id']
  have hinj : Set.InjOn (fun s : Finset (Ideal (𝓞 F)) => ∏ p ∈ s, p)
      (↑S.powerset : Set (Finset (Ideal (𝓞 F)))) := by
    intro s hs t ht hst
    have hssub : s ⊆ S := Finset.mem_powerset.mp hs
    have htsub : t ⊆ S := Finset.mem_powerset.mp ht
    have hsval : UniqueFactorizationMonoid.normalizedFactors (∏ p ∈ s, p) = s.val :=
      key s hssub
    have htval : UniqueFactorizationMonoid.normalizedFactors (∏ p ∈ t, p) = t.val :=
      key t htsub
    have hst' : (∏ p ∈ s, p) = (∏ p ∈ t, p) := hst
    rw [hst'] at hsval
    exact Finset.val_inj.mp (hsval.symm.trans htval)
  have hmaps : Set.MapsTo (fun s : Finset (Ideal (𝓞 F)) => ∏ p ∈ s, p)
      (↑S.powerset : Set (Finset (Ideal (𝓞 F))))
      (↑(DedekindZetaZeroFree.LargeSieve.idealDivisors u) : Set (Ideal (𝓞 F))) := by
    intro s hs
    change (∏ p ∈ s, p) ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors u
    rw [DedekindZetaZeroFree.LargeSieve.mem_idealDivisors hu]
    have hssub : s ⊆ S := Finset.mem_powerset.mp hs
    have hle : s.val ≤ m := by
      rw [Multiset.le_iff_subset s.nodup]
      intro p hp
      exact (hmem p).mp (hssub (by simpa using hp))
    have hprod : (∏ p ∈ s, p) = s.val.prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
    rw [hprod, ← Ideal.prod_normalizedFactors_eq_self hu]
    exact Multiset.prod_dvd_prod_of_le hle
  have hcard : S.powerset.card ≤ (DedekindZetaZeroFree.LargeSieve.idealDivisors u).card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  have hcost : (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors u).toFinset.card = (2 : ℝ) ^ S.card := by
    rw [hS, ← hm]
  rw [hcost]
  have hpc : ((S.powerset.card : ℕ) : ℝ) = (2 : ℝ) ^ S.card := by
    rw [Finset.card_powerset]
    push_cast
    ring
  rw [← hpc]
  exact_mod_cast hcard

private lemma column_energy_le (C : Context Q) :
    (∑ u ∈ C.columns, ‖C.lam (C.d * u)‖ ^ 2) ≤ Sieve.energy F c C.N C.lam := by
  apply Finset.sum_le_sum_of_injOn (fun u => C.d * u)
  · intro u _ v _ huv
    exact mul_left_cancel₀ C.hd0 huv
  · intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_filter.mp hu).2.1
  · intro u hu
    exact le_rfl
  · intro b _ _
    exact sq_nonneg _

private lemma incidence_energy_le (η A : ℝ) (hη : 0 < η) (hA : 1 ≤ A)
    (hcount : ∀ u : Ideal (𝓞 F), (idealDivisorCount u : ℝ) ≤ A * norm u ^ η)
    (C : Context Q) (hN : 1 ≤ C.N) (hn : 1 ≤ norm C.d) (P : ℝ) :
    incidenceEnergy C P ≤ (A * (2 * C.N) ^ η) ^ 2 * Sieve.energy F c C.N C.lam := by
  let L := A * (2 * C.N) ^ η
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hu0 : ∀ u ∈ C.columns, u ≠ ⊥ := by
    intro u hu
    exact ((Sieve.mem_idealAdmissibleFinset _ _ _ _).mp (Finset.mem_filter.mp hu).1).1.ne_zero
  have hcnt : ∀ u ∈ C.columns, (idealDivisorCount u : ℝ) ≤ L := by
    intro u hu
    have huN := ((Sieve.mem_idealAdmissibleFinset _ _ _ _).mp (Finset.mem_filter.mp hu).1).2.2
    have hn0 : 0 < norm C.d := by linarith
    have hnorm : norm u ≤ 2 * C.N := by
      have hh := (le_div_iff₀ hn0).mp huN
      change norm u * norm C.d ≤ 2 * C.N at hh
      have hu_non : 0 ≤ norm u := Nat.cast_nonneg _
      nlinarith
    exact (hcount u).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hnorm hη.le) (by linarith))
  have hcard : ∀ u ∈ C.columns,
      (((divisorBin (F := F) P).filter (fun f => f ∣ u)).card : ℝ) ≤ L := by
    intro u hu
    have hc : ((divisorBin (F := F) P).filter (fun f => f ∣ u)).card ≤ (idealDivisors u).card := by
      apply Finset.card_le_card
      intro f hf
      exact (mem_idealDivisors (hu0 u hu)).mpr (Finset.mem_filter.mp hf).2
    exact (by exact_mod_cast hc : _ ≤ (idealDivisorCount u : ℝ)).trans (hcnt u hu)
  unfold incidenceEnergy
  calc
    _ ≤ ∑ u ∈ C.columns, L ^ 2 * ‖C.lam (C.d * u)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro u hu
      have hs := (primeSupportCost_le_divisorCount u (hu0 u hu)).trans (hcnt u hu)
      have hc := hcard u hu
      nlinarith [mul_le_mul hc hs (by positivity : 0 ≤ (2 : ℝ) ^
        (UniqueFactorizationMonoid.normalizedFactors u).toFinset.card) hL,
        sq_nonneg ‖C.lam (C.d * u)‖]
    _ = L ^ 2 * ∑ u ∈ C.columns, ‖C.lam (C.d * u)‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (column_energy_le C) (sq_nonneg _)

theorem incidence_energy_epsilon (η : ℝ) (hη : 0 < η) :
    ∃ I : ℝ, 1 ≤ I ∧ ∀ C : Context Q,
      1 ≤ C.M → 1 ≤ C.N → 1 ≤ norm C.d →
      ∀ P₁ P₂ : ℝ,
        Real.sqrt (incidenceEnergy C P₁ * incidenceEnergy C P₂) ≤
          I * Real.rpow (C.M * C.N * norm C.d) η *
            Sieve.energy F c C.N C.lam := by
  obtain ⟨A, hA, hcount⟩ := ideal_divisor_count_le_rpow F (η / 2) (by linarith)
  let I := (A * (2 : ℝ) ^ (η / 2)) ^ 2
  have hI : 1 ≤ I := by
    apply one_le_pow₀
    exact one_le_mul_of_one_le_of_one_le hA
      (Real.one_le_rpow (by norm_num) (by linarith))
  refine ⟨I, hI, ?_⟩
  intro C hM hN hn P₁ P₂
  let T := C.M * C.N * norm C.d
  let E := Sieve.energy F c C.N C.lam
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hNle : C.N ≤ T := by
    dsimp [T]
    exact (le_mul_of_one_le_left (by linarith) hM).trans
      (le_mul_of_one_le_right (by positivity) hn)
  have hbound : ∀ P : ℝ, incidenceEnergy C P ≤ I * T ^ η * E := by
    intro P
    have hh := incidence_energy_le (η / 2) A (by linarith) hA hcount C hN hn P
    have hp : (2 * C.N) ^ (η / 2) ≤ (2 : ℝ) ^ (η / 2) * T ^ (η / 2) := by
      rw [Real.mul_rpow (by norm_num) (by linarith)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) hNle (by linarith)) (by positivity)
    calc
      _ ≤ _ := hh
      _ ≤ (A * ((2 : ℝ) ^ (η / 2) * T ^ (η / 2))) ^ 2 * E := by
        apply mul_le_mul_of_nonneg_right _ hE
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hp (by linarith)) 2
      _ = I * (T ^ (η / 2)) ^ 2 * E := by dsimp [I]; ring
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hT0]; congr 2; ring
  have hnonneg : ∀ P : ℝ, 0 ≤ incidenceEnergy C P := by
    intro P
    unfold incidenceEnergy
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  change Real.sqrt (incidenceEnergy C P₁ * incidenceEnergy C P₂) ≤ I * T ^ η * E
  have hB : 0 ≤ I * T ^ η * E :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hT0 η)) hE
  apply Real.sqrt_le_iff.mpr
  refine ⟨hB, ?_⟩
  rw [pow_two]
  exact mul_le_mul (hbound P₁) (hbound P₂) (hnonneg P₂) hB

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDirect

end

end

section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/

noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

theorem bilinear_error_large_direct
    (D : Sieve.AllIndexNormalizedFamilyData Q) (W : ℝ → ℝ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
      ∀ C : Context Q, C.D = D → C.W = W → C.δ = δ →
      ∀ (B : ℝ) (unit : Bool), (unit = true → B = 1) →
        1 ≤ C.M → 1 ≤ C.N → 1 ≤ B → B ≤ C.K → C.K ≤ C.M →
        1 ≤ norm C.d → norm C.d ≤ 2 * C.N →
        ‖E4 C B unit‖ ≤ A * Real.rpow (C.M * C.N * norm C.d) ε *
          Real.sqrt (C.M / B) * ErrorRectangles.directEnvelope C B *
          Sieve.energy F c C.N C.lam := by
  intro ε hε
  let η := ε / 3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨A₀, hA₀, hrect⟩ :=
    LargeDirect.actual_prefix_rectangle_estimate D η hη
  obtain ⟨I, hI, hinc⟩ :=
    LargeDirect.incidence_energy_epsilon (Q := Q) η hη
  obtain ⟨J, hJ, hfixed⟩ := LargeDirect.fixed_cost_epsilon D W η hη
  refine ⟨A₀ * I * J, by positivity, ?_⟩
  intro C hCD hCW hCδ B unit hunit hM hN hB hBK hKM hn hnN
  have hδC : 0 < C.δ := by simpa [hCδ] using hδ
  have hX : 0 < C.M * C.N * norm C.d := by
    have hM0 : 0 < C.M := by linarith
    have hN0 : 0 < C.N := by linarith
    have hn0 : 0 < norm C.d := by linarith
    positivity
  let X := C.M * C.N * norm C.d
  change 0 < X at hX
  have hp : 0 ≤ Real.rpow X η := Real.rpow_nonneg hX.le _
  have hI0 : 0 ≤ I := le_trans zero_le_one hI
  let T := ErrorRectangles.directRectangles C B
  let E := Sieve.energy F c C.N C.lam
  let V := ErrorRectangles.directEnvelope C B
  have hE : 0 ≤ E := by
    dsimp [E, Sieve.energy]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsupbdd : BddAbove ({0} ∪ {x : ℝ | ∃ P ∈ T,
      x = ErrorRectangles.largeScore C B P}) := by
    have hf : ({x : ℝ | ∃ P ∈ T,
        x = ErrorRectangles.largeScore C B P} : Set ℝ) =
        ErrorRectangles.largeScore C B '' (T : Set (ℝ × ℝ)) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨P, hP, rfl⟩
        exact ⟨P, hP, rfl⟩
      · rintro ⟨P, hP, rfl⟩
        exact ⟨P, hP, rfl⟩
    rw [hf]
    exact ((Set.finite_singleton 0).union (T.finite_toSet.image _)).bddAbove
  have hV : 0 ≤ V := by
    exact le_csSup hsupbdd (Or.inl rfl)
  have hscore : ∀ P ∈ T, ErrorRectangles.largeScore C B P ≤ V := by
    intro P hP
    exact le_csSup hsupbdd (Or.inr ⟨P, hP, rfl⟩)
  have hterm : ∀ P ∈ T,
      LargeDirect.rectangleMass C B unit P / (P.1 * P.2) ≤
        A₀ * Real.rpow X η * V * (I * Real.rpow X η * E) := by
    intro P hP
    have hh := hrect C hCD B unit hunit hM hN hB hBK hKM hn hnN P
      (Finset.mem_filter.mp hP).1
    have hi := hinc C hM hN hn P.1 P.2
    have hs : 0 ≤ ErrorRectangles.largeScore C B P := by
      unfold ErrorRectangles.largeScore
      positivity
    calc
      _ ≤ A₀ * Real.rpow X η * ErrorRectangles.largeScore C B P *
            Real.sqrt (LargeDirect.incidenceEnergy C P.1 *
              LargeDirect.incidenceEnergy C P.2) := hh
      _ ≤ A₀ * Real.rpow X η * V * (I * Real.rpow X η * E) := by
        gcongr
        exact hscore P hP
  have hsum : (∑ P ∈ T,
      LargeDirect.rectangleMass C B unit P / (P.1 * P.2)) ≤
        (T.card : ℝ) * (A₀ * Real.rpow X η * V * (I * Real.rpow X η * E)) := by
    calc
      _ ≤ ∑ _P ∈ T, A₀ * Real.rpow X η * V * (I * Real.rpow X η * E) :=
        Finset.sum_le_sum hterm
      _ = _ := by simp
  have hr : 0 ≤ LargeDirect.residueMagnitude C := norm_nonneg _
  have hf : 0 ≤ LargeDirect.fixedDivisorMass C := by
    unfold LargeDirect.fixedDivisorMass
    apply Finset.sum_nonneg
    intro f _
    unfold norm
    positivity
  have hcost := hfixed C hCD hCW hM hN hn B
  have hpows : Real.rpow X η * Real.rpow X η * Real.rpow X η =
      Real.rpow X ε := by
    change X ^ η * X ^ η * X ^ η = X ^ ε
    rw [← Real.rpow_add hX, ← Real.rpow_add hX]
    congr 1
    dsimp [η]
    ring
  calc
    ‖E4 C B unit‖ ≤ Real.sqrt (C.M / B) *
        (LargeDirect.residueMagnitude C * LargeDirect.fixedDivisorMass C *
          ∑ P ∈ T, LargeDirect.rectangleMass C B unit P / (P.1 * P.2)) :=
      LargeDirect.large_divisor_expansion C B unit hunit hM hN hδC hB hBK hKM hn hnN
    _ ≤ Real.sqrt (C.M / B) *
        (LargeDirect.residueMagnitude C * LargeDirect.fixedDivisorMass C *
          ((T.card : ℝ) * (A₀ * Real.rpow X η * V * (I * Real.rpow X η * E)))) := by
      gcongr
    _ = (LargeDirect.residueMagnitude C * LargeDirect.fixedDivisorMass C *
          (T.card : ℝ)) *
        (Real.sqrt (C.M / B) * A₀ * Real.rpow X η * V * (I * Real.rpow X η * E)) := by ring
    _ ≤ (J * Real.rpow X η) *
        (Real.sqrt (C.M / B) * A₀ * Real.rpow X η * V * (I * Real.rpow X η * E)) := by
      apply mul_le_mul_of_nonneg_right hcost
      positivity
    _ = (A₀ * I * J) * Real.rpow (C.M * C.N * norm C.d) ε *
        Real.sqrt (C.M / B) * ErrorRectangles.directEnvelope C B *
          Sieve.energy F c C.N C.lam := by
      change _ = (A₀ * I * J) * Real.rpow X ε * Real.sqrt (C.M / B) * V * E
      rw [← hpows]
      ring

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

end

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.SectorGcdEnergyDecomposition
section






/-
https://github.com/openai/math
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/OAI/NumberTheory/DirichletL/QuadraticSieve/GcdReduction.lean.
-/

namespace DedekindZetaZeroFree.LargeSieve.Vendor.GcdReduction

noncomputable section
open scoped Classical BigOperators

def gcdBlock {R L G D : Type*} [Fintype R] [Fintype L]
    (w : R → NNReal) (A : R → L → ℂ) (sector : L → G)
    (gcdLabel : L → L → D) (x : L → ℂ) (g : G) (d : D) : ℂ :=
  ∑ r, ∑ l, ∑ k, if sector l = g ∧ sector k = g ∧ gcdLabel l k = d then
    (w r : ℂ) * (A r l * x l) * star (A r k * x k) else 0

private lemma ofReal_normSq_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.ofReal_pow, Complex.star_def, ← Complex.mul_conj']

private lemma ofReal_mul_normSq_eq (w : NNReal) (z : ℂ) :
    (((w : ℝ) * ‖z‖ ^ 2 : ℝ) : ℂ) = (w : ℂ) * (z * star z) := by
  rw [Complex.ofReal_mul, ofReal_normSq_eq]

private lemma ofReal_sum_eq {R : Type*} [Fintype R] (X : R → ℝ) :
    ((∑ r, X r : ℝ) : ℂ) = ∑ r, (X r : ℂ) := by
  rw [Complex.ofReal_sum]

private lemma sum_mul_star_sum {L : Type*} [Fintype L] (f : L → ℂ) :
    (∑ l, f l) * star (∑ l, f l) = ∑ l, ∑ k, f l * star (f k) := by
  rw [star_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => Finset.mul_sum ..

private lemma ite_mul_star_ite (a b : ℂ) (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then a else 0) * star (if Q then b else 0) =
      if P ∧ Q then a * star b else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma sector_sum_eq {R L G : Type*} [Fintype L]
    (A : R → L → ℂ) (sector : L → G) (x : L → ℂ) (g : G) (r : R) :
    (∑ l, ∑ k,
        (if sector l = g then A r l * x l else 0) *
          star (if sector k = g then A r k * x k else 0)) =
      ∑ l, ∑ k,
        (if sector l = g ∧ sector k = g then
          (A r l * x l) * star (A r k * x k) else 0) := by
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  exact ite_mul_star_ite (A r l * x l) (A r k * x k) (sector l = g) (sector k = g)

private lemma sum_pool_ite {D : Type*} (pool : Finset D) (d0 : D)
    (hd : d0 ∈ pool) (P : Prop) [Decidable P] (Y : ℂ) :
    (∑ d ∈ pool, if P ∧ d0 = d then Y else 0) = if P then Y else 0 := by
  classical
  by_cases hP : P
  · rw [if_pos hP]
    refine (Finset.sum_eq_single_of_mem d0 hd ?_).trans ?_
    · intro d _ hne
      rw [if_neg (show ¬(P ∧ d0 = d) from fun hc => hne hc.2.symm)]
    · simp [hP]
  · rw [if_neg hP]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [if_neg (show ¬(P ∧ d0 = d) from fun hc => hP hc.1)]

private lemma sum_pool_sum_swap {L D : Type*} [Fintype L] (pool : Finset D)
    (F : L → L → D → ℂ) :
    (∑ d ∈ pool, ∑ l, ∑ k, F l k d) = ∑ l, ∑ k, ∑ d ∈ pool, F l k d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]

private lemma gcdBlock_eq {R L G D : Type*} [Fintype R] [Fintype L]
    (w : R → NNReal) (A : R → L → ℂ) (sector : L → G)
    (gcdLabel : L → L → D) (x : L → ℂ) (g : G) (d : D) :
    gcdBlock w A sector gcdLabel x g d =
      ∑ r, (w r : ℂ) * ∑ l, ∑ k,
        (if (sector l = g ∧ sector k = g) ∧ gcdLabel l k = d
          then (A r l * x l) * star (A r k * x k) else 0) := by
  simp only [gcdBlock]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : (sector l = g ∧ sector k = g) ∧ gcdLabel l k = d
  · rw [if_pos h]
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [if_pos (show sector l = g ∧ sector k = g ∧ gcdLabel l k = d from ⟨h1, h2, h3⟩)]
    ring
  · rw [if_neg h, mul_zero]
    rw [if_neg (show ¬(sector l = g ∧ sector k = g ∧ gcdLabel l k = d) from
      fun hc => h ⟨⟨hc.1, hc.2.1⟩, hc.2.2⟩)]

private lemma sum_sector_eq_sum {L G : Type*} [Fintype L] [Fintype G]
    (f : L → ℂ) (sector : L → G) :
    (∑ g, ∑ l, if sector l = g then f l else 0) = ∑ l, f l := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_ite_eq]
  simp

private lemma sum_mul_sum_swap {R G : Type*} [Fintype R] [Fintype G]
    (u : R → ℝ) (c : ℝ) (f : R → G → ℝ) :
    (∑ r, u r * (c * ∑ g, f r g)) = c * ∑ g, ∑ r, u r * f r g := by
  have h1 : (∑ r, u r * (c * ∑ g, f r g)) = ∑ r, ∑ g, u r * (c * f r g) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have h2 : (∑ r, ∑ g, u r * (c * f r g)) = ∑ g, ∑ r, u r * (c * f r g) :=
    Finset.sum_comm
  have h3 : (∑ g, ∑ r, u r * (c * f r g)) = ∑ g, ∑ r, c * (u r * f r g) := by
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun r _ => ?_
    ring
  have h4 : (∑ g, ∑ r, c * (u r * f r g)) = c * ∑ g, ∑ r, u r * f r g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
  rw [h1, h2, h3, h4]

private lemma row_bound {R L G : Type*} [Fintype L] [Fintype G]
    (A : R → L → ℂ) (sector : L → G) (x : L → ℂ) (r : R) :
    ‖∑ l, A r l * x l‖ ^ 2 ≤
      (Fintype.card G : ℝ) *
        ∑ g, ‖∑ l, if sector l = g then A r l * x l else 0‖ ^ 2 := by
  have hdecomp : (∑ l, A r l * x l) =
      ∑ g, ∑ l, if sector l = g then A r l * x l else 0 :=
    (sum_sector_eq_sum (fun l => A r l * x l) sector).symm
  rw [hdecomp]
  calc ‖∑ g, ∑ l, if sector l = g then A r l * x l else 0‖ ^ 2
      ≤ (∑ g, ‖∑ l, if sector l = g then A r l * x l else 0‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (Fintype.card G : ℝ) *
          ∑ g, ‖∑ l, if sector l = g then A r l * x l else 0‖ ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun g => ‖∑ l, if sector l = g then A r l * x l else 0‖)
        simpa using this

theorem sector_weighted_energy_bound
    {R L G : Type*} [Fintype R] [Fintype L] [Fintype G]
    (w : R → NNReal) (A : R → L → ℂ) (sector : L → G) (x : L → ℂ) :
    (∑ r, (w r : ℝ) * ‖∑ l, A r l * x l‖ ^ 2) ≤
      (Fintype.card G : ℝ) *
        ∑ g, ∑ r, (w r : ℝ) *
          ‖∑ l, if sector l = g then A r l * x l else 0‖ ^ 2 := by
  calc ∑ r, (w r : ℝ) * ‖∑ l, A r l * x l‖ ^ 2
      ≤ ∑ r, (w r : ℝ) *
          ((Fintype.card G : ℝ) *
            ∑ g, ‖∑ l, if sector l = g then A r l * x l else 0‖ ^ 2) :=
        Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (row_bound A sector x r) (by positivity)
    _ = (Fintype.card G : ℝ) *
          ∑ g, ∑ r, (w r : ℝ) *
            ‖∑ l, if sector l = g then A r l * x l else 0‖ ^ 2 :=
        sum_mul_sum_swap (fun r => (w r : ℝ)) (Fintype.card G : ℝ)
          (fun r g => ‖∑ l, if sector l = g then A r l * x l else 0‖ ^ 2)

theorem weighted_energy_eq_gcd_blocks
    {R L G D : Type*} [Fintype R] [Fintype L]
    (w : R → NNReal) (A : R → L → ℂ) (sector : L → G)
    (gcdLabel : L → L → D) (x : L → ℂ) (g : G)
    (pool : Finset D) (hpool : ∀ l k, gcdLabel l k ∈ pool) :
    ((∑ r, (w r : ℝ) * ‖∑ l, if sector l = g then A r l * x l else 0‖ ^ 2 : ℝ) : ℂ) =
      ∑ d ∈ pool, gcdBlock w A sector gcdLabel x g d := by
  have hL : ((∑ r, (w r : ℝ) * ‖∑ l, if sector l = g then A r l * x l else 0‖ ^ 2 : ℝ) : ℂ)
      = ∑ r, (w r : ℂ) * ∑ l, ∑ k,
          (if sector l = g ∧ sector k = g then
            (A r l * x l) * star (A r k * x k) else 0) := by
    rw [ofReal_sum_eq]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ofReal_mul_normSq_eq]
    congr 1
    rw [sum_mul_star_sum]
    exact sector_sum_eq A sector x g r
  have hR : (∑ d ∈ pool, gcdBlock w A sector gcdLabel x g d)
      = ∑ r, (w r : ℂ) * ∑ l, ∑ k,
          (if sector l = g ∧ sector k = g then
            (A r l * x l) * star (A r k * x k) else 0) := by
    simp only [gcdBlock_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [sum_pool_sum_swap]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    exact sum_pool_ite pool (gcdLabel l k) (hpool l k) (sector l = g ∧ sector k = g)
      ((A r l * x l) * star (A r k * x k))
  rw [hL, hR]

private lemma sum_weight_normSq_le {R L G D : Type*} [Fintype R] [Fintype L]
    (w : R → NNReal) (A : R → L → ℂ) (sector : L → G)
    (gcdLabel : L → L → D) (x : L → ℂ) (g : G)
    (pool : Finset D) (hpool : ∀ l k, gcdLabel l k ∈ pool) :
    (∑ r, (w r : ℝ) * ‖∑ l, if sector l = g then A r l * x l else 0‖ ^ 2) ≤
      ∑ d ∈ pool, ‖gcdBlock w A sector gcdLabel x g d‖ := by
  have h := weighted_energy_eq_gcd_blocks w A sector gcdLabel x g pool hpool
  calc (∑ r, (w r : ℝ) * ‖∑ l, if sector l = g then A r l * x l else 0‖ ^ 2)
      = (((∑ r, (w r : ℝ) * ‖∑ l, if sector l = g then A r l * x l else 0‖ ^ 2 : ℝ) : ℂ)).re :=
        (Complex.ofReal_re _).symm
    _ = (∑ d ∈ pool, gcdBlock w A sector gcdLabel x g d).re := by rw [h]
    _ ≤ ‖∑ d ∈ pool, gcdBlock w A sector gcdLabel x g d‖ := Complex.re_le_norm _
    _ ≤ ∑ d ∈ pool, ‖gcdBlock w A sector gcdLabel x g d‖ := norm_sum_le _ _

theorem weighted_energy_le_sector_gcd_blocks
    {R L G D : Type*} [Fintype R] [Fintype L] [Fintype G]
    (w : R → NNReal)
    (A : R → L → ℂ) (sector : L → G)
    (gcdLabel : L → L → D) (x : L → ℂ)
    (pool : Finset D) (hpool : ∀ l k, gcdLabel l k ∈ pool) :
    (∑ r, (w r : ℝ) * ‖∑ l, A r l * x l‖ ^ 2) ≤
      (Fintype.card G : ℝ) *
        ∑ g, ∑ d ∈ pool, ‖gcdBlock w A sector gcdLabel x g d‖ := by
  calc (∑ r, (w r : ℝ) * ‖∑ l, A r l * x l‖ ^ 2)
      ≤ (Fintype.card G : ℝ) *
          ∑ g, ∑ r, (w r : ℝ) *
            ‖∑ l, if sector l = g then A r l * x l else 0‖ ^ 2 :=
        sector_weighted_energy_bound w A sector x
    _ ≤ (Fintype.card G : ℝ) *
          ∑ g, ∑ d ∈ pool, ‖gcdBlock w A sector gcdLabel x g d‖ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun g _ =>
          sum_weight_normSq_le w A sector gcdLabel x g pool hpool

end
end DedekindZetaZeroFree.LargeSieve.Vendor.GcdReduction

end
