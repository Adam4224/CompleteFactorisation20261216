-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0435
public import DZ436.P0412
public import DZ436.P0397
public import DZ436.P0385
public import DZ436.P0394
public import DZ436.P0404

@[expose] public section

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.MiddleDivisorRectangles
section







section

noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.FiniteFourierRectangles
open ExplicitTerms
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

 def WC (C : Context Q) : Context Q :=
  { C with lam := fun b => weightedColumn C (Function.invFun (fun u => C.d * u) b) }
private lemma wc_lam (C : Context Q) (u : Ideal (𝓞 F)) :
    (WC C).lam (C.d*u) = weightedColumn C u := by
  dsimp [WC]
  rw [Function.leftInverse_invFun (fun a b h => mul_left_cancel₀ C.hd0 h)]
 def phase (C : Context Q) (t : ℝ) (u : Ideal (𝓞 F)) : ℂ :=
  Complex.exp (((2 * Real.pi * (t * Real.log (norm u / (C.N / norm C.d)))) : ℝ) * Complex.I)
private lemma phase_norm (C : Context Q) (t : ℝ) (u : Ideal (𝓞 F)) : ‖phase C t u‖ = 1 := by
  simp [phase, Complex.norm_exp]
private lemma phase_split (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (t s : ℝ) :
    frequencyPhase C p t s = phase C t p.1 * star (phase C (-s) p.2) := by
  simp only [frequencyPhase, phase, Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul, mul_neg, neg_neg]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
 def E (C : Context Q) (f : Ideal (𝓞 F)) : ℝ :=
  ∑ u ∈ C.columns, if f ∣ u then
    (2:ℝ)^(UniqueFactorizationMonoid.normalizedFactors u).toFinset.card * ‖weightedColumn C u‖^2 else 0
private lemma wc_energy (C : Context Q) (f : Ideal (𝓞 F)) : SupportedRows.energy (WC C) f = E C f := by
  unfold SupportedRows.energy E
  simp only [show (WC C).columns = C.columns from rfl, show (WC C).d = C.d from rfl, wc_lam]
private lemma wc_pairs (C : Context Q) : (WC C).pairs = C.pairs := by
  ext p
  simp only [Context.pairs, Finset.mem_filter]
  constructor <;> rintro ⟨hp, hv⟩ <;> exact ⟨hp, ⟨hv.hu0, hv.hv0, hv.hu, hv.hv, hv.huc, hv.hvc, hv.hdu, hv.hdv, hv.hduc, hv.hdvc, hv.huv, hv.hduv, hv.hclass, hv.hquotientClass, hv.offDiagonal⟩⟩
private lemma freq_core (C : Context Q) (φ : Ideal (𝓞 F) → Ideal (𝓞 F) → ℂ)
    (hsplit : ∀ e ∈ C.mobiusDivisors, ∀ b ∈ squarefreeBadPool c,
      ∀ p ∈ C.pairs, ∀ hp : Context.ValidPair C p, ∀ r, r ⊔ c = ⊤ →
      C.primitive p hp e * C.primitive p hp (b*r) =
        (φ p.1 (e*b) * (Q.χ p.1) r) * star (φ p.2 (e*b) * (Q.χ p.2) r))
    (e b r f g : Ideal (𝓞 F)) (he : e ∈ C.mobiusDivisors)
    (hb : b ∈ squarefreeBadPool c) (hrc : r ⊔ c = ⊤) (t s : ℝ) :
    frequencyCell C e (b*r) f g t s =
      SupportedRows.coreBlock (WC C) f g
        (fun u => weightedColumn C u * φ u (e*b) * phase C t u)
        (fun u => weightedColumn C u * φ u (e*b) * phase C (-s) u) r := by
  unfold frequencyCell Context.pairSum SupportedRows.coreBlock
  rw [wc_pairs]
  apply Finset.sum_congr rfl
  intro p hp
  have hpv := (Finset.mem_filter.mp hp).2
  rw [dif_pos hpv]
  dsimp only
  split_ifs with h
  · rw [mul_assoc (weightedColumn C p.1 * star (weightedColumn C p.2)),
      hsplit e he b hb p hp hpv r hrc, phase_split]
    simp only [star_mul]
    ring
  · rfl
private lemma cell_bound (D : Sieve.AllIndexNormalizedFamilyData Q) :
    ∃ A : ℝ, 0 < A ∧ ∀ C : Context Q, C.D = D → 1 ≤ C.N →
      ∀ B unit, 1 ≤ B → (unit = true → B = 1) →
      ∀ e ∈ C.mobiusDivisors, ∀ P₁ P₂ : ℝ, 1 ≤ P₁ → 1 ≤ P₂ →
      ∀ f g : Ideal (𝓞 F), f ≠ ⊥ → g ≠ ⊥ → P₁ ≤ norm f → P₂ ≤ norm g →
      ∀ t s : ℝ, (∑ a ∈ C.reflectedRows B unit, ‖frequencyCell C e a f g t s‖) ≤
        A * Real.sqrt (U Q B (C.N/(norm C.d*P₁)) * U Q B (C.N/(norm C.d*P₂))) *
          Real.sqrt (E C f * E C g) := by
  obtain ⟨A, hA, hbound⟩ := SupportedRows.core_divisible_pair_bound D
  refine ⟨A * (((squarefreeBadPool c).card : ℝ) + 1), by positivity, ?_⟩
  intro C hCD hN B unit hB hunit e he P₁ P₂ hP₁ hP₂ f g hf hg hPf hPg t s
  obtain ⟨φ, hφ, hsplit⟩ := LargeDual.supported_primitive_phase_core C
  have hR := SupportedRows.reflected_core_rows_subset C B unit hunit hB
  have hnorm (t : ℝ) (b : Ideal (𝓞 F)) :
      ∀ u ∈ (WC C).columns, ‖weightedColumn C u * φ u (e*b) * phase C t u‖ ≤ ‖(WC C).lam ((WC C).d*u)‖ := by
    intro u hu
    rw [show (WC C).d = C.d from rfl, wc_lam, norm_mul, phase_norm, mul_one, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hφ u hu _)
  have hbnd (b : Ideal (𝓞 F)) (hb : b ∈ squarefreeBadPool c) :
      (∑ r ∈ C.reflectedCoreRows B unit, ‖frequencyCell C e (b*r) f g t s‖) ≤
      A * Real.sqrt (U Q B (C.N/(norm C.d*P₁)) * U Q B (C.N/(norm C.d*P₂))) * Real.sqrt (E C f * E C g) := by
    have hh := hbound (WC C) hCD hN B P₁ P₂ hB hP₁ hP₂ f g hf hg hPf hPg
      (C.reflectedCoreRows B unit) hR
      (fun u => weightedColumn C u * φ u (e*b) * phase C t u)
      (fun u => weightedColumn C u * φ u (e*b) * phase C (-s) u) (hnorm t b) (hnorm (-s) b)
    rw [wc_energy, wc_energy] at hh
    change _ ≤ A * Real.sqrt (U Q B (C.N/(norm C.d*P₁)) * U Q B (C.N/(norm C.d*P₂))) * Real.sqrt (E C f * E C g) at hh
    convert hh using 1
    apply Finset.sum_congr rfl
    intro r hr
    rw [freq_core C φ hsplit e b r f g he hb ((Sieve.mem_idealAdmissibleFinset F c _ _).mp (hR hr)).2.1 t s]
  calc
    _ ≤ ∑ tr ∈ C.reflectedRowIndices B unit, ‖frequencyCell C e (tr.1*tr.2) f g t s‖ :=
      Finset.sum_image_le_of_nonneg (f := fun a => ‖frequencyCell C e a f g t s‖)
        (g := fun tr : Ideal (𝓞 F) × Ideal (𝓞 F) => tr.1*tr.2) (by intros; positivity)
    _ ≤ ∑ tr ∈ (squarefreeBadPool c) ×ˢ C.reflectedCoreRows B unit,
        ‖frequencyCell C e (tr.1*tr.2) f g t s‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
    _ ≤ ∑ b ∈ squarefreeBadPool c,
        A * Real.sqrt (U Q B (C.N/(norm C.d*P₁)) * U Q B (C.N/(norm C.d*P₂))) * Real.sqrt (E C f * E C g) := by
      rw [Finset.sum_product]
      exact Finset.sum_le_sum hbnd
    _ ≤ (A * (((squarefreeBadPool c).card : ℝ) + 1)) *
        Real.sqrt (U Q B (C.N/(norm C.d*P₁)) * U Q B (C.N/(norm C.d*P₂))) * Real.sqrt (E C f * E C g) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hz : 0 ≤ A * Real.sqrt (U Q B (C.N/(norm C.d*P₁)) * U Q B (C.N/(norm C.d*P₂))) * Real.sqrt (E C f * E C g) := by positivity
      nlinarith

private lemma incidence_le (C : Context Q) (S : Finset (Ideal (𝓞 F))) :
    (∑ f ∈ S, E C f) ≤ Origin.incidenceEnergy C := by
  unfold E Origin.incidenceEnergy
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u hu
  have hu0 : u ≠ ⊥ := ((Sieve.mem_idealAdmissibleFinset F c _ u).mp (Finset.mem_filter.mp hu).1).1.ne_zero
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : ((S.filter (fun f => f ∣ u)).card : ℝ) ≤ ((idealDivisors u).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (fun f hf => (mem_idealDivisors hu0).mpr (Finset.mem_filter.mp hf).2)
  calc
    _ ≤ ((idealDivisors u).card : ℝ) * ((2:ℝ)^_ * ‖weightedColumn C u‖^2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by unfold weightedColumn; ring

private lemma cost_one (C : Context Q) : 1 ≤ Origin.assemblyCost C := by
  have hm : 1 ≤ C.mobiusDivisors.card := by
    apply Finset.one_le_card.mpr
    refine ⟨⊤, ?_⟩
    refine (mem_idealDivisors ?_).mpr ?_
    · intro hh
      have hc : c ≠ ⊥ := by simpa only [C.core] using C.D.bad_ne_bot
      have hcd : c * C.d ≠ ⊥ := mul_ne_zero hc C.hd0
      exact hcd (bot_unique (hh ▸ Ideal.le_radical))
    · simpa only [← Ideal.one_eq_top] using one_dvd ((c * C.d).radical)
  have hs : 1 ≤ (ErrorRectangles.scales (C.N / norm C.d)).card :=
    Finset.one_le_card.mpr ⟨1, Finset.mem_insert_self _ _⟩
  unfold Origin.assemblyCost
  have hm' : (1:ℝ) ≤ (C.mobiusDivisors.card : ℝ) := by exact_mod_cast hm
  have hs' : (1:ℝ) ≤ ((ErrorRectangles.scales (C.N / norm C.d)).card : ℝ) := by exact_mod_cast hs
  nlinarith

private lemma bin_cauchy (C : Context Q) (S T : Finset (Ideal (𝓞 F))) :
    (∑ f ∈ S, ∑ g ∈ T, Real.sqrt (E C f * E C g)) ≤
      Real.sqrt ((S.card:ℝ)*(T.card:ℝ)) * Origin.incidenceEnergy C := by
  have he : ∀ f, 0 ≤ E C f := by intro f; unfold E; apply Finset.sum_nonneg; intro u hu; split_ifs <;> positivity
  have hh := Real.sum_sqrt_mul_sqrt_le (f := fun _ : Ideal (𝓞 F) × Ideal (𝓞 F) => (1:ℝ))
    (g := fun fg => E C fg.1 * E C fg.2) (S ×ˢ T) (fun _ => zero_le_one)
    (fun fg => mul_nonneg (he _) (he _))
  simp only [Real.sqrt_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_product, Nat.cast_mul, Finset.sum_product] at hh
  rw [← Finset.sum_mul_sum] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hi : 0 ≤ Origin.incidenceEnergy C := by unfold Origin.incidenceEnergy; positivity
  calc
    _ ≤ Real.sqrt (Origin.incidenceEnergy C * Origin.incidenceEnergy C) :=
      Real.sqrt_le_sqrt (mul_le_mul (incidence_le C S) (incidence_le C T)
        (Finset.sum_nonneg (fun f hf => he f)) hi)
    _ = _ := by rw [← pow_two, Real.sqrt_sq hi]

theorem common_frequency_rectangle_bound
    (D : Sieve.AllIndexNormalizedFamilyData Q) (core : D.bad = c) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
      ∀ C : Context Q, C.D = D →
      1 ≤ C.M → 1 ≤ C.N → 1 ≤ C.K → C.K ≤ C.M →
      norm C.d ≤ 2 * C.N →
      ∀ (B : ℝ) (unit : Bool), 1 ≤ B → B ≤ C.K → (unit = true → B = 1) →
      ∀ e ∈ C.mobiusDivisors, ∀ ij : ℕ × ℕ, ∀ t s : ℝ,
        rectangleCost C B unit e ij t s ≤
          A * Real.rpow (C.M * C.N * norm C.d) η *
            rectangleValue Q B C.N (norm C.d) ij * weightedEnergy C := by
  intro η hη
  obtain ⟨L, hL, hcell⟩ := cell_bound D
  obtain ⟨H, hH, henergy⟩ := Origin.energy_epsilon D η hη
  obtain ⟨K, hK, _, hcount⟩ := DedekindZetaZeroFree.LargeSieve.exists_ideal_count_bound_finset F
  refine ⟨L * (2*K) * H, by positivity, ?_⟩
  intro C hCD hM hN hK1 hKM hnN B unit hB hBK hunit e he ij t s
  have hn : 1 ≤ norm C.d := by
    dsimp [ExplicitTerms.norm]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr C.hd0)
  have hP (j : ℕ) : 1 ≤ divisorScale j := one_le_pow₀ (by norm_num)
  have hP0 (j : ℕ) : 0 ≤ divisorScale j := le_trans zero_le_one (hP j)
  have hbin (j : ℕ) (f : Ideal (𝓞 F)) (hf : f ∈ divisorBucket F (2*C.N/norm C.d) j) :
      f ≠ ⊥ ∧ divisorScale j ≤ norm f := ⟨(Finset.mem_filter.mp hf).2.1, (Finset.mem_filter.mp hf).2.2.1⟩
  let S := divisorBucket F (2*C.N/norm C.d) ij.1
  let T := divisorBucket F (2*C.N/norm C.d) ij.2
  have hcards (j : ℕ) : ((divisorBucket F (2*C.N/norm C.d) j).card : ℝ) ≤ 2*K*divisorScale j := by
    have hh := hcount (2*divisorScale j) (by nlinarith [hP j])
      (divisorBucket F (2*C.N/norm C.d) j)
      (fun f hf => (Finset.mem_filter.mp hf).2.2.2.le)
    nlinarith
  have hcardroot : Real.sqrt ((S.card:ℝ)*(T.card:ℝ)) ≤ (2*K) * Real.sqrt (divisorScale ij.1 * divisorScale ij.2) := by
    calc
      _ ≤ Real.sqrt ((2*K*divisorScale ij.1)*(2*K*divisorScale ij.2)) :=
        Real.sqrt_le_sqrt (mul_le_mul (hcards ij.1) (hcards ij.2) (Nat.cast_nonneg _) (mul_nonneg (by positivity) (hP0 _)))
      _ = _ := by
        rw [show (2*K*divisorScale ij.1)*(2*K*divisorScale ij.2) = (2*K)^2*(divisorScale ij.1*divisorScale ij.2) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hi : 0 ≤ Origin.incidenceEnergy C := by unfold Origin.incidenceEnergy; positivity
  have hinc : Origin.incidenceEnergy C ≤ H * Real.rpow (C.M*C.N*norm C.d) η * weightedEnergy C := by
    apply (le_mul_of_one_le_left hi (cost_one C)).trans
    exact henergy C hCD hM hN hn hnN
  let V := Real.sqrt (U Q B (C.N/(norm C.d*divisorScale ij.1)) * U Q B (C.N/(norm C.d*divisorScale ij.2)))
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have heq : Real.sqrt (divisorScale ij.1 * divisorScale ij.2) * V = rectangleValue Q B C.N (norm C.d) ij := by
    dsimp [V, rectangleValue]
    rw [← Real.sqrt_mul (mul_nonneg (hP0 _) (hP0 _))]
    congr 1
    ring
  calc
    rectangleCost C B unit e ij t s ≤
        ∑ f ∈ S, ∑ g ∈ T, L * V * Real.sqrt (E C f * E C g) := by
      apply Finset.sum_le_sum
      intro f hf
      apply Finset.sum_le_sum
      intro g hg
      exact hcell C hCD hN B unit hB hunit e he _ _ (hP _) (hP _) f g
        (hbin _ f hf).1 (hbin _ g hg).1 (hbin _ f hf).2 (hbin _ g hg).2 t s
    _ = L * V * (∑ f ∈ S, ∑ g ∈ T, Real.sqrt (E C f * E C g)) := by simp only [Finset.mul_sum]
    _ ≤ L * V * (Real.sqrt ((S.card:ℝ)*(T.card:ℝ)) * Origin.incidenceEnergy C) :=
      mul_le_mul_of_nonneg_left (bin_cauchy C S T) (mul_nonneg hL.le hV)
    _ ≤ L * V * ((2*K) * Real.sqrt (divisorScale ij.1 * divisorScale ij.2) *
        (H * Real.rpow (C.M*C.N*norm C.d) η * weightedEnergy C)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL.le hV)
      exact mul_le_mul hcardroot hinc hi (by positivity)
    _ = _ := by
      rw [← heq]
      ring

end DedekindZetaZeroFree.LargeSieve.Bilinear.FiniteFourierRectangles

end

end

section

noncomputable section
open scoped NumberField Classical BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.FiniteFourierRectangles
open ExplicitTerms
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

private lemma norm_one_le {f : Ideal (𝓞 F)} (hf : f ≠ ⊥) : 1 ≤ norm f := by
  change (1 : ℝ) ≤ Ideal.absNorm f
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hf)

private lemma fixed_mass_le (C : Context Q) :
    (∑ e ∈ C.mobiusDivisors, (norm e)⁻¹) ≤ (idealDivisorCount (c * C.d) : ℝ) := by
  have hcd : c * C.d ≠ ⊥ := mul_ne_zero C.D.original_ne_bot C.hd0
  have hr : (c * C.d).radical ≠ ⊥ := by
    intro h
    have hh := Ideal.le_radical (I := c * C.d)
    rw [h] at hh
    exact hcd (le_bot_iff.mp hh)
  have hsub : C.mobiusDivisors ⊆ idealDivisors (c * C.d) := by
    intro e he
    exact (mem_idealDivisors hcd).mpr (((mem_idealDivisors hr).mp he).trans
      (Ideal.dvd_iff_le.mpr Ideal.le_radical))
  calc
    _ ≤ ∑ e ∈ C.mobiusDivisors, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro e he
      exact inv_le_one_of_one_le₀ (norm_one_le (ne_bot_of_mem_idealDivisors he))
    _ = (C.mobiusDivisors.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast Finset.card_le_card hsub

private lemma common_threshold (C : Context Q) (B : ℝ) (hM : 1 ≤ C.M)
    (hN : 1 ≤ C.N) (hB : 1 ≤ B) : Threshold C B (max 1 (norm c)) := by
  intro e he
  have hn := norm_one_le C.hd0
  have hcd : c * C.d ≠ ⊥ := mul_ne_zero C.D.original_ne_bot C.hd0
  have hr : (c * C.d).radical ≠ ⊥ := by
    intro h
    exact hcd (le_bot_iff.mp (h ▸ Ideal.le_radical))
  have hedvd : e ∣ c * C.d := ((mem_idealDivisors hr).mp he).trans
    (Ideal.dvd_iff_le.mpr Ideal.le_radical)
  have heN : norm e ≤ norm c * norm C.d := by
    have hp := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hcd)
    have hle := Nat.le_of_dvd hp (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hedvd))
    simpa [ExplicitTerms.norm, map_mul] using (show (Ideal.absNorm e : ℝ) ≤ Ideal.absNorm (c * C.d) by exact_mod_cast hle)
  have hc : 1 ≤ max 1 (norm c) := le_max_left _ _
  have hc' : norm c ≤ max 1 (norm c) := le_max_right _ _
  have hs : Real.sqrt (norm e) ≤ max 1 (norm c) * norm C.d := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hprod : 1 ≤ max 1 (norm c) * norm C.d := one_le_mul_of_one_le_of_one_le hc hn
    have heq : norm e ≤ max 1 (norm c) * norm C.d :=
      heN.trans (mul_le_mul_of_nonneg_right hc' (by linarith))
    nlinarith
  have hn0 : 0 < norm C.d := by linarith
  have hs0 : 0 < Real.sqrt (B * C.M) := Real.sqrt_pos.mpr (by positivity)
  have hθ0 : 0 ≤ Real.rpow (C.M * C.N) C.δ := Real.rpow_nonneg (by positivity) _
  unfold Context.Z1
  have hh := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ C.N))
      (mul_nonneg hn0.le hs0.le)) hθ0
  apply hh.trans_eq
  field_simp

private lemma finite_R_set (B M N n θ Cq : ℝ) :
    Set.Finite ({0} ∪ {z : ℝ | ∃ ij ∈ rectangles F B M N n θ Cq,
      z = rectangleValue Q B N n ij}) := by
  apply Set.Finite.union (Set.finite_singleton 0)
  have h := (rectangles F B M N n θ Cq).finite_toSet.image (rectangleValue Q B N n)
  convert h using 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe]
  constructor <;> rintro ⟨ij, hij, rfl⟩ <;> exact ⟨ij, hij, rfl⟩

private lemma R_nonneg' (B M N n θ Cq : ℝ) : 0 ≤ R Q B M N n θ Cq := by
  exact le_csSup (finite_R_set (Q := Q) B M N n θ Cq).bddAbove (Or.inl rfl)

private lemma value_le_R (B M N n θ Cq : ℝ) (ij : ℕ × ℕ)
    (hij : ij ∈ rectangles F B M N n θ Cq) :
    rectangleValue Q B N n ij ≤ R Q B M N n θ Cq := by
  exact le_csSup (finite_R_set (Q := Q) B M N n θ Cq).bddAbove (Or.inr ⟨ij, hij, rfl⟩)

private lemma frequencyWeight_integrable : Integrable frequencyWeight := by
  unfold frequencyWeight
  simp only [mul_inv]
  rw [Measure.volume_eq_prod]
  exact integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq

private lemma frequencyWeight_integral : (∫ p : ℝ × ℝ, frequencyWeight p) = Real.pi ^ 2 := by
  simp only [frequencyWeight, mul_inv]
  rw [Measure.volume_eq_prod]
  rw [integral_prod_mul (fun x : ℝ => (1 + x ^ 2)⁻¹) (fun x : ℝ => (1 + x ^ 2)⁻¹)]
  rw [integral_univ_inv_one_add_sq]
  ring

private lemma finite_cost_epsilon (η : ℝ) (hη : 0 < η) :
    ∃ J : ℝ, 0 < J ∧ ∀ C : Context Q,
      1 ≤ C.M → 1 ≤ C.N → norm C.d ≤ 2 * C.N → ∀ B Cq : ℝ,
        (∑ e ∈ C.mobiusDivisors, (norm e)⁻¹) *
          ((rectangles F B C.M C.N (norm C.d) (Real.rpow (C.M * C.N) C.δ) Cq).card : ℝ) ≤
            J * Real.rpow (C.M * C.N * norm C.d) η := by
  let e := η / 3
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨A, hA, hdiv⟩ := ideal_divisor_count_le_rpow F e he
  let T := max 1 (norm c)
  let L := 2 + 1 / (e * Real.log 2)
  let H := L * (2 : ℝ) ^ e
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL : 0 < L := Vendor.dyadicLength_small_power_constant_pos he
  have hH : 0 < H := mul_pos hL (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨(A * T ^ e) * H ^ 2, by positivity, ?_⟩
  intro C hM hN hnN B Cq
  have hn := norm_one_le C.hd0
  let Z := C.M * C.N * norm C.d
  have hMN : 1 ≤ C.M * C.N := one_le_mul_of_one_le_of_one_le hM hN
  have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hMN hn
  have hnZ : norm C.d ≤ Z := le_mul_of_one_le_left (by linarith) hMN
  have hNZ : C.N ≤ Z := by
    dsimp [Z]
    exact (le_mul_of_one_le_left (by linarith) hM).trans
      (le_mul_of_one_le_right (by linarith) hn)
  have hf : (∑ e ∈ C.mobiusDivisors, (norm e)⁻¹) ≤ (A * T ^ e) * Z ^ e := by
    have hb : norm (c * C.d) ≤ T * Z := by
      simp only [ExplicitTerms.norm, map_mul, Nat.cast_mul]
      change norm c * norm C.d ≤ T * Z
      exact mul_le_mul (le_max_right _ _) hnZ (by unfold ExplicitTerms.norm; positivity) hT.le
    calc
      _ ≤ (idealDivisorCount (c * C.d) : ℝ) := fixed_mass_le C
      _ ≤ A * (norm (c * C.d)) ^ e := hdiv _
      _ ≤ A * (T * Z) ^ e := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by unfold ExplicitTerms.norm; positivity) hb he.le) (by linarith)
      _ = (A * T ^ e) * Z ^ e := by rw [Real.mul_rpow hT.le (by linarith)]; ring
  have hX : 1 ≤ 2 * C.N / norm C.d :=
    (le_div_iff₀ (by linarith : 0 < norm C.d)).mpr (by simpa using hnN)
  have hx : 2 * C.N / norm C.d ≤ 2 * Z := by
    exact (div_le_self (by linarith : 0 ≤ 2 * C.N) hn).trans (by linarith)
  have hl : (Vendor.dyadicLength (2 * C.N / norm C.d) + 1 : ℝ) ≤ H * Z ^ e := by
    calc
      _ ≤ L * (2 * C.N / norm C.d) ^ e := Vendor.dyadicLength_small_power he hX
      _ ≤ L * (2 * Z) ^ e := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) hx he.le) hL.le
      _ = H * Z ^ e := by dsimp [H]; rw [Real.mul_rpow (by norm_num) (by linarith)]; ring
  have hcard : ((rectangles F B C.M C.N (norm C.d) (Real.rpow (C.M * C.N) C.δ) Cq).card : ℝ) ≤
      (H * Z ^ e) ^ 2 := by
    have hnat := Finset.card_filter_le
      (s := (Finset.range (Vendor.dyadicLength (2 * C.N / norm C.d) + 1)) ×ˢ
        (Finset.range (Vendor.dyadicLength (2 * C.N / norm C.d) + 1)))
      (p := fun ij => divisorScale ij.1 ≤ 2 * C.N / norm C.d ∧
        divisorScale ij.2 ≤ 2 * C.N / norm C.d ∧
        divisorScale ij.1 * divisorScale ij.2 ≤ Cq * C.N * Real.rpow (C.M * C.N) C.δ / Real.sqrt (B * C.M) ∧
        (divisorBucket F (2 * C.N / norm C.d) ij.1).Nonempty ∧
        (divisorBucket F (2 * C.N / norm C.d) ij.2).Nonempty)
    have hh : ((rectangles F B C.M C.N (norm C.d) (Real.rpow (C.M * C.N) C.δ) Cq).card : ℝ) ≤
      (Vendor.dyadicLength (2 * C.N / norm C.d) + 1 : ℝ)^2 := by
      have hh : (rectangles F B C.M C.N (norm C.d) (Real.rpow (C.M * C.N) C.δ) Cq).card ≤
          (Vendor.dyadicLength (2 * C.N / norm C.d) + 1)^2 := by
        simpa only [rectangles, Finset.card_product, Finset.card_range, pow_two] using hnat
      exact_mod_cast hh
    exact hh.trans (pow_le_pow_left₀ (by positivity) hl 2)
  calc
    _ ≤ ((A * T ^ e) * Z ^ e) * (H * Z ^ e)^2 :=
      mul_le_mul hf hcard (Nat.cast_nonneg _) (by positivity)
    _ = ((A * T ^ e) * H ^ 2) * Z ^ η := by
      have hp : Z ^ e * Z ^ e * Z ^ e = Z ^ η := by
        rw [← Real.rpow_add (by linarith : 0 < Z), ← Real.rpow_add (by linarith : 0 < Z)]
        congr 1
        dsimp [e]
        ring
      calc
        _ = ((A * T ^ e) * H ^ 2) * (Z ^ e * Z ^ e * Z ^ e) := by ring
        _ = _ := by rw [hp]

private lemma dual_norm_bound : ∃ L : ℝ, 0 < L ∧ ∀ C : Context Q,
    1 ≤ C.M → 1 ≤ C.N → 0 < C.δ →
      dualNormCost C ≤ L * Real.rpow (Real.rpow (C.M * C.N) C.δ) 2 := by
  obtain ⟨L, hL, _, hcount⟩ := exists_ideal_count_bound_finset F
  refine ⟨8 * L, by positivity, ?_⟩
  intro C hM hN hδ
  have hθ : 1 ≤ Real.rpow (C.M * C.N) C.δ :=
    Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hM hN) hδ.le
  have hcut : 1 ≤ C.L1 := by
    have hh := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hM hN) (by linarith : 0 ≤ 2 * C.δ)
    change 1 ≤ 8 * (C.M * C.N) ^ (2 * C.δ)
    linarith
  let S := (boundedNormIdeals F C.L1).filter (fun b => b ≠ ⊥)
  have hc := hcount C.L1 hcut S (fun b hb => mem_boundedNormIdeals.mp (Finset.mem_filter.mp hb).1)
  have hsum : dualNormCost C ≤ (S.card : ℝ) := by
    calc
      _ ≤ ∑ b ∈ S, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro b hb
        exact pow_le_one₀ (inv_nonneg.mpr (le_trans zero_le_one
          (norm_one_le (Finset.mem_filter.mp hb).2))) (inv_le_one_of_one_le₀
          (norm_one_le (Finset.mem_filter.mp hb).2))
      _ = _ := by simp
  have heq : C.L1 = 8 * Real.rpow (Real.rpow (C.M * C.N) C.δ) 2 := by
    change 8 * (C.M * C.N) ^ (2 * C.δ) = 8 * ((C.M * C.N) ^ C.δ) ^ (2 : ℝ)
    rw [← Real.rpow_mul (by positivity : 0 ≤ C.M * C.N)]
    congr 2
    ring
  calc
    _ ≤ _ := hsum.trans hc
    _ = _ := by rw [heq]; ring

private lemma integrated_cost_bound (C : Context Q) (B Cq : ℝ) (unit : Bool)
    (hM : 1 ≤ C.M) (hN : 1 ≤ C.N) (ε A : ℝ) (hA : 0 ≤ A)
    (hrect : ∀ e ∈ C.mobiusDivisors, ∀ ij : ℕ × ℕ, ∀ t s : ℝ,
      rectangleCost C B unit e ij t s ≤
        A * Real.rpow (C.M * C.N * norm C.d) (ε / 2) *
          rectangleValue Q B C.N (norm C.d) ij * weightedEnergy C) :
    integratedCost C B Cq unit ≤ Real.pi ^ 2 *
      ((∑ e ∈ C.mobiusDivisors, (norm e)⁻¹) *
        ((rectangles F B C.M C.N (norm C.d) (Real.rpow (C.M * C.N) C.δ) Cq).card : ℝ)) *
      A * Real.rpow (C.M * C.N * norm C.d) (ε / 2) *
        R Q B C.M C.N (norm C.d) (Real.rpow (C.M * C.N) C.δ) Cq * weightedEnergy C := by
  let Z := C.M * C.N * norm C.d
  let θ := Real.rpow (C.M * C.N) C.δ
  let S := rectangles F B C.M C.N (norm C.d) θ Cq
  let R₀ := R Q B C.M C.N (norm C.d) θ Cq
  let V := A * Z.rpow (ε / 2) * R₀ * weightedEnergy C
  have he0 : 0 ≤ weightedEnergy C := by unfold weightedEnergy; positivity
  have hR0 : 0 ≤ R₀ := R_nonneg' _ _ _ _ _ _
  have hZ0 : 0 ≤ Z := by dsimp [Z]; unfold ExplicitTerms.norm; positivity
  have hpow0 : 0 ≤ Z.rpow (ε / 2) := Real.rpow_nonneg hZ0 _
  have hV0 : 0 ≤ V := by dsimp [V]; positivity
  have hfreq0 : ∀ t s : ℝ, 0 ≤ frequencyCost C B Cq unit t s := by
    intro t s
    unfold frequencyCost
    apply Finset.sum_nonneg
    intro e he
    apply mul_nonneg
    · exact inv_nonneg.mpr (le_trans zero_le_one (norm_one_le (ne_bot_of_mem_idealDivisors he)))
    · apply Finset.sum_nonneg
      intro ij hij
      unfold rectangleCost
      positivity
  have hbound : ∀ t s : ℝ, frequencyCost C B Cq unit t s ≤
      (∑ e ∈ C.mobiusDivisors, (norm e)⁻¹) * (S.card : ℝ) * V := by
    intro t s
    unfold frequencyCost
    calc
      _ ≤ ∑ e ∈ C.mobiusDivisors, (norm e)⁻¹ * ∑ ij ∈ S, V := by
        apply Finset.sum_le_sum
        intro e he
        apply mul_le_mul_of_nonneg_left _
          (inv_nonneg.mpr (le_trans zero_le_one (norm_one_le (ne_bot_of_mem_idealDivisors he))))
        apply Finset.sum_le_sum
        intro ij hij
        exact (hrect e he ij t s).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (value_le_R B C.M C.N (norm C.d) θ Cq ij hij) (mul_nonneg hA hpow0)) he0)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]; ring
  have hw0 : ∀ p : ℝ × ℝ, 0 ≤ frequencyWeight p := by
    intro p
    unfold frequencyWeight
    positivity
  have hh := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun p : ℝ × ℝ => mul_nonneg (hw0 p) (hfreq0 p.1 p.2)))
    (frequencyWeight_integrable.mul_const
      ((∑ e ∈ C.mobiusDivisors, (norm e)⁻¹) * (S.card : ℝ) * V))
    (Filter.Eventually.of_forall (fun p => mul_le_mul_of_nonneg_left (hbound p.1 p.2) (hw0 p)))
  change integratedCost C B Cq unit ≤ _ at hh
  rw [integral_mul_const, frequencyWeight_integral] at hh
  apply hh.trans_eq
  dsimp [S, V, R₀, θ, Z]
  ring

theorem aggregate_finite_rectangles
    (D : Sieve.AllIndexNormalizedFamilyData Q) (core : D.bad = c) :
    ∃ Cq : ℝ, 1 ≤ Cq ∧
      ∀ ε : ℝ, 0 < ε → ∃ H : ℝ, 0 < H ∧
        ∀ C : Context Q, C.D = D →
          1 ≤ C.M → 1 ≤ C.N → 0 < C.δ → 1 ≤ C.K → C.K ≤ C.M →
          norm C.d ≤ 2 * C.N →
          ∀ (B : ℝ) (unit : Bool), 1 ≤ B → B ≤ C.K →
            (unit = true → B = 1) →
          Threshold C B Cq ∧
          ∀ A : ℝ, 0 ≤ A →
            (∀ e ∈ C.mobiusDivisors, ∀ ij : ℕ × ℕ, ∀ t s : ℝ,
              rectangleCost C B unit e ij t s ≤
                A * Real.rpow (C.M * C.N * norm C.d) (ε / 2) *
                  rectangleValue Q B C.N (norm C.d) ij * weightedEnergy C) →
            dualNormCost C * integratedCost C B Cq unit ≤
              H * A * Real.rpow (C.M * C.N * norm C.d) ε *
                Real.rpow (Real.rpow (C.M * C.N) C.δ) 2 *
                R Q B C.M C.N (norm C.d) (Real.rpow (C.M * C.N) C.δ) Cq *
                weightedEnergy C := by
  refine ⟨max 1 (norm c), le_max_left _ _, ?_⟩
  intro ε hε
  obtain ⟨J, hJ, hcost⟩ := finite_cost_epsilon (Q := Q) (ε / 2) (by linarith)
  obtain ⟨L, hL, hdual⟩ := dual_norm_bound (Q := Q)
  refine ⟨L * Real.pi ^ 2 * J, by positivity, ?_⟩
  intro C hCD hM hN hδ hK hKM hnN B unit hB hBK hunit
  refine ⟨common_threshold C B hM hN hB, ?_⟩
  intro A hA hrect
  have hi := integrated_cost_bound C B (max 1 (norm c)) unit hM hN ε A hA hrect
  have hc := hcost C hM hN hnN B (max 1 (norm c))
  have hd := hdual C hM hN hδ
  have hd0 : 0 ≤ dualNormCost C := by
    unfold dualNormCost
    positivity
  have hR0 := R_nonneg' (Q := Q) B C.M C.N (norm C.d) (Real.rpow (C.M * C.N) C.δ) (max 1 (norm c))
  have he0 : 0 ≤ weightedEnergy C := by unfold weightedEnergy; positivity
  have hn := norm_one_le C.hd0
  have hZ : 0 < C.M * C.N * norm C.d := by positivity
  have hp0 := Real.rpow_nonneg hZ.le (ε / 2)
  have ht0 := Real.rpow_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ C.M * C.N) C.δ) 2
  calc
    _ ≤ dualNormCost C * (Real.pi ^ 2 *
      ((∑ e ∈ C.mobiusDivisors, (norm e)⁻¹) *
        ((rectangles F B C.M C.N (norm C.d) (Real.rpow (C.M * C.N) C.δ) (max 1 (norm c))).card : ℝ)) *
      A * Real.rpow (C.M * C.N * norm C.d) (ε / 2) *
        R Q B C.M C.N (norm C.d) (Real.rpow (C.M * C.N) C.δ) (max 1 (norm c)) * weightedEnergy C) :=
      mul_le_mul_of_nonneg_left hi hd0
    _ ≤ (L * Real.rpow (Real.rpow (C.M * C.N) C.δ) 2) *
      (Real.pi ^ 2 * (J * Real.rpow (C.M * C.N * norm C.d) (ε / 2)) *
      A * Real.rpow (C.M * C.N * norm C.d) (ε / 2) *
        R Q B C.M C.N (norm C.d) (Real.rpow (C.M * C.N) C.δ) (max 1 (norm c)) * weightedEnergy C) := by
      have hm0 : 0 ≤ ∑ e ∈ C.mobiusDivisors, (norm e)⁻¹ := by
        apply Finset.sum_nonneg
        intro e he
        exact inv_nonneg.mpr (le_trans zero_le_one (norm_one_le (ne_bot_of_mem_idealDivisors he)))
      have hp0' : 0 ≤ Real.rpow (C.M * C.N * norm C.d) (ε / 2) := hp0
      have ht0' : 0 ≤ Real.rpow (Real.rpow (C.M * C.N) C.δ) 2 := ht0
      apply mul_le_mul _ _
        (mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hm0 (Nat.cast_nonneg _))) hA) hp0') hR0) he0)
        (mul_nonneg hL.le ht0')
      · exact hd
      · apply mul_le_mul_of_nonneg_right _ he0
        apply mul_le_mul_of_nonneg_right _ hR0
        apply mul_le_mul_of_nonneg_right _ hp0
        apply mul_le_mul_of_nonneg_right _ hA
        exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = _ := by
      have hp : Real.rpow (C.M * C.N * norm C.d) (ε / 2) *
        Real.rpow (C.M * C.N * norm C.d) (ε / 2) = Real.rpow (C.M * C.N * norm C.d) ε := by
        change (C.M * C.N * norm C.d) ^ (ε / 2) * (C.M * C.N * norm C.d) ^ (ε / 2) = _
        rw [← Real.rpow_add hZ]
        congr 1
        ring
      calc
        _ = (L * Real.pi^2 * J) * A *
          (Real.rpow (C.M * C.N * norm C.d) (ε / 2) * Real.rpow (C.M * C.N * norm C.d) (ε / 2)) *
          Real.rpow (Real.rpow (C.M * C.N) C.δ) 2 *
          R Q B C.M C.N (norm C.d) (Real.rpow (C.M * C.N) C.δ) (max 1 (norm c)) * weightedEnergy C := by ring
        _ = _ := by rw [hp]

end DedekindZetaZeroFree.LargeSieve.Bilinear.FiniteFourierRectangles

end

end

section

noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.MiddleFinite

open ExplicitTerms

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

def divisorScale (j : ℕ) : ℝ := (2 : ℝ) ^ j

def divisorBucket (F : Type) [Field F] [NumberField F] (T : ℝ) (j : ℕ) :
    Finset (Ideal (𝓞 F)) :=
  (boundedNormIdeals F T).filter (fun f => f ≠ ⊥ ∧
    divisorScale j ≤ norm f ∧ norm f < 2 * divisorScale j)

def rectangles (F : Type) [Field F] [NumberField F]
    (B M N n θ Cq : ℝ) : Finset (ℕ × ℕ) :=
  let J := Finset.range (Vendor.dyadicLength (2 * N / n) + 1)
  (J ×ˢ J).filter (fun ij =>
    divisorScale ij.1 ≤ 2 * N / n ∧
    divisorScale ij.2 ≤ 2 * N / n ∧
    divisorScale ij.1 * divisorScale ij.2 ≤ Cq * N * θ / Real.sqrt (B * M) ∧
    (divisorBucket F (2 * N / n) ij.1).Nonempty ∧
    (divisorBucket F (2 * N / n) ij.2).Nonempty)

def U (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c) (B X : ℝ) : ℝ :=
  ExplicitTerms.ErrorRectangles.U Q B X

def rectangleValue (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (B N n : ℝ) (ij : ℕ × ℕ) : ℝ :=
  Real.sqrt (divisorScale ij.1 * divisorScale ij.2 *
    U Q B (N / (n * divisorScale ij.1)) *
    U Q B (N / (n * divisorScale ij.2)))

def R (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (B M N n θ Cq : ℝ) : ℝ :=
  sSup ({0} ∪ {z : ℝ | ∃ ij ∈ rectangles F B M N n θ Cq,
    z = rectangleValue Q B N n ij})

def maskedE3 (C : Context Q) (B : ℝ) (unit : Bool)
    (ρ : Ideal (𝓞 F) → ℂ) : ℂ :=
  C.pairSum fun p hp => C.coefficient p *
    ∑ e ∈ C.mobiusDivisors, C.prefactor e p hp *
      ∑ a ∈ C.reflectedRows B unit,
        ρ a * C.primitive p hp a * Context.middle C.reflectedKernel (p.1 * p.2)
          (Real.sqrt (C.dualScale e p / norm a)) (C.Y1 B e) (C.Z1 B e) C.L1

def topE3 (C : Context Q) : ℂ :=
  maskedE3 C 1 true (fun a => if a = ⊤ then 1 else 0)

private lemma finite_R_set (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (B M N n θ Cq : ℝ) :
    Set.Finite ({0} ∪ {z : ℝ | ∃ ij ∈ rectangles F B M N n θ Cq,
      z = rectangleValue Q B N n ij}) := by
  apply Set.Finite.union (Set.finite_singleton 0)
  have h := (rectangles F B M N n θ Cq).finite_toSet.image
    (rectangleValue Q B N n)
  convert h using 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨ij, hij, rfl⟩
    exact ⟨ij, hij, rfl⟩
  · rintro ⟨ij, hij, rfl⟩
    exact ⟨ij, hij, rfl⟩

lemma R_nonneg (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (B M N n θ Cq : ℝ) : 0 ≤ R Q B M N n θ Cq := by
  apply le_csSup (finite_R_set Q B M N n θ Cq).bddAbove
  exact Or.inl rfl

lemma R_empty (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (B M N n θ Cq : ℝ) (h : rectangles F B M N n θ Cq = ∅) :
    R Q B M N n θ Cq = 0 := by
  simp [R, h]

lemma maskedE3_one (C : Context Q) (B : ℝ) (unit : Bool) :
    maskedE3 C B unit (fun _ => 1) = E3 C B unit := by
  simp only [maskedE3, E3, one_mul]

lemma top_mask_bound (a : Ideal (𝓞 F)) :
    ‖(if a = ⊤ then 1 else 0 : ℂ)‖ ≤ 1 := by
  split_ifs <;> norm_num

lemma conclusions_of_masked_bound (C : Context Q) (B M N n θ Cq rhs : ℝ)
    (unit : Bool) (hunit : unit = true → B = 1)
    (hmasked : ∀ ρ : Ideal (𝓞 F) → ℂ,
      (∀ a ∈ C.reflectedRows B unit, ‖ρ a‖ ≤ 1) →
      ‖maskedE3 C B unit ρ‖ ≤ rhs)
    (hempty : rectangles F B M N n θ Cq = ∅ → rhs = 0) :
    (‖E3 C B unit‖ ≤ rhs) ∧
    (∀ ρ : Ideal (𝓞 F) → ℂ,
      (∀ a ∈ C.reflectedRows B unit, ‖ρ a‖ ≤ 1) →
      ‖maskedE3 C B unit ρ‖ ≤ rhs) ∧
    (rectangles F B M N n θ Cq = ∅ →
      E3 C B unit = 0 ∧
      ∀ ρ : Ideal (𝓞 F) → ℂ,
        (∀ a ∈ C.reflectedRows B unit, ‖ρ a‖ ≤ 1) →
        maskedE3 C B unit ρ = 0) ∧
    (unit = true → ‖topE3 C‖ ≤ rhs ∧
      (rectangles F B M N n θ Cq = ∅ → topE3 C = 0)) := by
  have hone : ‖E3 C B unit‖ ≤ rhs := by
    simpa only [maskedE3_one] using hmasked (fun _ => 1) (by simp)
  refine ⟨hone, hmasked, ?_, ?_⟩
  · intro h
    have hrhs := hempty h
    refine ⟨norm_le_zero_iff.mp (by simpa only [hrhs] using hone), ?_⟩
    intro ρ hρ
    exact norm_le_zero_iff.mp (by simpa only [hrhs] using hmasked ρ hρ)
  · intro hu
    have hB := hunit hu
    have htop : ‖topE3 C‖ ≤ rhs := by
      unfold topE3
      rw [← hB, ← hu]
      exact hmasked _ (fun a _ => top_mask_bound a)
    refine ⟨htop, fun h => norm_le_zero_iff.mp ?_⟩
    simpa only [hempty h] using htop

end DedekindZetaZeroFree.LargeSieve.Bilinear.MiddleFinite

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

open MiddleFinite

theorem bilinear_middle_finite_application
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : Sieve.AllIndexNormalizedFamilyData Q) (core : D.bad = c)
    (hF : NumberField.IsTotallyComplex F)
    (W : ℝ → ℝ) (hW : Sieve.SieveWeight W) :
    ∃ Cq : ℝ, 1 ≤ Cq ∧ ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧
        ∀ (M N K δ : ℝ), 1 ≤ M → 1 ≤ N → 0 < δ → 1 ≤ K → K ≤ M →
        ∀ (d : Ideal (𝓞 F)) (hd0 : d ≠ ⊥) (hd : Squarefree d)
          (hdc : d ⊔ c = ⊤),
        (Ideal.absNorm d : ℝ) ≤ 2 * N →
        ∀ (g : Q.G) (lam : Ideal (𝓞 F) → ℂ),
        Function.support lam ⊆ (Sieve.paperShell F c N : Set (Ideal (𝓞 F))) →
        ∀ (B : ℝ) (unit : Bool), 1 ≤ B → B ≤ K → (unit = true → B = 1) →
        let C : Context Q := {
          D := D, core := core, hF := hF,
          M := M, N := N, K := K, δ := δ, W := W, hW := hW,
          d := d, hd0 := hd0, hd := hd, hdc := hdc, g := g, lam := lam }
        let n : ℝ := norm d
        let θ : ℝ := Real.rpow (M * N) δ
        let rhs : ℝ := Cε * Real.rpow (M * N * n) ε * Real.rpow θ C0 *
          (n * M / N) * MiddleFinite.R Q B M N n θ Cq * Sieve.energy F c N lam
        (‖E3 C B unit‖ ≤ rhs) ∧
        (∀ ρ : Ideal (𝓞 F) → ℂ,
          (∀ a ∈ C.reflectedRows B unit, ‖ρ a‖ ≤ 1) →
          ‖maskedE3 C B unit ρ‖ ≤ rhs) ∧
        (rectangles F B M N n θ Cq = ∅ →
          E3 C B unit = 0 ∧
          ∀ ρ : Ideal (𝓞 F) → ℂ,
            (∀ a ∈ C.reflectedRows B unit, ‖ρ a‖ ≤ 1) →
            maskedE3 C B unit ρ = 0) ∧
        (unit = true → ‖topE3 C‖ ≤ rhs ∧
          (rectangles F B M N n θ Cq = ∅ → topE3 C = 0)) := by
  obtain ⟨Cq, hCq, hsum⟩ := FiniteFourierRectangles.aggregate_finite_rectangles D core
  obtain ⟨A, hA, hfourier⟩ :=
    FiniteFourierRectangles.fourier_rows_bound D core hF W hW
  refine ⟨Cq, hCq, 3, by norm_num, ?_⟩
  intro ε hε
  obtain ⟨H, hH, hsumε⟩ := hsum ε hε
  obtain ⟨I, hI, hrect⟩ :=
    FiniteFourierRectangles.common_frequency_rectangle_bound D core (ε / 2) (by linarith)
  refine ⟨A * H * I, by positivity, ?_⟩
  intro M N K δ hM hN hδ hK hKM d hd0 hd hdc hnN g lam hlam B unit hB hBK hu
  let C : Context Q := {
    D := D, core := core, hF := hF,
    M := M, N := N, K := K, δ := δ, W := W, hW := hW,
    d := d, hd0 := hd0, hd := hd, hdc := hdc, g := g, lam := lam }
  let n : ℝ := norm d
  let θ : ℝ := Real.rpow (M * N) δ
  let rhs : ℝ := (A * H * I) * Real.rpow (M * N * n) ε * Real.rpow θ 3 *
    (n * M / N) * MiddleFinite.R Q B M N n θ Cq * Sieve.energy F c N lam
  change (‖E3 C B unit‖ ≤ rhs) ∧ _
  apply MiddleFinite.conclusions_of_masked_bound C B M N n θ Cq rhs unit hu
  · intro ρ hρ
    have hs := hsumε C rfl hM hN hδ hK hKM hnN B unit hB hBK hu
    have hr := hrect C rfl hM hN hK hKM hnN B unit hB hBK hu
    have hf := hfourier C rfl rfl hM hN hδ hK hKM hnN hlam
      B Cq unit hB hBK hu hCq hs.1 ρ hρ
    have hg := hs.2 I hI.le hr
    have he := (FiniteFourierRectangles.inclusive_divisor_endpoint_energy C hN hK hnN).1
    have hn : 0 ≤ n := by
      dsimp [n, norm]
      positivity
    have hM0 : 0 ≤ M := le_trans zero_le_one hM
    have hN0 : 0 ≤ N := le_trans zero_le_one hN
    have hθ0 : 0 ≤ θ := Real.rpow_nonneg (mul_nonneg hM0 hN0) _
    have hp0 : 0 ≤ Real.rpow (M * N * n) ε :=
      Real.rpow_nonneg (mul_nonneg (mul_nonneg hM0 hN0) hn) _
    have hR0 : 0 ≤ MiddleFinite.R Q B M N n θ Cq := R_nonneg Q B M N n θ Cq
    have hpow : θ * Real.rpow θ 2 = Real.rpow θ 3 := by
      norm_num [Real.rpow_two, Real.rpow_natCast]
      ring
    calc
      ‖maskedE3 C B unit ρ‖ ≤
          A * M * θ * (FiniteFourierRectangles.dualNormCost C *
            FiniteFourierRectangles.integratedCost C B Cq unit) := by
        change ‖maskedE3 C B unit ρ‖ ≤ A * M * θ *
          FiniteFourierRectangles.dualNormCost C * FiniteFourierRectangles.integratedCost C B Cq unit at hf
        simpa only [mul_assoc] using hf
      _ ≤ A * M * θ *
          (H * I * Real.rpow (M * N * n) ε * Real.rpow θ 2 *
            MiddleFinite.R Q B M N n θ Cq * FiniteFourierRectangles.weightedEnergy C) := by
        apply mul_le_mul_of_nonneg_left hg
        positivity
      _ ≤ A * M * θ *
          (H * I * Real.rpow (M * N * n) ε * Real.rpow θ 2 *
            MiddleFinite.R Q B M N n θ Cq *
              ((n / N) * Sieve.energy F c N lam)) := by
        have ht2 : 0 ≤ Real.rpow θ 2 := Real.rpow_nonneg hθ0 _
        have hfac : 0 ≤ H * I * Real.rpow (M * N * n) ε * Real.rpow θ 2 *
            MiddleFinite.R Q B M N n θ Cq := by positivity
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left he hfac) (by positivity)
      _ = rhs := by
        change A * M * θ *
          (H * I * Real.rpow (M * N * n) ε * Real.rpow θ 2 *
            MiddleFinite.R Q B M N n θ Cq * (n / N * Sieve.energy F c N lam)) =
          (A * H * I) * Real.rpow (M * N * n) ε * Real.rpow θ 3 *
            (n * M / N) * MiddleFinite.R Q B M N n θ Cq * Sieve.energy F c N lam
        rw [← hpow]
        ring
  · intro hempty
    dsimp [rhs]
    rw [MiddleFinite.R_empty Q B M N n θ Cq hempty]
    ring

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

end

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.Errors.MiddleDualBounds
section







/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/

noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

open MiddleFinite

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

theorem bilinear_error_middle_dual
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : Sieve.AllIndexNormalizedFamilyData Q) (core : D.bad = c)
    (hF : NumberField.IsTotallyComplex F)
    (W : ℝ → ℝ) (hW : Sieve.SieveWeight W) :
    ∃ Cq : ℝ, 1 ≤ Cq ∧ ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧
        ∀ (M N K δ : ℝ), 1 ≤ M → 1 ≤ N → 0 < δ → 1 ≤ K → K ≤ M →
        ∀ (d : Ideal (𝓞 F)) (hd0 : d ≠ ⊥) (hd : Squarefree d)
          (hdc : d ⊔ c = ⊤),
        1 ≤ (Ideal.absNorm d : ℝ) → (Ideal.absNorm d : ℝ) ≤ 2 * N →
        ∀ (g : Q.G) (lam : Ideal (𝓞 F) → ℂ),
        Function.support lam ⊆ (Sieve.paperShell F c N : Set (Ideal (𝓞 F))) →
        ∀ (B : ℝ) (unit : Bool), 1 ≤ B → B ≤ K → (unit = true → B = 1) →
        let C : Context Q := {
          D := D, core := core, hF := hF,
          M := M, N := N, K := K, δ := δ, W := W, hW := hW,
          d := d, hd0 := hd0, hd := hd, hdc := hdc, g := g, lam := lam }
        let n : ℝ := norm d
        let θ : ℝ := Real.rpow (M * N) δ
        let rhs : ℝ := Cε * Real.rpow (M * N * n) ε *
          Real.rpow (M * N) (C0 * δ) * (n * M / N) *
          MiddleFinite.R Q B M N n θ Cq * Sieve.energy F c N lam
        (‖E3 C B unit‖ ≤ rhs) ∧
        (∀ ρ : Ideal (𝓞 F) → ℂ,
          (∀ a ∈ C.reflectedRows B unit, ‖ρ a‖ ≤ 1) →
          ‖maskedE3 C B unit ρ‖ ≤ rhs) ∧
        (rectangles F B M N n θ Cq = ∅ →
          E3 C B unit = 0 ∧
          ∀ ρ : Ideal (𝓞 F) → ℂ,
            (∀ a ∈ C.reflectedRows B unit, ‖ρ a‖ ≤ 1) →
            maskedE3 C B unit ρ = 0) ∧
        (unit = true → ‖topE3 C‖ ≤ rhs ∧
          (rectangles F B M N n θ Cq = ∅ → topE3 C = 0)) := by
  obtain ⟨Cq, hCq, C0, hC0, h⟩ :=
    bilinear_middle_finite_application F c Q D core hF W hW
  refine ⟨Cq, hCq, C0, hC0, ?_⟩
  intro ε hε
  obtain ⟨Cε, hCε, hbound⟩ := h ε hε
  refine ⟨Cε, hCε, ?_⟩
  intro M N K δ hM hN hδ hK hKM d hd0 hd hdc hn hnN g lam hlam B unit hB hBK hu
  have hMN : 0 ≤ M * N := mul_nonneg (by linarith) (by linarith)
  have hpow : Real.rpow (Real.rpow (M * N) δ) C0 =
      Real.rpow (M * N) (C0 * δ) := by
    change ((M * N) ^ δ) ^ C0 = (M * N) ^ (C0 * δ)
    rw [← Real.rpow_mul hMN, mul_comm δ C0]
  simpa only [hpow] using
    hbound M N K δ hM hN hδ hK hKM d hd0 hd hdc hnN g lam hlam B unit hB hBK hu

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.SmallCutoffComparison
section







noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

private lemma squarefreeKernel_ne_bot {F : Type} [Field F] [NumberField F]
    {a : Ideal (𝓞 F)} (ha : a ≠ ⊥) : squarefreeKernel a ≠ ⊥ := by
  have h : squarefreeKernel a ≠ 0 := by
    rw [squarefreeKernel, if_neg ha, Finset.prod_ne_zero_iff]
    intro p hp
    have hp' : p ∈ UniqueFactorizationMonoid.normalizedFactors a :=
      UniqueFactorizationMonoid.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
    exact (UniqueFactorizationMonoid.prime_of_normalized_factor p hp').ne_zero
  rwa [Ideal.zero_eq_bot] at h

private lemma one_le_s {F : Type} [Field F] [NumberField F]
    {a : Ideal (𝓞 F)} (ha : a ≠ ⊥) : 1 ≤ s a := by
  have hz : Ideal.absNorm (squarefreeKernel a) ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr (squarefreeKernel_ne_bot ha)
  have h1 : 1 ≤ Ideal.absNorm (squarefreeKernel a) := Nat.one_le_iff_ne_zero.mpr hz
  unfold s
  exact_mod_cast h1

private lemma s_eq_one_iff {F : Type} [Field F] [NumberField F]
    {a : Ideal (𝓞 F)} : s a = 1 ↔ squarefreeKernel a = ⊤ := by
  unfold s
  rw [Nat.cast_eq_one, Ideal.absNorm_eq_one_iff]

private lemma prod_primes_eq_top {F : Type} [Field F] [NumberField F]
    {S : Finset (Ideal (𝓞 F))} (hS : ∀ p ∈ S, Prime p)
    (h : ∏ p ∈ S, p = ⊤) : S = ∅ := by
  by_contra hne
  obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hdvd : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem (fun q => q) hp
  rw [h] at hdvd
  exact (hS p hp).not_unit (isUnit_of_dvd_one (by simpa [Ideal.one_eq_top] using hdvd))

private lemma exists_sq_of_squarefreeKernel_eq_top {F : Type} [Field F] [NumberField F]
    {a : Ideal (𝓞 F)} (h : squarefreeKernel a = ⊤) : ∃ t, t ^ 2 = a := by
  by_cases ha : a = ⊥
  · exact ⟨⊥, by rw [ha]; simp⟩
  have ha0 : a ≠ 0 := by simpa [Ideal.zero_eq_bot] using ha
  set s := UniqueFactorizationMonoid.normalizedFactors a with hs
  have hker : (∏ p ∈ s.toFinset.filter (fun p => s.count p % 2 = 1), p) = ⊤ := by
    simpa [squarefreeKernel, if_neg ha, hs] using h
  have hS : ∀ p ∈ s.toFinset.filter (fun p => s.count p % 2 = 1), Prime p := by
    intro p hp
    exact UniqueFactorizationMonoid.prime_of_normalized_factor p
      (by rw [← hs]; exact UniqueFactorizationMonoid.mem_primeFactors.mp (Finset.mem_filter.mp hp).1)
  have hempty := prod_primes_eq_top hS hker
  have heven : ∀ p ∈ s.toFinset, s.count p % 2 = 0 := by
    intro p hp
    by_contra hc
    have : p ∈ s.toFinset.filter (fun p => s.count p % 2 = 1) := by
      rw [Finset.mem_filter]; exact ⟨hp, by omega⟩
    rw [hempty] at this
    exact absurd this (Finset.notMem_empty p)
  refine ⟨∏ p ∈ s.toFinset, p ^ (s.count p / 2), ?_⟩
  have h1 : a = ∏ p ∈ s.toFinset, p ^ (s.count p) := by
    rw [← Finset.prod_multiset_count]
    exact associated_iff_eq.mp
      (by simpa [hs] using (UniqueFactorizationMonoid.prod_normalizedFactors ha0).symm)
  rw [h1, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p hp
  have h2 : s.count p = 2 * (s.count p / 2) := by
    have := heven p hp
    omega
  rw [← pow_mul]
  congr 1
  omega

private lemma exists_weight_bound (W : ℝ → ℝ) (hW : SieveWeight W) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖W t‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1/2:ℝ)) (b := (5/2:ℝ))).exists_bound_of_continuousOn
    hW.smooth.continuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (1/2:ℝ) (5/2)
  · exact le_trans (hB t ht) (le_max_left _ _)
  · rw [hW.zero_outside t ht]; simp

def smallCutoffSquareRows (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (M : ℝ) : Finset (Ideal (𝓞 F)) :=
  (boundedNormIdeals F ((5 / 2) * M)).filter
    (fun a => a ≠ ⊥ ∧ a ⊔ c = ⊤ ∧ squarefreeKernel a = ⊤)

private lemma exists_squareRows_card_bound (F : Type) [Field F] [NumberField F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Ideal (𝓞 F)) (M : ℝ), 1 ≤ M →
      ((smallCutoffSquareRows F c M).card : ℝ) ≤ C * Real.sqrt M := by
  obtain ⟨C₀, hC₀, hglob, hfin⟩ := DedekindZetaZeroFree.LargeSieve.exists_ideal_count_bound_finset F
  refine ⟨C₀ * Real.sqrt (5/2), by positivity, ?_⟩
  intro c M hM
  set X : ℝ := Real.sqrt ((5/2) * M) with hX
  have hX1 : 1 ≤ X := by
    rw [hX]; apply Real.one_le_sqrt.mpr; nlinarith [hM]
  have hsub : smallCutoffSquareRows F c M
      ⊆ (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F X).image (fun t => t^2) := by
    intro a ha
    rw [smallCutoffSquareRows, Finset.mem_filter] at ha
    rcases ha with ⟨hain, hane, hac, hker⟩
    obtain ⟨t, ht⟩ := exists_sq_of_squarefreeKernel_eq_top hker
    rw [Finset.mem_image]
    refine ⟨t, ?_, ht⟩
    rw [DedekindZetaZeroFree.LargeSieve.mem_boundedNormIdeals]
    have hna : (Ideal.absNorm a : ℝ) ≤ (5/2)*M := by
      rw [DedekindZetaZeroFree.LargeSieve.mem_boundedNormIdeals] at hain; exact hain
    have hsqN : Ideal.absNorm (t^2) = Ideal.absNorm t * Ideal.absNorm t := by
      rw [sq]; exact map_mul Ideal.absNorm t t
    have hsq : (Ideal.absNorm t : ℝ) * (Ideal.absNorm t : ℝ) = (Ideal.absNorm a : ℝ) := by
      rw [← ht, hsqN]; push_cast; ring
    calc (Ideal.absNorm t : ℝ)
        = Real.sqrt ((Ideal.absNorm t : ℝ)^2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt ((5/2)*M) := Real.sqrt_le_sqrt (by nlinarith [hsq, hna])
      _ = X := hX.symm
  calc ((smallCutoffSquareRows F c M).card : ℝ)
      ≤ (((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F X).image (fun t => t^2)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F X).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
    _ ≤ C₀ * X := hglob X hX1
    _ = C₀ * Real.sqrt (5/2) * Real.sqrt M := by
        rw [hX, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5/2)]
        ring

theorem smallCutoff_T3_difference
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (M N K : ℝ) (hK : 0 < K) (hK1 : K < 1)
    (d : Ideal (𝓞 F)) (g : Q.G) (lam : Ideal (𝓞 F) → ℂ) :
    T3 F c Q W M N K d g lam - T3 F c Q W M N 1 d g lam =
      ∑ b1 ∈ paperShell F c N, ∑ b2 ∈ paperShell F c N,
        if b1 ⊔ b2 = d ∧ Q.cls b1 = g ∧ Q.cls b2 = g then
          lam b1 * (starRingEnd ℂ) (lam b2) *
            (∑ a ∈ smallCutoffSquareRows F c M,
              (W ((Ideal.absNorm a : ℝ) / M) : ℂ) *
                (Q.χ b1) a * (starRingEnd ℂ) ((Q.χ b2) a))
        else 0 := by
  have hrow : ∀ a ∈ DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5/2)*M),
      (a ≠ ⊥ ∧ a ⊔ c = ⊤ ∧ K < s a) ↔
      ((a ≠ ⊥ ∧ a ⊔ c = ⊤ ∧ 1 < s a) ∨ (a ≠ ⊥ ∧ a ⊔ c = ⊤ ∧ squarefreeKernel a = ⊤)) := by
    intro a ha
    constructor
    · rintro ⟨ha1, ha2, ha3⟩
      rcases lt_or_eq_of_le (one_le_s ha1) with h | h
      · exact Or.inl ⟨ha1, ha2, h⟩
      · exact Or.inr ⟨ha1, ha2, (s_eq_one_iff).mp h.symm⟩
    · rintro (⟨ha1, ha2, h⟩ | ⟨ha1, ha2, h⟩)
      · exact ⟨ha1, ha2, lt_trans hK1 h⟩
      · exact ⟨ha1, ha2, by rw [(s_eq_one_iff).mpr h]; exact hK1⟩
  have hA : kernelRows F c M K = kernelRows F c M 1 ∪ smallCutoffSquareRows F c M := by
    unfold kernelRows smallCutoffSquareRows
    rw [← Finset.filter_or]
    exact Finset.filter_congr hrow
  have hdisj : Disjoint (kernelRows F c M 1) (smallCutoffSquareRows F c M) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rw [kernelRows, Finset.mem_filter] at ha1
    rw [smallCutoffSquareRows, Finset.mem_filter] at ha2
    have h1 : 1 < s a := ha1.2.2.2
    have h2 : squarefreeKernel a = ⊤ := ha2.2.2.2
    rw [(s_eq_one_iff).mpr h2] at h1
    exact lt_irrefl 1 h1
  unfold T3
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b1 hb1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b2 hb2
  by_cases h : (b1 ⊔ b2 = d ∧ Q.cls b1 = g ∧ Q.cls b2 = g)
  · rw [if_pos h, if_pos h, if_pos h]
    rw [hA, Finset.sum_union hdisj]
    ring
  · rw [if_neg h, if_neg h, if_neg h]
    ring

theorem smallCutoff_T3_comparison
    (F : Type) [Field F] [NumberField F]
    (W : ℝ → ℝ) (hW : SieveWeight W) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
        (M N K : ℝ), 1 ≤ M → 1 ≤ N → 0 < K → K < 1 →
      ∀ (d : Ideal (𝓞 F)) (g : Q.G) (lam : Ideal (𝓞 F) → ℂ),
        ‖T3 F c Q W M N K d g lam - T3 F c Q W M N 1 d g lam‖ ≤
            C * Real.sqrt M * N * energy F c N lam := by
  obtain ⟨C₀, hC₀, hglob, hfin⟩ := DedekindZetaZeroFree.LargeSieve.exists_ideal_count_bound_finset F
  obtain ⟨B, hBnn, hB⟩ := exists_weight_bound W hW
  obtain ⟨Cs, hCsnn, hCs⟩ := exists_squareRows_card_bound F
  refine ⟨B * Cs * (C₀ * 2), by positivity, ?_⟩
  intro c Q M N K hM hN hK hK1 d g lam
  rw [smallCutoff_T3_difference F c Q W M N K hK hK1 d g lam]
  set S := smallCutoffSquareRows F c M with hSdef
  set sh := paperShell F c N with hshdef
  have hinner : ∀ b1 ∈ sh, ∀ b2 ∈ sh,
      ‖∑ a ∈ S, (W ((Ideal.absNorm a : ℝ) / M) : ℂ) * (Q.χ b1) a *
          (starRingEnd ℂ) ((Q.χ b2) a)‖ ≤ B * (S.card : ℝ) := by
    intro b1 hb1 b2 hb2
    have hb1sf : Squarefree b1 := ((mem_paperShell F c N b1).mp hb1).1
    have hb1c : b1 ⊔ c = ⊤ := ((mem_paperShell F c N b1).mp hb1).2.1
    have hb2sf : Squarefree b2 := ((mem_paperShell F c N b2).mp hb2).1
    have hb2c : b2 ⊔ c = ⊤ := ((mem_paperShell F c N b2).mp hb2).2.1
    calc ‖∑ a ∈ S, (W ((Ideal.absNorm a : ℝ) / M) : ℂ) * (Q.χ b1) a *
            (starRingEnd ℂ) ((Q.χ b2) a)‖
        ≤ ∑ a ∈ S, ‖(W ((Ideal.absNorm a : ℝ) / M) : ℂ) * (Q.χ b1) a *
            (starRingEnd ℂ) ((Q.χ b2) a)‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ S, B := by
          apply Finset.sum_le_sum
          intro a _
          have hWle : ‖(W ((Ideal.absNorm a : ℝ) / M) : ℂ)‖ ≤ B := by
            simpa [Complex.norm_real, Real.norm_eq_abs] using hB _
          have hχ1 : ‖(Q.χ b1) a‖ ≤ 1 := quadraticFamily_norm_le_one Q hb1sf hb1c a
          have hχ2 : ‖(Q.χ b2) a‖ ≤ 1 := quadraticFamily_norm_le_one Q hb2sf hb2c a
          calc ‖(W ((Ideal.absNorm a : ℝ) / M) : ℂ) * (Q.χ b1) a *
                  (starRingEnd ℂ) ((Q.χ b2) a)‖
              = ‖(W ((Ideal.absNorm a : ℝ) / M) : ℂ)‖ * ‖(Q.χ b1) a‖ *
                  ‖(starRingEnd ℂ) ((Q.χ b2) a)‖ := by rw [norm_mul, norm_mul]
            _ = ‖(W ((Ideal.absNorm a : ℝ) / M) : ℂ)‖ * ‖(Q.χ b1) a‖ *
                  ‖(Q.χ b2) a‖ := by rw [Complex.norm_conj]
            _ ≤ B * 1 * 1 := by gcongr
            _ = B := by ring
      _ = B * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hfac : (∑ b1 ∈ sh, ∑ b2 ∈ sh, ‖lam b1‖ * ‖lam b2‖ * (B * (S.card : ℝ)))
      = (B * (S.card : ℝ)) * (∑ b ∈ sh, ‖lam b‖) * (∑ b ∈ sh, ‖lam b‖) := by
    have h1 : ∀ b1, (∑ b2 ∈ sh, ‖lam b1‖ * ‖lam b2‖ * (B * (S.card : ℝ)))
        = ‖lam b1‖ * (∑ b2 ∈ sh, ‖lam b2‖) * (B * (S.card : ℝ)) := by
      intro b1
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    calc ∑ b1 ∈ sh, ∑ b2 ∈ sh, ‖lam b1‖ * ‖lam b2‖ * (B * (S.card : ℝ))
        = ∑ b1 ∈ sh, ‖lam b1‖ * (∑ b2 ∈ sh, ‖lam b2‖) * (B * (S.card : ℝ)) := by
          apply Finset.sum_congr rfl; intro b1 _; exact h1 b1
      _ = (B * (S.card : ℝ)) * (∑ b ∈ sh, ‖lam b‖) * (∑ b ∈ sh, ‖lam b‖) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          ring
  have hCS : (∑ b ∈ sh, ‖lam b‖) ^ 2 ≤ (sh.card : ℝ) * energy F c N lam := by
    have h := sq_sum_le_card_mul_sum_sq (s := sh) (f := fun b => ‖lam b‖)
    simpa [energy, hshdef] using h
  have hSbound : (S.card : ℝ) ≤ Cs * Real.sqrt M := hCs c M hM
  have hshbound : (sh.card : ℝ) ≤ C₀ * (2 * N) := by
    have := hfin (2*N) (by linarith) (paperShell F c N)
      (fun b hb => ((mem_paperShell F c N b).mp hb).2.2.2)
    simpa [hshdef] using this
  have hstep : ‖∑ b1 ∈ sh, ∑ b2 ∈ sh, (if b1 ⊔ b2 = d ∧ Q.cls b1 = g ∧ Q.cls b2 = g
        then lam b1 * (starRingEnd ℂ) (lam b2) *
          (∑ a ∈ S, (W ((Ideal.absNorm a : ℝ) / M) : ℂ) * (Q.χ b1) a *
            (starRingEnd ℂ) ((Q.χ b2) a))
        else 0)‖
      ≤ (B * (S.card : ℝ)) * (∑ b ∈ sh, ‖lam b‖) * (∑ b ∈ sh, ‖lam b‖) := by
    calc ‖∑ b1 ∈ sh, ∑ b2 ∈ sh, (if b1 ⊔ b2 = d ∧ Q.cls b1 = g ∧ Q.cls b2 = g
          then lam b1 * (starRingEnd ℂ) (lam b2) *
            (∑ a ∈ S, (W ((Ideal.absNorm a : ℝ) / M) : ℂ) * (Q.χ b1) a *
              (starRingEnd ℂ) ((Q.χ b2) a))
          else 0)‖
        ≤ ∑ b1 ∈ sh, ‖∑ b2 ∈ sh, (if b1 ⊔ b2 = d ∧ Q.cls b1 = g ∧ Q.cls b2 = g
            then lam b1 * (starRingEnd ℂ) (lam b2) *
              (∑ a ∈ S, (W ((Ideal.absNorm a : ℝ) / M) : ℂ) * (Q.χ b1) a *
                (starRingEnd ℂ) ((Q.χ b2) a))
            else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ b1 ∈ sh, ∑ b2 ∈ sh, ‖(if b1 ⊔ b2 = d ∧ Q.cls b1 = g ∧ Q.cls b2 = g
            then lam b1 * (starRingEnd ℂ) (lam b2) *
              (∑ a ∈ S, (W ((Ideal.absNorm a : ℝ) / M) : ℂ) * (Q.χ b1) a *
                (starRingEnd ℂ) ((Q.χ b2) a))
            else 0)‖ := by
          apply Finset.sum_le_sum; intro b1 _; exact norm_sum_le _ _
      _ ≤ ∑ b1 ∈ sh, ∑ b2 ∈ sh, ‖lam b1‖ * ‖lam b2‖ * (B * (S.card : ℝ)) := by
          apply Finset.sum_le_sum; intro b1 hb1
          apply Finset.sum_le_sum; intro b2 hb2
          have hite : ‖(if b1 ⊔ b2 = d ∧ Q.cls b1 = g ∧ Q.cls b2 = g
              then lam b1 * (starRingEnd ℂ) (lam b2) *
                (∑ a ∈ S, (W ((Ideal.absNorm a : ℝ) / M) : ℂ) * (Q.χ b1) a *
                  (starRingEnd ℂ) ((Q.χ b2) a))
              else 0)‖
              ≤ ‖lam b1 * (starRingEnd ℂ) (lam b2) *
                (∑ a ∈ S, (W ((Ideal.absNorm a : ℝ) / M) : ℂ) * (Q.χ b1) a *
                  (starRingEnd ℂ) ((Q.χ b2) a))‖ := by
            split_ifs with h
            · rfl
            · rw [norm_zero]; exact norm_nonneg _
          have hF1 : ‖lam b1 * (starRingEnd ℂ) (lam b2) *
                (∑ a ∈ S, (W ((Ideal.absNorm a : ℝ) / M) : ℂ) * (Q.χ b1) a *
                  (starRingEnd ℂ) ((Q.χ b2) a))‖
              ≤ ‖lam b1‖ * ‖lam b2‖ * (B * (S.card : ℝ)) := by
            calc ‖lam b1 * (starRingEnd ℂ) (lam b2) *
                    (∑ a ∈ S, (W ((Ideal.absNorm a : ℝ) / M) : ℂ) * (Q.χ b1) a *
                      (starRingEnd ℂ) ((Q.χ b2) a))‖
                = ‖lam b1‖ * ‖(starRingEnd ℂ) (lam b2)‖ *
                    ‖(∑ a ∈ S, (W ((Ideal.absNorm a : ℝ) / M) : ℂ) * (Q.χ b1) a *
                      (starRingEnd ℂ) ((Q.χ b2) a))‖ := by rw [norm_mul, norm_mul]
              _ = ‖lam b1‖ * ‖lam b2‖ *
                    ‖(∑ a ∈ S, (W ((Ideal.absNorm a : ℝ) / M) : ℂ) * (Q.χ b1) a *
                      (starRingEnd ℂ) ((Q.χ b2) a))‖ := by rw [Complex.norm_conj]
              _ ≤ ‖lam b1‖ * ‖lam b2‖ * (B * (S.card : ℝ)) := by
                  gcongr
                  exact hinner b1 hb1 b2 hb2
          exact le_trans hite hF1
      _ = (B * (S.card : ℝ)) * (∑ b ∈ sh, ‖lam b‖) * (∑ b ∈ sh, ‖lam b‖) := hfac
  calc ‖∑ b1 ∈ sh, ∑ b2 ∈ sh, (if b1 ⊔ b2 = d ∧ Q.cls b1 = g ∧ Q.cls b2 = g
        then lam b1 * (starRingEnd ℂ) (lam b2) *
          (∑ a ∈ S, (W ((Ideal.absNorm a : ℝ) / M) : ℂ) * (Q.χ b1) a *
            (starRingEnd ℂ) ((Q.χ b2) a))
        else 0)‖
      ≤ (B * (S.card : ℝ)) * (∑ b ∈ sh, ‖lam b‖) * (∑ b ∈ sh, ‖lam b‖) := hstep
    _ = (B * (S.card : ℝ)) * (∑ b ∈ sh, ‖lam b‖)^2 := by ring
    _ ≤ (B * (S.card : ℝ)) * ((sh.card : ℝ) * energy F c N lam) := by
        apply mul_le_mul_of_nonneg_left hCS
        exact mul_nonneg hBnn (Nat.cast_nonneg _)
    _ ≤ (B * (Cs * Real.sqrt M)) * ((C₀ * (2*N)) * energy F c N lam) := by
        have hEnn : 0 ≤ energy F c N lam := by
          unfold energy; exact Finset.sum_nonneg (fun b _ => by positivity)
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hSbound hBnn
        · exact mul_le_mul_of_nonneg_right hshbound hEnn
        · exact mul_nonneg (Nat.cast_nonneg _) hEnn
        · exact mul_nonneg hBnn (mul_nonneg hCsnn (Real.sqrt_nonneg _))
    _ = B * Cs * (C₀ * 2) * Real.sqrt M * N * energy F c N lam := by ring

theorem smallCutoff_B3_comparison
    (F : Type) [Field F] [NumberField F]
    (W : ℝ → ℝ) (hW : SieveWeight W) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
        (M N K : ℝ), 1 ≤ M → 1 ≤ N → 0 < K → K < 1 →
      ∀ d : Ideal (𝓞 F),
          B3 F c Q W M N K d ≤ B3 F c Q W M N 1 d + C * Real.sqrt M * N := by
  obtain ⟨C₁, hC₁, hT3⟩ := smallCutoff_T3_comparison F W hW
  refine ⟨C₁, hC₁, ?_⟩
  intro c Q M N K hM hN hK hK1 d
  have hCnn : 0 ≤ C₁ * Real.sqrt M * N :=
    mul_nonneg (mul_nonneg hC₁ (Real.sqrt_nonneg M)) (by linarith)
  rw [show B3 F c Q W M N K d = sSup ({0} ∪ {x : ℝ | ∃ (g : Q.G) (lam : Ideal (𝓞 F) → ℂ),
      energy F c N lam ≤ 1 ∧ x = ‖T3 F c Q W M N K d g lam‖}) from rfl]
  apply csSup_le
  · exact ⟨0, Or.inl rfl⟩
  · intro x hx
    rcases hx with hx0 | ⟨g, lam, hen, rfl⟩
    · rw [Set.mem_singleton_iff] at hx0; rw [hx0]
      have := B3_nonneg Q W M N 1 d
      linarith
    · have hsplit : ‖T3 F c Q W M N K d g lam‖ ≤
          B3 F c Q W M N 1 d + C₁ * Real.sqrt M * N := by
        have hdecomp : T3 F c Q W M N K d g lam
            = T3 F c Q W M N 1 d g lam +
              (T3 F c Q W M N K d g lam - T3 F c Q W M N 1 d g lam) := by ring
        calc ‖T3 F c Q W M N K d g lam‖
            = ‖T3 F c Q W M N 1 d g lam +
                (T3 F c Q W M N K d g lam - T3 F c Q W M N 1 d g lam)‖ := by
                conv_lhs => rw [hdecomp]
          _ ≤ ‖T3 F c Q W M N 1 d g lam‖ +
                ‖T3 F c Q W M N K d g lam - T3 F c Q W M N 1 d g lam‖ := norm_add_le _ _
          _ ≤ B3 F c Q W M N 1 d * energy F c N lam +
                C₁ * Real.sqrt M * N * energy F c N lam :=
              add_le_add (norm_T3_le_B3_mul_energy Q W M N 1 d g lam)
                (hT3 c Q M N K hM hN hK hK1 d g lam)
          _ ≤ B3 F c Q W M N 1 d + C₁ * Real.sqrt M * N := by
              have hb : 0 ≤ B3 F c Q W M N 1 d := B3_nonneg Q W M N 1 d
              have h1 : B3 F c Q W M N 1 d * energy F c N lam ≤ B3 F c Q W M N 1 d :=
                mul_le_of_le_one_right hb hen
              have h2 : C₁ * Real.sqrt M * N * energy F c N lam ≤ C₁ * Real.sqrt M * N :=
                mul_le_of_le_one_right hCnn hen
              linarith
      exact hsplit

def smallCutoffEnvelope (α M N K : ℝ) : ℝ :=
  M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) + Real.sqrt (M / K) * N

theorem smallCutoff_range_bridge
    (ε M N K : ℝ) (hε : 0 < ε) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hK : 0 < K) (hK1 : K < 1)
    (hlower : (N ^ (2 : ℕ) / M) * Real.rpow (M * N) ε ≤ K)
    (hupper : K ≤ M * Real.rpow (M * N) (-ε)) :
    (N ^ (2 : ℕ) / M) * Real.rpow (M * N) ε ≤ 1 ∧
      1 ≤ M * Real.rpow (M * N) (-ε) := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hMNpos : 0 < M * N := mul_pos hM0 hN0
  have hRpos : 0 < Real.rpow (M * N) ε := Real.rpow_pos_of_pos hMNpos ε
  have hN2pos : 0 < N ^ (2:ℕ) := by positivity
  have hApos : 0 < (N ^ (2:ℕ) / M) * Real.rpow (M*N) ε :=
    mul_pos (div_pos hN2pos hM0) hRpos
  have hAle1 : (N ^ (2:ℕ) / M) * Real.rpow (M*N) ε ≤ 1 := le_trans hlower (le_of_lt hK1)
  constructor
  · exact hAle1
  · have hN2ge1 : (1:ℝ) ≤ N ^ (2:ℕ) := by nlinarith [hN, sq_nonneg N]
    have hneg : (M*N).rpow (-ε) = ((M*N).rpow ε)⁻¹ := Real.rpow_neg hMNpos.le ε
    have hkey : M * Real.rpow (M*N) (-ε)
        = N^(2:ℕ) / ((N^(2:ℕ)/M) * Real.rpow (M*N) ε) := by
      rw [hneg]; field_simp
    rw [hkey]
    have hden : N^(2:ℕ) / ((N^(2:ℕ)/M) * Real.rpow (M*N) ε) ≥ N^(2:ℕ) := by
      rw [ge_iff_le, le_div_iff₀ hApos]
      nlinarith [hN2pos, hAle1]
    linarith

theorem smallCutoff_envelope_comparison
    (α M N K : ℝ) (hα : 1 ≤ α) (hα2 : α ≤ 2)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hK : 0 < K) (hK1 : K < 1) :
    smallCutoffEnvelope α M N 1 ≤ 2 * smallCutoffEnvelope α M N K ∧
      Real.sqrt M * N ≤ smallCutoffEnvelope α M N K := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hsMnn : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
  have hMK : M ≤ M / K := by rw [le_div_iff₀ hK]; nlinarith [hM0, hK1, hK]
  have hsM_le : Real.sqrt M ≤ Real.sqrt (M/K) := Real.sqrt_le_sqrt hMK
  have hsMKnn : 0 ≤ Real.sqrt (M/K) := Real.sqrt_nonneg _
  have hr : 0 ≤ Real.rpow K (α - 1/2) := Real.rpow_nonneg hK.le _
  have h2N : 1 + N ≤ 2*N := by linarith
  have hterm : Real.sqrt M + Real.sqrt M * N ≤ 2 * Real.sqrt (M/K) * N := by
    calc Real.sqrt M + Real.sqrt M * N = Real.sqrt M * (1+N) := by ring
      _ ≤ Real.sqrt M * (2*N) := mul_le_mul_of_nonneg_left h2N hsMnn
      _ ≤ 2 * Real.sqrt (M/K) * N := by nlinarith [hsM_le, hsMnn, hsMKnn, hN]
  have h1 : smallCutoffEnvelope α M N 1 = M + N + Real.sqrt M + Real.sqrt M * N := by
    simp [smallCutoffEnvelope]
  constructor
  · rw [h1]
    unfold smallCutoffEnvelope
    nlinarith [hterm, hr, hsMKnn, hN, hM0]
  · unfold smallCutoffEnvelope
    nlinarith [hsM_le, hsMnn, hsMKnn, hr, hN, hM0]

theorem smallCutoff_B3_bottom
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (M N K : ℝ) :
    B3 F c Q W M N K ⊥ = 0 := by
  apply le_antisymm
  · unfold B3
    apply csSup_le
    · exact ⟨0, Or.inl rfl⟩
    · intro x hx
      rcases hx with hx0 | ⟨g, lam, _, rfl⟩
      · rw [Set.mem_singleton_iff] at hx0; rw [hx0]
      · have hT : T3 F c Q W M N K ⊥ g lam = 0 := by
          unfold T3
          apply Finset.sum_eq_zero
          intro b1 hb1
          apply Finset.sum_eq_zero
          intro b2 hb2
          rw [if_neg]
          rintro ⟨hsup, -, -⟩
          have hb1ne : b1 ≠ ⊥ :=
            SquarefreeGcd.ne_bot_of_squarefree ((mem_paperShell F c N b1).mp hb1).1
          exact hb1ne (sup_eq_bot_iff.mp hsup).1
        rw [hT]; simp
  · exact B3_nonneg Q W M N K ⊥

theorem smallCutoff_extend_bound
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (hW : SieveWeight W)
    (α ε A : ℝ) (hα : 1 ≤ α) (hα2 : α ≤ 2) (hε : 0 < ε) (hA : 0 ≤ A)
    (hatOne : ∀ (M N : ℝ), 1 ≤ M → 1 ≤ N →
      (N ^ (2 : ℕ) / M) * Real.rpow (M * N) ε ≤ 1 →
      1 ≤ M * Real.rpow (M * N) (-ε) →
      ∀ d : Ideal (𝓞 F), d ≠ ⊥ →
        B3 F c Q W M N 1 d ≤
          A * (Ideal.absNorm d : ℝ) ^ (4 : ℕ) * Real.rpow (M * N) ε *
            smallCutoffEnvelope α M N 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (M N K : ℝ), 1 ≤ M → 1 ≤ N → 0 < K → K < 1 →
      (N ^ (2 : ℕ) / M) * Real.rpow (M * N) ε ≤ K →
      K ≤ M * Real.rpow (M * N) (-ε) →
      ∀ d : Ideal (𝓞 F), d ≠ ⊥ →
        B3 F c Q W M N K d ≤
          C * (Ideal.absNorm d : ℝ) ^ (4 : ℕ) * Real.rpow (M * N) ε *
            smallCutoffEnvelope α M N K := by
  obtain ⟨Cb, hCb, hB3⟩ := smallCutoff_B3_comparison F W hW
  refine ⟨2*A + Cb, by linarith, ?_⟩
  intro M N K hM hN hK hK1 hl hu d hd
  have hbr := smallCutoff_range_bridge ε M N K hε hM hN hK hK1 hl hu
  have hb1 := hB3 c Q M N K hM hN hK hK1 d
  have hhat := hatOne M N hM hN hbr.1 hbr.2 d hd
  have henv := smallCutoff_envelope_comparison α M N K hα hα2 hM hN hK hK1
  have hNd : (1:ℝ) ≤ (Ideal.absNorm d : ℝ) := by
    have hz : Ideal.absNorm d ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hd
    have h1 : 1 ≤ Ideal.absNorm d := Nat.one_le_iff_ne_zero.mpr hz
    exact_mod_cast h1
  have hMN0 : 0 ≤ M * N := by nlinarith [hM, hN]
  have hMN : (1:ℝ) ≤ Real.rpow (M * N) ε := Real.one_le_rpow (by nlinarith [hM, hN]) hε.le
  have hNd4 : (1:ℝ) ≤ (Ideal.absNorm d : ℝ) ^ (4:ℕ) := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hNd 4
    simpa using this
  have hprod : (1:ℝ) ≤ (Ideal.absNorm d : ℝ) ^ (4:ℕ) * Real.rpow (M * N) ε := by
    have := mul_le_mul hNd4 hMN (by norm_num : (0:ℝ) ≤ 1)
      (by positivity : (0:ℝ) ≤ (Ideal.absNorm d : ℝ) ^ (4:ℕ))
    simpa using this
  have hEnvKnn : 0 ≤ smallCutoffEnvelope α M N K := by
    unfold smallCutoffEnvelope
    have h1 : 0 ≤ M := by linarith
    have h2 : 0 ≤ N := by linarith
    have h3 : 0 ≤ Real.sqrt M * Real.rpow K (α - 1/2) :=
      mul_nonneg (Real.sqrt_nonneg M) (Real.rpow_nonneg hK.le _)
    have h4 : 0 ≤ Real.sqrt (M/K) * N := mul_nonneg (Real.sqrt_nonneg _) h2
    linarith
  have hAenv : 0 ≤ A * (Ideal.absNorm d : ℝ) ^ (4:ℕ) * Real.rpow (M * N) ε :=
    mul_nonneg (mul_nonneg hA (by positivity)) (Real.rpow_nonneg hMN0 _)
  calc B3 F c Q W M N K d
      ≤ B3 F c Q W M N 1 d + Cb * Real.sqrt M * N := hb1
    _ ≤ A * (Ideal.absNorm d : ℝ) ^ (4:ℕ) * Real.rpow (M * N) ε *
          smallCutoffEnvelope α M N 1 + Cb * Real.sqrt M * N := by linarith [hhat]
    _ ≤ A * (Ideal.absNorm d : ℝ) ^ (4:ℕ) * Real.rpow (M * N) ε *
          smallCutoffEnvelope α M N 1 + Cb * smallCutoffEnvelope α M N K := by
        have hCbN : Cb * Real.sqrt M * N ≤ Cb * smallCutoffEnvelope α M N K := by
          have := mul_le_mul_of_nonneg_left henv.2 hCb
          simpa [mul_assoc] using this
        linarith [hCbN]
    _ ≤ A * (Ideal.absNorm d : ℝ) ^ (4:ℕ) * Real.rpow (M * N) ε *
          (2 * smallCutoffEnvelope α M N K) + Cb * smallCutoffEnvelope α M N K := by
        have hterm : A * (Ideal.absNorm d : ℝ) ^ (4:ℕ) * Real.rpow (M * N) ε *
              smallCutoffEnvelope α M N 1
            ≤ A * (Ideal.absNorm d : ℝ) ^ (4:ℕ) * Real.rpow (M * N) ε *
              (2 * smallCutoffEnvelope α M N K) :=
          mul_le_mul_of_nonneg_left henv.1 hAenv
        linarith [hterm]
    _ ≤ (2*A + Cb) * (Ideal.absNorm d : ℝ) ^ (4:ℕ) * Real.rpow (M * N) ε *
          smallCutoffEnvelope α M N K := by
        have hCb_le : Cb ≤ Cb * ((Ideal.absNorm d : ℝ) ^ (4:ℕ) * Real.rpow (M * N) ε) := by
          have := mul_le_mul_of_nonneg_left hprod hCb
          simpa using this
        have h2 : Cb * smallCutoffEnvelope α M N K ≤
            Cb * ((Ideal.absNorm d : ℝ) ^ (4:ℕ) * Real.rpow (M * N) ε) *
              smallCutoffEnvelope α M N K :=
          mul_le_mul_of_nonneg_right hCb_le hEnvKnn
        nlinarith [h2, hAenv, hEnvKnn]

end DedekindZetaZeroFree.LargeSieve.Sieve

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.WeightedIdealSectorGcdBound
section







noncomputable section
namespace DedekindZetaZeroFree.LargeSieve.Sieve.CoreCoefficient
open scoped NumberField Classical

theorem sector_gcd_bound
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (hW : SieveWeight W)
    (M N K : ℝ) (lam : Ideal (𝓞 F) → ℂ)
    (pool : Finset (Ideal (𝓞 F)))
    (hpool : ∀ b1 ∈ paperShell F c N, ∀ b2 ∈ paperShell F c N, b1 ⊔ b2 ∈ pool) :
    letI : Finite Q.G := Q.instFinite
    letI : Fintype Q.G := Fintype.ofFinite Q.G
    Q2 F c Q W M N K lam ≤ (Fintype.card Q.G : ℝ) *
      ∑ g, ∑ d ∈ pool, ‖T3 F c Q W M N K d g lam‖ := by
  letI : Finite Q.G := Q.instFinite
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  let R := ↥(kernelRows F c M K)
  let L := ↥(paperShell F c N)
  let w : R → NNReal := fun a => NNReal.mk (W ((Ideal.absNorm (a : Ideal (𝓞 F)) : ℝ) / M)) (hW.nonneg _)
  let A : R → L → ℂ := fun a b => (Q.χ (b : Ideal (𝓞 F))) (a : Ideal (𝓞 F))
  let sector : L → Q.G := fun b => Q.cls b
  let label : L → L → Ideal (𝓞 F) := fun b1 b2 => (b1 : Ideal (𝓞 F)) ⊔ b2
  let x : L → ℂ := fun b => lam b
  have h := DedekindZetaZeroFree.LargeSieve.Vendor.GcdReduction.weighted_energy_le_sector_gcd_blocks
    w A sector label x pool (fun b1 b2 => hpool b1 b1.property b2 b2.property)
  have hb : ∀ g d, DedekindZetaZeroFree.LargeSieve.Vendor.GcdReduction.gcdBlock w A sector label x g d =
      T3 F c Q W M N K d g lam := by
    intro g d
    unfold DedekindZetaZeroFree.LargeSieve.Vendor.GcdReduction.gcdBlock T3
    rw [← Finset.sum_coe_sort (paperShell F c N)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b1 hb1
    rw [← Finset.sum_coe_sort (paperShell F c N)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b2 hb2
    dsimp only [w, A, sector, label, x]
    by_cases hc : (b1 : Ideal (𝓞 F)) ⊔ (b2 : Ideal (𝓞 F)) = d ∧
        Q.cls b1 = g ∧ Q.cls b2 = g
    · have hc' : Q.cls b1 = g ∧ Q.cls b2 = g ∧
          (b1 : Ideal (𝓞 F)) ⊔ (b2 : Ideal (𝓞 F)) = d := ⟨hc.2.1, hc.2.2, hc.1⟩
      simp only [hc', hc, if_true, true_and]
      simp only [NNReal.coe_mk]
      rw [← Finset.sum_coe_sort (kernelRows F c M K)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      simp only [map_mul, starRingEnd_apply, star_mul]
      ring
    · have hc' : ¬(Q.cls b1 = g ∧ Q.cls b2 = g ∧
          (b1 : Ideal (𝓞 F)) ⊔ (b2 : Ideal (𝓞 F)) = d) :=
        fun hh => hc ⟨hh.2.2, hh.1, hh.2.1⟩
      simp only [hc', hc, if_false, Finset.sum_const_zero]
  simp only [hb] at h
  have hform : (∑ r, (w r : ℝ) * ‖∑ l, A r l * x l‖ ^ 2) = Q2 F c Q W M N K lam := by
    unfold Q2 rowSum
    rw [← Finset.sum_coe_sort (kernelRows F c M K)]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.sum_coe_sort (paperShell F c N)]
    simp only [w, A, x, NNReal.coe_mk, mul_comm]
    rfl
  rw [hform] at h
  exact h

end DedekindZetaZeroFree.LargeSieve.Sieve.CoreCoefficient

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.ConductorControlledRestriction
section







namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical
open DedekindZetaZeroFree

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}

def CoreGood (Q : QuadraticHeckeFamily F c) : Prop :=
  ∀ a, Squarefree a → a ⊔ c = ⊤ → a ∣ Q.cond a ∧ Q.cond a ∣ a * c

theorem coprime_original {q a : Ideal (𝓞 F)} (hcq : c ∣ q)
    (haq : a ⊔ q = ⊤) : a ⊔ c = ⊤ := by
  rw [eq_top_iff, ← haq]
  exact sup_le_sup_left (Ideal.dvd_iff_le.mp hcq) a

def restrictFamily (Q : QuadraticHeckeFamily F c) (q : Ideal (𝓞 F))
    (hcq : c ∣ q) : QuadraticHeckeFamily F q where
  cond := Q.cond
  χ := Q.χ
  primitive := fun a ha haq => Q.primitive a ha (coprime_original hcq haq)
  quadratic := fun a b ha haq => Q.quadratic a b ha (coprime_original hcq haq)
  G := Q.G
  instGroup := Q.instGroup
  instFinite := Q.instFinite
  cls := Q.cls
  cls_top := Q.cls_top
  cls_mul := fun a b haq hbq =>
    Q.cls_mul a b (coprime_original hcq haq) (coprime_original hcq hbq)
  C := Q.C
  C_sq := Q.C_sq
  reciprocity := fun a b ha haq hb hbq hab =>
    Q.reciprocity a b ha (coprime_original hcq haq) hb (coprime_original hcq hbq) hab
  product_primitive := fun a b ha haq hb hbq hab hcls =>
    Q.product_primitive a b ha (coprime_original hcq haq) hb
      (coprime_original hcq hbq) hab hcls

@[simp] theorem restrictFamily_cond (Q : QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hcq : c ∣ q) (a : Ideal (𝓞 F)) :
    (restrictFamily Q q hcq).cond a = Q.cond a := rfl

@[simp] theorem restrictFamily_χ (Q : QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hcq : c ∣ q) (a : Ideal (𝓞 F)) :
    (restrictFamily Q q hcq).χ a = Q.χ a := rfl

@[simp] theorem restrictFamily_G (Q : QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hcq : c ∣ q) :
    (restrictFamily Q q hcq).G = Q.G := rfl

@[simp] theorem restrictFamily_instGroup (Q : QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hcq : c ∣ q) :
    (restrictFamily Q q hcq).instGroup = Q.instGroup := rfl

@[simp] theorem restrictFamily_instFinite (Q : QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hcq : c ∣ q) :
    (restrictFamily Q q hcq).instFinite = Q.instFinite := rfl

@[simp] theorem restrictFamily_cls (Q : QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hcq : c ∣ q) (a : Ideal (𝓞 F)) :
    (restrictFamily Q q hcq).cls a = Q.cls a := rfl

@[simp] theorem restrictFamily_C (Q : QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hcq : c ∣ q) (g h : Q.G) :
    (restrictFamily Q q hcq).C g h = Q.C g h := rfl

theorem exists_coreGood_restrictFamily (hc : c ≠ ⊥)
    (Q : QuadraticHeckeFamily F c) :
    ∃ q : Ideal (𝓞 F), q ≠ ⊥ ∧ ∃ hcq : c ∣ q,
      (∀ a : Ideal (𝓞 F), Squarefree a → a ⊔ c = ⊤ →
        Q.cond a ∣ a * q ∧ a ∣ Q.cond a * q) ∧
      CoreGood (restrictFamily Q q hcq) := by
  obtain ⟨q, hq, hcq, H, hcore, _⟩ := allIndexConductorControl hc Q
  refine ⟨q, hq, hcq, H, ?_⟩
  intro a ha haq
  exact ⟨hcore a ha haq, (H a ha (coprime_original hcq haq)).1⟩

def CoreGood.allIndexNormalizedFamilyData {Q : QuadraticHeckeFamily F c}
    (hQ : CoreGood Q) (hc : c ≠ ⊥) : AllIndexNormalizedFamilyData Q where
  bad := c
  bad_ne_bot := hc
  original_dvd_bad := dvd_refl c
  index_dvd_conductor := fun a ha hac => (hQ a ha hac).1
  conductor_dvd_index_bad := fun a ha hac => (hQ a ha hac).2
  original_ne_bot := hc
  all_conductor_dvd := fun a ha hac => (hQ a ha hac).2
  all_index_dvd := fun a ha hac => dvd_mul_of_dvd_left (hQ a ha hac).1 c

abbrev CoreGood.allIndexData {Q : QuadraticHeckeFamily F c}
    (hQ : CoreGood Q) (hc : c ≠ ⊥) : AllIndexNormalizedFamilyData Q :=
  hQ.allIndexNormalizedFamilyData hc

@[simp] theorem CoreGood.allIndexNormalizedFamilyData_bad
    {Q : QuadraticHeckeFamily F c} (hQ : CoreGood Q) (hc : c ≠ ⊥) :
    (hQ.allIndexNormalizedFamilyData hc).bad = c := rfl

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.CoreGcdRestriction
section







noncomputable section
namespace DedekindZetaZeroFree.LargeSieve.Sieve.CoreCoefficient
open scoped NumberField Classical

theorem gcdPairTransport
    {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
    {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (hGood : CoreGood Q) (hc : c ≠ ⊥) :
    GcdPairTransport Q c := by
  intro d u v hd hu hv hdsf husf hvsf hdusf hdvsf hduc hdvc huv hduv hcls a ha hacd
  have hu_c : u ⊔ c = ⊤ := by
    have h : d * u ⊔ c ≤ u ⊔ c :=
      sup_le_sup_right (Ideal.dvd_iff_le.mp (dvd_mul_left u d)) c
    rw [hduc] at h
    exact top_le_iff.mp h
  have hv_c : v ⊔ c = ⊤ := by
    have h : d * v ⊔ c ≤ v ⊔ c :=
      sup_le_sup_right (Ideal.dvd_iff_le.mp (dvd_mul_left v d)) c
    rw [hdvc] at h
    exact top_le_iff.mp h
  rw [quadraticFamily_conj Q hdvsf hdvc a, quadraticFamily_conj Q hvsf hv_c a]

  have hzw : ∀ w : Ideal (𝓞 F), Squarefree w → w ⊔ c = ⊤ → a ⊔ w ≠ ⊤ → (Q.χ w) a = 0 := by
    intro w hwsf hwc haw
    rw [(Q.χ w).eq_zero_iff']
    refine Or.inr fun hcond => haw ?_
    have hle : Q.cond w ≤ w := Ideal.dvd_iff_le.mp (hGood w hwsf hwc).1
    have h : a ⊔ Q.cond w ≤ a ⊔ w := sup_le_sup_left hle a
    rw [hcond] at h
    exact top_le_iff.mp h
  by_cases huv_a : a ⊔ (u * v) = ⊤
  ·
    have hsup : d * u ⊔ d * v = d := by
      rw [← Ideal.mul_sup, huv]
      simp
    have hau : d * u = (d * u ⊔ d * v) * u := by rw [hsup]
    have hbv : d * v = (d * u ⊔ d * v) * v := by rw [hsup]
    obtain ⟨-, htrans, -⟩ :=
      rawGcdPairTransport hc Q hdusf hdvsf hduc hdvc hcls hau hbv
    refine htrans a ha ?_
    have h1 : a ⊔ c = ⊤ := by
      have h : a ⊔ (c * d) ≤ a ⊔ c :=
        sup_le_sup_left (Ideal.dvd_iff_le.mp (dvd_mul_right c d)) a
      rw [hacd] at h
      exact top_le_iff.mp h
    have hda : a ⊔ d = ⊤ := by
      have h : a ⊔ (c * d) ≤ a ⊔ d :=
        sup_le_sup_left (Ideal.dvd_iff_le.mp (dvd_mul_left d c)) a
      rw [hacd] at h
      exact top_le_iff.mp h
    have hua : a ⊔ u = ⊤ := by
      have h : a ⊔ (u * v) ≤ a ⊔ u :=
        sup_le_sup_left (Ideal.dvd_iff_le.mp (dvd_mul_right u v)) a
      rw [huv_a] at h
      exact top_le_iff.mp h
    have hva : a ⊔ v = ⊤ := by
      have h : a ⊔ (u * v) ≤ a ⊔ v :=
        sup_le_sup_left (Ideal.dvd_iff_le.mp (dvd_mul_left v u)) a
      rw [huv_a] at h
      exact top_le_iff.mp h
    have h2 : a ⊔ (d * u) = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.mp
        ((Ideal.isCoprime_iff_sup_eq.mpr hda).mul_right (Ideal.isCoprime_iff_sup_eq.mpr hua))
    have h3 : a ⊔ (d * v) = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.mp
        ((Ideal.isCoprime_iff_sup_eq.mpr hda).mul_right (Ideal.isCoprime_iff_sup_eq.mpr hva))
    have h4 : a ⊔ Q.cond (d * u) = ⊤ := by
      have hcu : a ⊔ (d * u * c) = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.mp
          ((Ideal.isCoprime_iff_sup_eq.mpr h2).mul_right (Ideal.isCoprime_iff_sup_eq.mpr h1))
      have h : a ⊔ (d * u * c) ≤ a ⊔ Q.cond (d * u) :=
        sup_le_sup_left (Ideal.dvd_iff_le.mp (hGood (d * u) hdusf hduc).2) a
      rw [hcu] at h
      exact top_le_iff.mp h
    have h5 : a ⊔ Q.cond (d * v) = ⊤ := by
      have hcv : a ⊔ (d * v * c) = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.mp
          ((Ideal.isCoprime_iff_sup_eq.mpr h3).mul_right (Ideal.isCoprime_iff_sup_eq.mpr h1))
      have h : a ⊔ (d * v * c) ≤ a ⊔ Q.cond (d * v) :=
        sup_le_sup_left (Ideal.dvd_iff_le.mp (hGood (d * v) hdvsf hdvc).2) a
      rw [hcv] at h
      exact top_le_iff.mp h
    have h6 : a ⊔ Q.cond u = ⊤ := by
      have hcu : a ⊔ (u * c) = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.mp
          ((Ideal.isCoprime_iff_sup_eq.mpr hua).mul_right (Ideal.isCoprime_iff_sup_eq.mpr h1))
      have h : a ⊔ (u * c) ≤ a ⊔ Q.cond u :=
        sup_le_sup_left (Ideal.dvd_iff_le.mp (hGood u husf hu_c).2) a
      rw [hcu] at h
      exact top_le_iff.mp h
    have h7 : a ⊔ Q.cond v = ⊤ := by
      have hcv : a ⊔ (v * c) = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.mp
          ((Ideal.isCoprime_iff_sup_eq.mpr hva).mul_right (Ideal.isCoprime_iff_sup_eq.mpr h1))
      have h : a ⊔ (v * c) ≤ a ⊔ Q.cond v :=
        sup_le_sup_left (Ideal.dvd_iff_le.mp (hGood v hvsf hv_c).2) a
      rw [hcv] at h
      exact top_le_iff.mp h
    exact Ideal.isCoprime_iff_sup_eq.mp
      (((((((Ideal.isCoprime_iff_sup_eq.mpr h1).mul_right (Ideal.isCoprime_iff_sup_eq.mpr h2)).mul_right
        (Ideal.isCoprime_iff_sup_eq.mpr h3)).mul_right (Ideal.isCoprime_iff_sup_eq.mpr h4)).mul_right
        (Ideal.isCoprime_iff_sup_eq.mpr h5)).mul_right (Ideal.isCoprime_iff_sup_eq.mpr h6)).mul_right
        (Ideal.isCoprime_iff_sup_eq.mpr h7))
  ·
    have hua_or : a ⊔ u ≠ ⊤ ∨ a ⊔ v ≠ ⊤ := by
      by_contra hcon
      push Not at hcon
      exact huv_a (Ideal.isCoprime_iff_sup_eq.mp
        ((Ideal.isCoprime_iff_sup_eq.mpr hcon.1).mul_right
          (Ideal.isCoprime_iff_sup_eq.mpr hcon.2)))
    rcases hua_or with hua | hva
    · have h1 : (Q.χ u) a = 0 := hzw u husf hu_c hua
      have h2 : (Q.χ (d * u)) a = 0 :=
        hzw (d * u) hdusf hduc fun h => hua (by
          have hle : d * u ≤ u := Ideal.dvd_iff_le.mp (dvd_mul_left u d)
          have hh : a ⊔ (d * u) ≤ a ⊔ u := sup_le_sup_left hle a
          rw [h] at hh
          exact top_le_iff.mp hh)
      rw [h2, h1, zero_mul, zero_mul]
    · have h1 : (Q.χ v) a = 0 := hzw v hvsf hv_c hva
      have h2 : (Q.χ (d * v)) a = 0 :=
        hzw (d * v) hdvsf hdvc fun h => hva (by
          have hle : d * v ≤ v := Ideal.dvd_iff_le.mp (dvd_mul_left v d)
          have hh : a ⊔ (d * v) ≤ a ⊔ v := sup_le_sup_left hle a
          rw [h] at hh
          exact top_le_iff.mp hh)
      rw [h2, h1, mul_zero, mul_zero]

theorem T3_eq_maskedGcdBlock_core
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (hc : c ≠ ⊥)
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (hGood : CoreGood Q) (W : ℝ → ℝ)
    (M N K : ℝ) (d : Ideal (𝓞 F)) (g : Q.G)
    (lam : Ideal (𝓞 F) → ℂ) :
    T3 F c Q W M N K d g lam =
      maskedGcdBlock F c Q W c M N K d g lam (fun _ => 1) (fun _ => 1) := by
  unfold T3 maskedGcdBlock
  apply Finset.sum_congr rfl
  intro b1 hb1
  apply Finset.sum_congr rfl
  intro b2 hb2
  by_cases h : b1 ⊔ b2 = d ∧ Q.cls b1 = g ∧ Q.cls b2 = g
  · rw [if_pos h, if_pos h]
    have hsum : (∑ a ∈ kernelRows F c M K,
        (W ((Ideal.absNorm a : ℝ) / M) : ℂ) * (Q.χ b1) a *
          (starRingEnd ℂ) ((Q.χ b2) a)) =
      (∑ a ∈ kernelRows F c M K,
        if a ⊔ (c * d) = ⊤ then
          (W ((Ideal.absNorm a : ℝ) / M) * 1 : ℂ) * (Q.χ b1) a *
            (starRingEnd ℂ) ((Q.χ b2) a)
        else 0) := by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hcond : a ⊔ (c * d) = ⊤
      · rw [if_pos hcond]; norm_num
      · rw [if_neg hcond]
        have ha' : a ∈ boundedNormIdeals F ((5 / 2) * M) ∧ a ≠ ⊥ ∧ a ⊔ c = ⊤ ∧ K < s a := by
          simpa only [kernelRows, Finset.mem_filter] using ha
        have hac : a ⊔ c = ⊤ := ha'.2.2.1
        have hb1' := (mem_paperShell F c N b1).mp hb1
        have hb1sf : Squarefree b1 := hb1'.1
        have hb1c : b1 ⊔ c = ⊤ := hb1'.2.1
        have had : a ⊔ d ≠ ⊤ := by
          intro hd_
          exact hcond (Ideal.isCoprime_iff_sup_eq.mp
            ((Ideal.isCoprime_iff_sup_eq.mpr hac).mul_right
              (Ideal.isCoprime_iff_sup_eq.mpr hd_)))
        have hb1d : b1 ≤ d := h.1 ▸ le_sup_left
        have hab1 : a ⊔ b1 ≠ ⊤ := by
          intro h_
          have hle : a ⊔ b1 ≤ a ⊔ d := sup_le_sup_left hb1d a
          exact had (top_le_iff.mp (h_ ▸ hle))
        have hcondb1 : a ⊔ Q.cond b1 ≠ ⊤ := by
          intro hc_
          have hle : Q.cond b1 ≤ b1 := Ideal.dvd_iff_le.mp (hGood b1 hb1sf hb1c).1
          exact hab1 (top_le_iff.mp (hc_ ▸ sup_le_sup_left hle a))
        have hz : (Q.χ b1) a = 0 := ((Q.χ b1).eq_zero_iff' a).mpr (Or.inr hcondb1)
        rw [hz]; ring
    rw [hsum]
    simp only [one_mul, map_mul, map_one, Complex.ofReal_one]
  · rw [if_neg h, if_neg h]

end DedekindZetaZeroFree.LargeSieve.Sieve.CoreCoefficient

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.DivisorIncidenceEnergy
section






noncomputable section
namespace DedekindZetaZeroFree.LargeSieve.Sieve.CoreCoefficient
open scoped NumberField Classical

theorem divisor_incidence_sum
    (F : Type) [Field F] [NumberField F] (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (c : Ideal (𝓞 F)) (N : ℝ), 1 ≤ N →
      ∀ (S : Finset (Ideal (𝓞 F))) (lam : Ideal (𝓞 F) → ℂ),
        (∑ d ∈ S, gcdTailEnergy F c N d lam) ≤
          C * Real.rpow N ε * energy F c N lam := by
  obtain ⟨A, hA1, hA⟩ := DedekindZetaZeroFree.LargeSieve.ideal_divisor_count_le_rpow F ε hε
  have hA0 : 0 ≤ A := le_trans zero_le_one hA1
  refine ⟨A * Real.rpow 2 ε, mul_nonneg hA0 (Real.rpow_nonneg (by norm_num) _), ?_⟩
  intro c N hN S lam
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hinc : ∀ b ∈ paperShell F c N,
      ((S.filter (fun d => d ∣ b)).card : ℝ) ≤ A * Real.rpow 2 ε * Real.rpow N ε := by
    intro b hb
    have hm := (mem_paperShell F c N b).mp hb
    have hb0 : b ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using hm.1.ne_zero
    have hc : (S.filter (fun d => d ∣ b)).card ≤ (DedekindZetaZeroFree.LargeSieve.idealDivisors b).card := by
      apply Finset.card_le_card
      intro d hd
      exact (DedekindZetaZeroFree.LargeSieve.mem_idealDivisors hb0).mpr (Finset.mem_filter.mp hd).2
    calc ((S.filter (fun d => d ∣ b)).card : ℝ)
        ≤ (DedekindZetaZeroFree.LargeSieve.idealDivisorCount b : ℝ) := by exact_mod_cast hc
      _ ≤ A * (Ideal.absNorm b : ℝ) ^ ε := hA b
      _ ≤ A * (2 * N) ^ ε := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hm.2.2.2 hε.le) hA0
      _ = A * Real.rpow 2 ε * Real.rpow N ε := by
        change A * Real.rpow (2 * N) ε = A * Real.rpow 2 ε * Real.rpow N ε
        simp only [Real.rpow_eq_pow]
        rw [Real.mul_rpow (by norm_num) hNpos.le]; ring
  unfold gcdTailEnergy
  rw [Finset.sum_comm]
  calc (∑ b ∈ paperShell F c N, ∑ d ∈ S, if d ∣ b then ‖lam b‖ ^ 2 else 0)
      = ∑ b ∈ paperShell F c N, ((S.filter (fun d => d ∣ b)).card : ℝ) * ‖lam b‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [← Finset.sum_filter]
        simp
    _ ≤ ∑ b ∈ paperShell F c N,
        (A * Real.rpow 2 ε * Real.rpow N ε) * ‖lam b‖ ^ 2 :=
        Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_right (hinc b hb) (sq_nonneg _)
    _ = A * Real.rpow 2 ε * Real.rpow N ε * energy F c N lam := by
        rw [energy, Finset.mul_sum]

end DedekindZetaZeroFree.LargeSieve.Sieve.CoreCoefficient

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.ShellUnitEnvelopeComparison
section






noncomputable section
namespace DedekindZetaZeroFree.LargeSieve.Sieve.CoreCoefficient
open scoped NumberField Classical

private lemma weight_bound (W : ℝ → ℝ) (hW : SieveWeight W) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, W t ≤ B := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2))
    hW.smooth.continuous.continuousOn
  refine ⟨W x, hW.nonneg x, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
  · exact hmax ht
  · rw [hW.zero_outside t ht]
    exact hW.nonneg x

theorem unit_column_bound
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (hW : SieveWeight W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M K : ℝ, 1 ≤ M → B2unitColumn F c Q W M K ≤ C * M := by
  obtain ⟨A, hA1, hA⟩ := DedekindZetaZeroFree.LargeSieve.exists_ideal_count_bound F
  obtain ⟨B, hB0, hB⟩ := weight_bound W hW
  have hA0 : 0 ≤ A := le_trans zero_le_one hA1
  refine ⟨B * A * (5 / 2), by positivity, ?_⟩
  intro M K hM
  have hchi : ∀ a : Ideal (𝓞 F), ‖(Q.χ ⊤) a‖ ≤ 1 := by
    intro a
    exact quadraticFamily_norm_le_one Q (by simpa using (squarefree_one : Squarefree (1 : Ideal (𝓞 F)))) (by simp) a
  have hcard : ((kernelRows F c M K).card : ℝ) ≤ A * ((5 / 2) * M) := by
    calc _ ≤ ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2) * M)).card : ℝ) := by
          exact_mod_cast Finset.card_filter_le (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2) * M)) _
      _ ≤ A * ((5 / 2) * M) := hA _ (by linarith)
  calc B2unitColumn F c Q W M K
      ≤ ∑ a ∈ kernelRows F c M K, B := by
        apply Finset.sum_le_sum
        intro a ha
        have hc : ‖(Q.χ ⊤) a‖ ^ 2 ≤ 1 := by
          nlinarith [hchi a, norm_nonneg ((Q.χ ⊤) a)]
        exact (mul_le_of_le_one_right (hW.nonneg _) hc).trans (hB _)
    _ = ((kernelRows F c M K).card : ℝ) * B := by simp [mul_comm]
    _ ≤ (A * ((5 / 2) * M)) * B := mul_le_mul_of_nonneg_right hcard hB0
    _ = B * A * (5 / 2) * M := by ring

theorem envelope_comparison
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (hW : SieveWeight W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M X Y K : ℝ,
      1 ≤ M → 0 < X → 1 ≤ Y → X ≤ Y → 0 < K →
      B2env F c Q W M X K ≤ B2env F c Q W M Y K + C * M := by
  obtain ⟨C, hC0, hC⟩ := unit_column_bound F c Q W hW
  obtain ⟨A, hA1, hA⟩ := B2_trivial_bound F W hW
  refine ⟨C, hC0, ?_⟩
  intro M X Y K hM hX hY hXY hK
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hY0 : 0 ≤ B2env F c Q W M Y K := by
    unfold B2env
    exact Real.sSup_nonneg' ⟨0, Or.inl (Or.inl rfl), le_rfl⟩
  let SY : Set ℝ := {0} ∪
    {x : ℝ | ∃ T : ℝ, 1 ≤ T ∧ T ≤ Y ∧ x = B2 F c Q W M T K} ∪
    {x : ℝ | Y < 1 ∧ 1 ≤ 2 * Y ∧ x = B2unitColumn F c Q W M K}
  have hbdd : BddAbove SY := by
    refine ⟨A * M * Y, ?_⟩
    rintro z ((hz | ⟨T, hT1, hTY, rfl⟩) | ⟨hYlt, -⟩)
    · have hz0 : z = 0 := hz
      rw [hz0]
      positivity
    · exact (hA c Q M T K hM hT1 hK).trans
        (mul_le_mul_of_nonneg_left hTY (by positivity))
    · exact absurd hYlt (not_lt.mpr hY)
  apply csSup_le
  · exact ⟨0, Or.inl (Or.inl rfl)⟩
  · rintro z ((hz | ⟨T, hT1, hTX, rfl⟩) | ⟨hXlt, hX2, rfl⟩)
    · have hz0 : z = 0 := hz
      rw [hz0]
      exact add_nonneg hY0 (mul_nonneg hC0 hM0)
    · have ht : B2 F c Q W M T K ≤ B2env F c Q W M Y K := by
        apply le_csSup hbdd
        exact Or.inl (Or.inr ⟨T, hT1, hTX.trans hXY, rfl⟩)
      exact ht.trans (le_add_of_nonneg_right (mul_nonneg hC0 hM0))
    · exact (hC M K hM).trans (le_add_of_nonneg_left hY0)

end DedekindZetaZeroFree.LargeSieve.Sieve.CoreCoefficient

end

end
