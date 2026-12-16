-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0385
public import DZ436.P0397
public import DZ436.P0424
public import DZ436.P0434
public import DZ436.P0419
public import DZ436.P0394
public import DZ436.P0255
public import DZ436.P0294
public import DZ436.P0409
public import DZ436.P0284
public import DZ436.P0228
public import DZ436.P0422
public import DZ436.P0429
public import DZ436.P0435
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import DZ436.P0219
public import DZ436.P0247
public import DZ436.P0292
public import DZ436.P0425
public import DZ436.P0323
public import DZ436.P0264
public import DZ436.P0296
public import DZ436.P0417
public import DZ436.P0367

@[expose] public section

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.QuadraticFamilies.PrincipalProductsAndMultiplicity
section







namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]
variable {c : Ideal (𝓞 F)} (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)

private lemma principalProducts_top_ne_bot_ringOfIntegers : (⊤ : Ideal (𝓞 F)) ≠ ⊥ := by
  intro h
  have h1 : (1 : 𝓞 F) = 0 := by
    have hm : (1 : 𝓞 F) ∈ (⊥ : Ideal (𝓞 F)) :=
      h ▸ (show (1 : 𝓞 F) ∈ (⊤ : Ideal (𝓞 F)) from Submodule.mem_top)
    simpa using hm
  exact one_ne_zero h1

private lemma mul_ne_bot_of_ne_bot {I J : Ideal (𝓞 F)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    I * J ≠ ⊥ := by
  intro h
  rcases Ideal.mul_eq_bot.mp h with h' | h'
  · exact hI h'
  · exact hJ h'

private lemma sup_eq_top_of_dvd {I A M : Ideal (𝓞 F)} (h : I ⊔ M = ⊤) (hdvd : A ∣ M) :
    I ⊔ A = ⊤ := by
  have hle : M ≤ A := Ideal.dvd_iff_le.mp hdvd
  exact le_antisymm le_top (h ▸ sup_le_sup_left hle I)

theorem quadraticFamily_eq_of_sameClass_principal_away
    (hc : c ≠ ⊥) {a b : Ideal (𝓞 F)}
    (ha : Squarefree a) (hac : a ⊔ c = ⊤)
    (hb : Squarefree b) (hbc : b ⊔ c = ⊤)
    (hclass : Q.cls a = Q.cls b)
    (hprincipal : ∃ q : Ideal (𝓞 F), q ≠ ⊥ ∧
      ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
        I ⊔ (Q.cond a * Q.cond b * q) = ⊤ →
        (Q.χ a) I * (Q.χ b) I = 1) :
    a = b := by

  obtain ⟨⟨u, v⟩, ⟨hau, hbv⟩, -⟩ := SquarefreeGcd.existsUnique_strip (F := F) ha hb
  have htrans := rawGcdPairTransport (F := F) (c := c) (a := a) (b := b) (u := u) (v := v)
    hc Q ha hb hac hbc hclass hau hbv
  obtain ⟨hRne, -, hψ, huvdvd, -⟩ := htrans
  obtain ⟨ψ, hψprim, hψval⟩ := hψ
  set R : Ideal (𝓞 F) := c * a * b * Q.cond a * Q.cond b * Q.cond u * Q.cond v with hRdef
  obtain ⟨q, hqne, hq⟩ := hprincipal
  have hcda : Q.cond a ≠ ⊥ := (Q.primitive a ha hac).1
  have hcdb : Q.cond b ≠ ⊥ := (Q.primitive b hb hbc).1
  have hm : u * v ≠ ⊥ := fun h =>
    mul_ne_bot_of_ne_bot hcda hcdb (le_bot_iff.mp (h ▸ Ideal.dvd_iff_le.mp huvdvd))
  have hqR : q * R ≠ ⊥ := mul_ne_bot_of_ne_bot hqne hRne

  have htop_le : (⊤ : Ideal (𝓞 F)) ≤ u * v :=
    rayCharacter_primitive_modulus_le (m := u * v) (f := ⊤) (q := q * R)
      hm principalProducts_top_ne_bot_ringOfIntegers hqR ψ hψprim (principalCharacter F) (by
        intro I hI hIsup
        have hIR : I ⊔ R = ⊤ :=
          sup_eq_top_of_dvd hIsup (dvd_mul_of_dvd_right (dvd_mul_left R q) (u * v * ⊤))
        have hdvdq : Q.cond a * Q.cond b * q ∣ u * v * ⊤ * (q * R) := by
          refine ⟨u * v * ⊤ * (c * a * b * Q.cond u * Q.cond v), ?_⟩
          rw [hRdef]
          ac_rfl
        have hIq : I ⊔ (Q.cond a * Q.cond b * q) = ⊤ := sup_eq_top_of_dvd hIsup hdvdq
        rw [hψval I hI hIR, hq I hI hIq]
        simp [principalCharacter_apply, hI])
  have hv : v = ⊤ := le_antisymm le_top (htop_le.trans Ideal.mul_le_right)
  have hu : u = ⊤ := by
    rw [hv, Ideal.mul_top] at htop_le
    exact le_antisymm le_top htop_le
  calc a = (a ⊔ b) * u := hau
    _ = (a ⊔ b) * ⊤ := by rw [hu]
    _ = a ⊔ b := Ideal.mul_top _
    _ = (a ⊔ b) * ⊤ := (Ideal.mul_top _).symm
    _ = (a ⊔ b) * v := by rw [hv]
    _ = b := hbv.symm

theorem quadraticFamily_principal_product_iff
    (hc : c ≠ ⊥) {a b : Ideal (𝓞 F)}
    (ha : Squarefree a) (hac : a ⊔ c = ⊤)
    (hb : Squarefree b) (hbc : b ⊔ c = ⊤)
    (hclass : Q.cls a = Q.cls b) :
    (RayOperations.mul (Q.χ a) (Q.χ b)).IsPrincipal ↔ a = b := by
  constructor
  · intro h
    refine quadraticFamily_eq_of_sameClass_principal_away (Q := Q) hc ha hac hb hbc hclass ?_
    refine ⟨⊤, principalProducts_top_ne_bot_ringOfIntegers, ?_⟩
    intro I hI hIsup
    have hI' : I ⊔ (Q.cond a * Q.cond b) = ⊤ := by simpa using hIsup
    have hval := h I hI hI'
    simpa using hval
  · intro hab
    rw [hab]
    intro I hI hIsup
    have hcond : I ⊔ Q.cond b = ⊤ :=
      sup_eq_top_of_dvd hIsup (dvd_mul_right (Q.cond b) (Q.cond b))
    have hsq := quadraticFamily_value_sq_eq_one (Q := Q) hb hbc I hI hcond
    simpa [pow_two] using hsq

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.QuadraticHeckePairConductors
section







namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical
open DedekindZetaZeroFree

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}

theorem initial_family_conductor_growth (hc : c ≠ ⊥) (Q : QuadraticHeckeFamily F c) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ b : Ideal (𝓞 F),
      Squarefree b → b ⊔ c = ⊤ →
      (Ideal.absNorm (Q.cond b) : ℝ) ≤ L * (Ideal.absNorm b : ℝ) := by
  obtain ⟨q, hq, -, hmain, -, -⟩ := allIndexConductorControl hc Q
  refine ⟨max 1 (Ideal.absNorm q : ℝ), le_max_left _ _, ?_⟩
  intro b hb hbc
  have hdvd : Ideal.absNorm (Q.cond b) ∣ Ideal.absNorm (b * q) :=
    Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp (hmain b hb hbc).1)
  have hbq : b * q ≠ ⊥ := fun h => (Ideal.mul_eq_bot.mp h).elim hb.ne_zero hq
  have hle : Ideal.absNorm (Q.cond b) ≤ Ideal.absNorm b * Ideal.absNorm q := by
    rw [← map_mul Ideal.absNorm b q]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero fun h =>
      hbq (Ideal.absNorm_eq_zero_iff.mp h)) hdvd
  have hleR : (Ideal.absNorm (Q.cond b) : ℝ) ≤
      (Ideal.absNorm b : ℝ) * (Ideal.absNorm q : ℝ) := by
    exact_mod_cast hle
  calc (Ideal.absNorm (Q.cond b) : ℝ)
      ≤ (Ideal.absNorm b : ℝ) * (Ideal.absNorm q : ℝ) := hleR
    _ ≤ (Ideal.absNorm b : ℝ) * max 1 (Ideal.absNorm q : ℝ) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)
    _ = max 1 (Ideal.absNorm q : ℝ) * (Ideal.absNorm b : ℝ) := by ring

theorem initial_family_sameClass_nonprincipal (hc : c ≠ ⊥)
    (Q : QuadraticHeckeFamily F c) :
    ∀ b1 b2 : Ideal (𝓞 F),
      Squarefree b1 → b1 ⊔ c = ⊤ →
      Squarefree b2 → b2 ⊔ c = ⊤ →
      Q.cls b1 = Q.cls b2 → b1 ≠ b2 →
      ¬ (RayOperations.mul (Q.χ b1) (RayOperations.conjugate (Q.χ b2))).IsPrincipal := by
  intro b1 b2 hb1 hb1c hb2 hb2c hclass hne hprin
  refine hne ((quadraticFamily_principal_product_iff Q hc hb1 hb1c hb2 hb2c hclass).mp ?_)
  intro I hI hIcop
  have h := hprin I hI hIcop
  rw [RayOperations.mul_apply, RayOperations.conjugate_apply,
    quadraticFamily_conj Q hb2 hb2c I] at h
  rwa [RayOperations.mul_apply]

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.SameClassOffDiagonalGram
section








namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

theorem initial_same_class_gram
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (c : Ideal (𝓞 F)) (hc : c ≠ ⊥)
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
        ∀ b1 ∈ paperShell F c N, ∀ b2 ∈ paperShell F c N,
          Q.cls b1 = Q.cls b2 → b1 ≠ b2 →
            ‖initialGram F Q M b1 b2‖ ≤ H * Real.rpow N (1 + ε) := by
  have hδ : (0 : ℝ) < ε / 2 := by linarith
  obtain ⟨A, hA, hbound⟩ := initial_imprimitive_smooth_sum F hF (ε / 2) hδ
  obtain ⟨L, hL1, hLgrowth⟩ := initial_family_conductor_growth hc Q
  have hL0 : 0 ≤ L := le_trans zero_le_one hL1
  refine ⟨A * (2 * L) ^ (1 + ε), mul_nonneg hA (Real.rpow_nonneg (by linarith) _), ?_⟩
  intro M N hM hN b1 hb1 b2 hb2 hcls hne
  rw [mem_paperShell] at hb1 hb2
  obtain ⟨hb1sf, hb1c, -, hb1hi⟩ := hb1
  obtain ⟨hb2sf, hb2c, -, hb2hi⟩ := hb2
  have hm1 : Q.cond b1 ≠ ⊥ := (Q.primitive b1 hb1sf hb1c).1
  have hm2 : Q.cond b2 ≠ ⊥ := (Q.primitive b2 hb2sf hb2c).1
  have hm : Q.cond b1 * Q.cond b2 ≠ ⊥ :=
    fun h => (Ideal.mul_eq_bot.mp h).elim hm1 hm2
  have hnonprin :
      ¬ (RayOperations.mul (Q.χ b1) (RayOperations.conjugate (Q.χ b2))).IsPrincipal :=
    initial_family_sameClass_nonprincipal hc Q b1 b2 hb1sf hb1c hb2sf hb2c hcls hne
  have hgram : initialGram F Q M b1 b2 =
      initialTheta F (RayOperations.mul (Q.χ b1) (RayOperations.conjugate (Q.χ b2))) M := rfl

  have hb1' : (Ideal.absNorm (Q.cond b1) : ℝ) ≤ 2 * L * N := by
    calc (Ideal.absNorm (Q.cond b1) : ℝ) ≤ L * (Ideal.absNorm b1 : ℝ) :=
          hLgrowth b1 hb1sf hb1c
      _ ≤ L * (2 * N) := mul_le_mul_of_nonneg_left hb1hi hL0
      _ = 2 * L * N := by ring
  have hb2' : (Ideal.absNorm (Q.cond b2) : ℝ) ≤ 2 * L * N := by
    calc (Ideal.absNorm (Q.cond b2) : ℝ) ≤ L * (Ideal.absNorm b2 : ℝ) :=
          hLgrowth b2 hb2sf hb2c
      _ ≤ L * (2 * N) := mul_le_mul_of_nonneg_left hb2hi hL0
      _ = 2 * L * N := by ring
  have hN0 : 0 ≤ N := by linarith
  have hC0 : 0 ≤ 2 * L * N := by nlinarith [hL0, hN0]
  have hprod : (Ideal.absNorm (Q.cond b1 * Q.cond b2) : ℝ) ≤ (2 * L * N) * (2 * L * N) := by
    rw [map_mul Ideal.absNorm]
    push_cast
    exact mul_le_mul hb1' hb2' (Nat.cast_nonneg _) hC0
  have hs : 0 ≤ (1 : ℝ) / 2 + ε / 2 := by linarith
  have hstep : (Ideal.absNorm (Q.cond b1 * Q.cond b2) : ℝ) ^ (1 / 2 + ε / 2) ≤
      (2 * L * N) ^ (1 + ε) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hprod hs
    rw [Real.mul_rpow hC0 hC0] at h1
    rw [← Real.rpow_add (by nlinarith [hL0, hN0] : (0 : ℝ) < 2 * L * N)
      (1 / 2 + ε / 2) (1 / 2 + ε / 2)] at h1
    have hexp : (1 : ℝ) / 2 + ε / 2 + (1 / 2 + ε / 2) = 1 + ε := by ring
    rwa [hexp] at h1
  rw [hgram]
  calc ‖initialTheta F (RayOperations.mul (Q.χ b1) (RayOperations.conjugate (Q.χ b2))) M‖
      ≤ A * (Ideal.absNorm (Q.cond b1 * Q.cond b2) : ℝ) ^ (1 / 2 + ε / 2) :=
        hbound (Q.cond b1 * Q.cond b2) hm _ hnonprin M (by linarith)
    _ ≤ A * (2 * L * N) ^ (1 + ε) := mul_le_mul_of_nonneg_left hstep hA
    _ = A * (2 * L) ^ (1 + ε) * N ^ (1 + ε) := by
        rw [Real.mul_rpow (by linarith : (0 : ℝ) ≤ 2 * L) hN0]
        ring

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.InitialQuadraticHeckeEstimate
section









namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

theorem initialBound (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) (c : Ideal (𝓞 F))
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
     :
    HasSieveExponent F c Q (2 : ℝ) := by
  by_cases hc : c = ⊥
  ·

    subst hc
    intro ε hε
    refine ⟨0, le_refl 0, ?_⟩
    intro M N hM hN
    have hshellM : paperShell F ⊥ M = ∅ := paperShell_bot_eq_empty F M hM
    have hshellN : paperShell F ⊥ N = ∅ := paperShell_bot_eq_empty F N hN
    have hQ1 : ∀ lam : Ideal (𝓞 F) → ℂ, Q1 F ⊥ Q M N lam = 0 := by
      intro lam
      simp [Q1, hshellM]
    have henergy : ∀ lam : Ideal (𝓞 F) → ℂ, energy F ⊥ N lam = 0 := by
      intro lam
      simp [energy, hshellN]
    have hset : ({0} ∪ {x : ℝ | ∃ lam : Ideal (𝓞 F) → ℂ,
        energy F ⊥ N lam ≤ 1 ∧ x = Q1 F ⊥ Q M N lam}) = {0} := by
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
      constructor
      · rintro (h | ⟨lam, -, rfl⟩)
        · exact h
        · rw [hQ1 lam]
      · exact Or.inl
    rw [B1, hset, csSup_singleton]
    simp
  ·

    obtain ⟨D, hD, hdiag⟩ := initialGram_diagonal_bound F
    refine initial_gram_to_exponent F c Q ⟨D, hD, ?_⟩ ?_
    · intro M N hM hN b hb
      rw [mem_paperShell] at hb
      exact hdiag c Q M hM b hb.1 hb.2.1
    · intro ε hε
      exact initial_same_class_gram F hF c hc Q ε hε

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.InitialExponentTwo
section







/-
https://github.com/openai/math
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/

namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

theorem exponent_initial
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (c : Ideal (𝓞 F)) (𝓕 : DedekindZetaZeroFree.QuadraticHeckeFamily F c) :
    HasExponent (Sieve.B1 F c 𝓕) 2 := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := Sieve.initialBound F hF c 𝓕 ε hε
  refine ⟨C + 1, by linarith, ?_⟩
  intro M N hM hN
  refine le_trans (hbound M N hM hN) ?_
  show C * Real.rpow (M * N) ε * (M + Real.rpow N 2) ≤
    (C + 1) * Real.rpow (M * N) ε * (M + Real.rpow N 2)
  have hX : (0 : ℝ) ≤ Real.rpow (M * N) ε := Real.rpow_nonneg (by positivity) ε
  have hY : (0 : ℝ) ≤ M + Real.rpow N 2 := by
    have : (0 : ℝ) ≤ Real.rpow N 2 := Real.rpow_nonneg (by linarith) 2
    linarith
  apply mul_le_mul_of_nonneg_right _ hY
  exact mul_le_mul_of_nonneg_right (by linarith) hX

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Tate.ComplexLocalMellinIdentity
section






namespace DedekindZetaZeroFree

noncomputable section
open MeasureTheory

theorem complexAnnular_normMellin_integrable (f : ℂ → ℂ) (hf : IsComplexAnnular f)
    (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    Integrable (complexNormMellinIntegrand f (1 - s)) (volume : Measure ℂ) := by
  obtain ⟨hcont, hcomp, a, b, ha, hab, hsupp⟩ := hf

  let w : ℂ → ℝ := fun x => (max (‖x‖ ^ 2) (a ^ 2)) ^ ((1 - s) - 1)
  have hw : Continuous w := by
    apply Continuous.rpow_const ((continuous_norm.pow 2).max continuous_const)
    intro x
    left
    exact ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos ha) (le_max_right _ _))
  have hi : Integrable (fun x => f x * (w x : ℂ)) (volume : Measure ℂ) :=
    (hcont.continuous.mul (Complex.continuous_ofReal.comp hw)).integrable_of_hasCompactSupport
      (hcomp.mul_right)
  apply hi.congr
  filter_upwards with x
  by_cases hx : f x = 0
  · simp [complexNormMellinIntegrand, hx]
  · have hxs : x ∈ tsupport f := subset_tsupport f hx
    have hax : a ≤ ‖x‖ := (hsupp hxs).1
    have hx0 : x ≠ 0 := by
      intro hx0
      simpa [hx0] using ha.trans_le hax
    simp only [complexNormMellinIntegrand, if_neg hx0, w]
    rw [max_eq_left (sq_le_sq₀ ha.le (norm_nonneg x) |>.2 hax)]

private theorem schwartz_normMellin_integrable (g : SchwartzMap ℂ ℂ)
    (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    Integrable (complexNormMellinIntegrand g s) (volume : Measure ℂ) := by
  have hmeas : AEStronglyMeasurable (complexNormMellinIntegrand g s)
      (volume : Measure ℂ) := by
    apply Measurable.aestronglyMeasurable
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (g.continuous.measurable.mul (Complex.measurable_ofReal.comp
        ((measurable_norm.pow_const 2).pow_const _)))
  have hnorm (x : ℂ) (hx : x ≠ 0) :
      ‖complexNormMellinIntegrand g s x‖ = ‖g x‖ * ‖x‖ ^ (2 * (s - 1)) := by
    simp only [complexNormMellinIntegrand, if_neg hx, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg x)]
    norm_num

  have hnear : IntegrableOn (complexNormMellinIntegrand g s)
      (Metric.ball 0 1) (volume : Measure ℂ) := by
    apply integrableOn_ball_of_norm_le_rpow (by simp)
      (C := SchwartzMap.seminorm ℂ 0 0 g) (α := 2 * (1 - s))
      (by simp; linarith) _ hmeas
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x = 0
    · simp only [hx, complexNormMellinIntegrand, ↓reduceIte, norm_zero]
      exact mul_nonneg (apply_nonneg _ _) (Real.rpow_nonneg (by norm_num) _)
    · rw [hnorm x hx]
      have he : -(2 * (1 - s)) = 2 * (s - 1) := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (g.norm_le_seminorm ℂ x)
        (Real.rpow_nonneg (norm_nonneg x) _)

  have hfar : IntegrableOn (complexNormMellinIntegrand g s)
      (Metric.ball 0 1)ᶜ (volume : Measure ℂ) := by
    apply (g.integrable (μ := (volume : Measure ℂ))).norm.restrict.mono' hmeas.restrict
    filter_upwards [self_mem_ae_restrict (measurableSet_ball.compl)] with x hx
    have hnx : 1 ≤ ‖x‖ := by simpa using hx
    have hx0 : x ≠ 0 := by intro h; norm_num [h] at hnx
    rw [hnorm x hx0]
    have hpow : ‖x‖ ^ (2 * (s - 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hnx (by linarith)
    simpa using mul_le_mul_of_nonneg_left hpow (norm_nonneg (g x))
  have hu := hnear.union hfar
  simpa using hu

theorem complexTraceFourier_normMellin_integrable (f : ℂ → ℂ)
    (hf : IsComplexAnnular f) (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    Integrable (complexNormMellinIntegrand (complexTraceFourier f) s)
      (volume : Measure ℂ) := by
  let fS : SchwartzMap ℂ ℂ := hf.2.1.toSchwartzMap hf.1
  let L : ℂ ≃L[ℝ] ℂ := (Units.mk0 (2 : ℝ) (by norm_num)) • Complex.conjCLE
  let g : SchwartzMap ℂ ℂ := (2 : ℂ) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L (FourierTransform.fourier fS))
  have hg : (g : ℂ → ℂ) = complexTraceFourier f := by
    funext x
    simp only [g, SchwartzMap.smul_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      smul_eq_mul, SchwartzMap.fourier_coe, complexTraceFourier_eq_fourier]
    congr 2
  rw [← hg]
  exact schwartz_normMellin_integrable g s hs hs1

namespace ComplexTateLaplace
open Set
lemma laplace_integrable (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  simpa only [Real.rpow_one, neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < a - 1)
      (by norm_num : 0 < (1 : ℝ)) hr)

lemma laplace_weight (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    (∫ t : ℝ in Ioi 0, t ^ (a - 1) * Real.exp (-(r * t))) =
      r ^ (-a) * Real.Gamma a := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  simp [one_div, Real.inv_rpow hr.le, Real.rpow_neg hr.le]

lemma mellin_weight (a : ℝ) (x : ℂ) (hx : x ≠ 0) :
    (2 * Real.pi * ‖x‖ ^ 2) ^ (-a) =
      (2 * Real.pi) ^ (-a) * (‖x‖ ^ 2) ^ ((1 - a) - 1) := by
  rw [Real.mul_rpow (by positivity) (by positivity)]
  congr 2
  ring

lemma laplace_norm (g : ℂ → ℂ) (a : ℝ) (ha : 0 < a) (x : ℂ) (hx : x ≠ 0) :
    (∫ t : ℝ in Ioi 0,
      ‖g x * ((t ^ (a - 1) * Real.exp (-(2 * Real.pi * ‖x‖ ^ 2 * t)) : ℝ) : ℂ)‖) =
      ((2 * Real.pi) ^ (-a) * Real.Gamma a) *
        ‖complexNormMellinIntegrand g (1 - a) x‖ := by
  have hp : 0 < 2 * Real.pi * ‖x‖ ^ 2 := by positivity
  have he (t : ℝ) (ht : t ∈ Ioi 0) :
      ‖g x * ((t ^ (a - 1) * Real.exp (-(2 * Real.pi * ‖x‖ ^ 2 * t)) : ℝ) : ℂ)‖ =
        ‖g x‖ * (t ^ (a - 1) * Real.exp (-(2 * Real.pi * ‖x‖ ^ 2 * t))) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  rw [setIntegral_congr_fun measurableSet_Ioi he]
  rw [integral_const_mul, laplace_weight a _ ha hp, mellin_weight a x hx]
  simp only [complexNormMellinIntegrand, if_neg hx, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
  ring

lemma laplace_prod_integrable (g : ℂ → ℂ) (hg : AEStronglyMeasurable g volume)
    (a : ℝ) (ha : 0 < a)
    (hi : Integrable (complexNormMellinIntegrand g (1 - a)) volume) :
    Integrable (fun p : ℂ × ℝ =>
      g p.1 * ((p.2 ^ (a - 1) * Real.exp (-(2 * Real.pi * ‖p.1‖ ^ 2 * p.2)) : ℝ) : ℂ))
        (volume.prod (volume.restrict (Ioi 0))) := by
  apply (integrable_prod_iff ?_).mpr
  · refine ⟨?_, ?_⟩
    · filter_upwards [(volume : Measure ℂ).ae_ne (0 : ℂ)] with x hx
      exact ((laplace_integrable a (2 * Real.pi * ‖x‖ ^ 2) ha (by positivity)).ofReal).const_mul (g x)
    · apply (hi.norm.const_mul ((2 * Real.pi) ^ (-a) * Real.Gamma a)).congr
      filter_upwards [(volume : Measure ℂ).ae_ne (0 : ℂ)] with x hx
      exact (laplace_norm g a ha x hx).symm
  · exact (hg.comp_fst).mul
      ((Complex.measurable_ofReal.comp
        ((measurable_snd.pow_const _).mul
          (Real.measurable_exp.comp (by fun_prop)))).aestronglyMeasurable)

lemma laplace_mellin (g : ℂ → ℂ) (hg : AEStronglyMeasurable g volume)
    (a : ℝ) (ha : 0 < a)
    (hi : Integrable (complexNormMellinIntegrand g (1 - a)) volume) :
    (∫ t : ℝ in Ioi 0, ((t ^ (a - 1) : ℝ) : ℂ) *
      (∫ x : ℂ, g x * (Real.exp (-(2 * Real.pi * ‖x‖ ^ 2 * t)) : ℂ))) =
      (((2 * Real.pi) ^ (-a) * Real.Gamma a : ℝ) : ℂ) *
        (∫ x : ℂ, complexNormMellinIntegrand g (1 - a) x) := by
  have hswap := integral_integral_swap (f := fun (x : ℂ) (t : ℝ) => g x * ((t ^ (a - 1) * Real.exp (-(2 * Real.pi * ‖x‖ ^ 2 * t)) : ℝ) : ℂ)) (laplace_prod_integrable g hg a ha hi)
  have he (x : ℂ) (hx : x ≠ 0) :
      (∫ t : ℝ in Ioi 0, g x *
        ((t ^ (a - 1) * Real.exp (-(2 * Real.pi * ‖x‖ ^ 2 * t)) : ℝ) : ℂ)) =
      (((2 * Real.pi) ^ (-a) * Real.Gamma a : ℝ) : ℂ) *
        complexNormMellinIntegrand g (1 - a) x := by
    have hc : (∫ t : ℝ in Ioi 0,
        ((t ^ (a - 1) * Real.exp (-(2 * Real.pi * ‖x‖ ^ 2 * t)) : ℝ) : ℂ)) =
        (((∫ t : ℝ in Ioi 0,
          t ^ (a - 1) * Real.exp (-(2 * Real.pi * ‖x‖ ^ 2 * t))) : ℝ) : ℂ) :=
      integral_ofReal
    rw [integral_const_mul, hc, laplace_weight a _ ha (by positivity),
      mellin_weight a x hx]
    simp only [complexNormMellinIntegrand, if_neg hx]
    push_cast
    ring
  calc
    _ = ∫ t : ℝ in Ioi 0, ∫ x : ℂ, g x *
        ((t ^ (a - 1) * Real.exp (-(2 * Real.pi * ‖x‖ ^ 2 * t)) : ℝ) : ℂ) := by
      congr 1; ext t
      simp only [Complex.ofReal_mul, ← integral_const_mul]
      congr 1; ext x; ring
    _ = ∫ x : ℂ, ∫ t : ℝ in Ioi 0, g x *
        ((t ^ (a - 1) * Real.exp (-(2 * Real.pi * ‖x‖ ^ 2 * t)) : ℝ) : ℂ) := hswap.symm
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [(volume : Measure ℂ).ae_ne (0 : ℂ)] with x hx
      exact he x hx
lemma reciprocal_pairing_mellin (f : ℂ → ℂ) (s : ℝ) (hs : 0 < s)
    (hi : Integrable (complexNormMellinIntegrand f (1 - s)) volume)
    (hm : AEStronglyMeasurable f volume) :
    (∫ t : ℝ in Ioi 0, ((t ^ (-s) : ℝ) : ℂ) * (t : ℂ)⁻¹ *
      (∫ x : ℂ, f x * (Real.exp (-2 * Real.pi * ‖x‖ ^ 2 / t) : ℂ))) =
      (((2 * Real.pi) ^ (-s) * Real.Gamma s : ℝ) : ℂ) *
        (∫ x : ℂ, complexNormMellinIntegrand f (1 - s) x) := by
  rw [← integral_comp_rpow_Ioi (fun t : ℝ => ((t ^ (-s) : ℝ) : ℂ) * (t : ℂ)⁻¹ *
      (∫ x : ℂ, f x * (Real.exp (-2 * Real.pi * ‖x‖ ^ 2 / t) : ℂ)))
      (by norm_num : (-1 : ℝ) ≠ 0)]
  rw [← laplace_mellin f hm s hs hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [abs_neg, abs_one, one_mul, Complex.real_smul]
  rw [← Real.rpow_mul ht.le]
  have hpow : ((t ^ ((-1 : ℝ) - 1) : ℝ) : ℂ) * ((t ^ (-1 * -s) : ℝ) : ℂ) *
      ((t ^ (-1 : ℝ) : ℝ) : ℂ)⁻¹ = ((t ^ (s - 1) : ℝ) : ℂ) := by
    rw [Real.rpow_neg_one, Complex.ofReal_inv, inv_inv]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [show t ^ ((-1 : ℝ) - 1) * t ^ (-1 * -s) * t =
      t ^ ((-1 : ℝ) - 1) * t ^ (-1 * -s) * t ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    ring
  rw [← mul_assoc, ← mul_assoc, hpow]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  congr 2
  rw [Real.rpow_neg_one, div_inv_eq_mul]
  ring

lemma gamma_ratio (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    Complex.Gammaℂ (s : ℂ) / Complex.Gammaℂ ((1 - s : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (-s) * Real.Gamma s : ℝ) : ℂ) /
        (((2 * Real.pi) ^ (s - 1) * Real.Gamma (1 - s) : ℝ) : ℂ) := by
  simp only [Complex.Gammaℂ_def, Complex.Gamma_ofReal]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_neg]
  rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
  rw [← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi),
      ← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi)]
  rw [show -(1 - s) = s - 1 by ring]
  push_cast
  have h1 : (((2 * Real.pi) ^ (s - 1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi) _).ne'
  have h2 : (Real.Gamma (1 - s) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - s)).ne'
  field_simp

end ComplexTateLaplace

theorem complexTraceFourier_normMellin (f : ℂ → ℂ) (hf : IsComplexAnnular f)
    (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    complexNormMellin (complexTraceFourier f) s =
      (Complex.Gammaℂ (s : ℂ) / Complex.Gammaℂ ((1 - s : ℝ) : ℂ)) *
        complexNormMellin f (1 - s) := by
  have hfi : Integrable f volume :=
    hf.1.continuous.integrable_of_hasCompactSupport hf.2.1
  have hfm : AEStronglyMeasurable f volume := hf.1.continuous.aestronglyMeasurable
  have hgm : AEStronglyMeasurable (complexTraceFourier f) volume := by
    have hc : Continuous (FourierTransform.fourier f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hfi
    have he : complexTraceFourier f = fun y : ℂ =>
        2 * FourierTransform.fourier f (2 * (starRingEnd ℂ) y) := by
      funext y; exact complexTraceFourier_eq_fourier f y
    rw [he]
    exact (continuous_const.mul (hc.comp (by fun_prop))).aestronglyMeasurable
  have hgi := complexTraceFourier_normMellin_integrable f hf s hs hs1
  have hmi := complexAnnular_normMellin_integrable f hf s hs hs1
  have hL := ComplexTateLaplace.laplace_mellin (complexTraceFourier f) hgm
    (1 - s) (by linarith) (by simpa using hgi)
  have hR := ComplexTateLaplace.reciprocal_pairing_mellin f s hs hmi hfm
  have hEq : (((2 * Real.pi) ^ (s - 1) * Real.Gamma (1 - s) : ℝ) : ℂ) *
      (∫ y : ℂ, complexNormMellinIntegrand (complexTraceFourier f) s y) =
      (((2 * Real.pi) ^ (-s) * Real.Gamma s : ℝ) : ℂ) *
        (∫ x : ℂ, complexNormMellinIntegrand f (1 - s) x) := by
    rw [← hR]
    rw [show -(1 - s) = s - 1 by ring,
      show 1 - (1 - s) = s by ring,
      show (1 - s) - 1 = -s by ring] at hL
    rw [← hL]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    have he : (fun x : ℂ => complexTraceFourier f x *
        (Real.exp (-(2 * Real.pi * ‖x‖ ^ 2 * t)) : ℂ)) =
        (fun x : ℂ => complexTraceFourier f x *
        (Real.exp (-2 * Real.pi * t * ‖x‖ ^ 2) : ℂ)) := by
      funext x; congr 2; ring
    rw [he, complexTraceFourier_gaussian_pairing f hf t ht]
    ring
  have hC : (((2 * Real.pi) ^ (s - 1) * Real.Gamma (1 - s) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi) _)
      (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - s))).ne'
  rw [ComplexTateLaplace.gamma_ratio s hs hs1, complexNormMellin, complexNormMellin]
  have hEq' : (∫ y : ℂ, complexNormMellinIntegrand (complexTraceFourier f) s y) =
      ((((2 * Real.pi) ^ (-s) * Real.Gamma s : ℝ) : ℂ) *
        (∫ x : ℂ, complexNormMellinIntegrand f (1 - s) x)) /
        (((2 * Real.pi) ^ (s - 1) * Real.Gamma (1 - s) : ℝ) : ℂ) :=
    (eq_div_iff hC).mpr (by rw [mul_comm]; exact hEq)
  rw [hEq']
  ring

theorem complexGamma_ratio_ne_zero (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    Complex.Gammaℂ (s : ℂ) / Complex.Gammaℂ ((1 - s : ℝ) : ℂ) ≠ 0 := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  apply div_ne_zero
  · exact mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)))
      (Complex.Gamma_ne_zero_of_re_pos (by simpa using hs))
  · exact mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)))
      (Complex.Gamma_ne_zero_of_re_pos (by simpa using sub_pos.mpr hs1))

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Tate.AnnularTensorProfiles
section










namespace DedekindZetaZeroFree
namespace TateTensorProfile

noncomputable section
open scoped Classical NumberField SchwartzMap
open NumberField IsDedekindDomain MeasureTheory

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

local instance archMeasurable : MeasurableSpace (InfiniteAdeleRing F) := borel _
local instance archBorel : BorelSpace (InfiniteAdeleRing F) := ⟨rfl⟩

local instance completionMeasurable (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _
local instance completionBorel (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

def additiveMeasure : Measure (SLocalProduct F S) :=
  (Measure.map (PoissonArch.infiniteAdeleToSpace F).symm
      (PoissonArch.traceMeasure F)).prod
    (Measure.pi (fun v : S => localNormalizedHaar F v.val))

def modulus (x : SLocalProduct F S) : ℝ :=
  ‖x.1‖ * ∏ v : S, ‖x.2 v‖

def multiplicativeDensityConstant : ℝ :=
  ((2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces F : ℝ)⁻¹ *
    ∏ v : S,
      ((1 - (TateFiniteShell.q F v.val : ℝ)⁻¹) *
        localHalfDifferentFactor F v.val)⁻¹

def multiplicativeMeasure : Measure (SLocalProduct F S) :=
  ((additiveMeasure F S).restrict {x | IsUnit x}).withDensity
    (fun x => ENNReal.ofReal (multiplicativeDensityConstant F S / modulus F S x))

def fourier (W : SLocalProduct F S → ℂ) (y : SLocalProduct F S) : ℂ :=
  ∫ x, W x * (sLocalTraceCharacter F S (-(x * y)) : ℂ) ∂additiveMeasure F S

def normMellin (W : SLocalProduct F S → ℂ) (s : ℝ) : ℂ :=
  ∫ x, fourier F S W x * ((modulus F S x : ℂ) ^ (s : ℂ))
    ∂multiplicativeMeasure F S

def archTensor (f : (v : {v : InfinitePlace F // v.IsComplex}) → ℂ → ℂ)
    (x : PoissonArch.Space F) : ℂ :=
  ∏ v, f v ((mixedEmbedding.euclidean.toMixed F x).2 v)

 instance realPlacesEmpty : IsEmpty {v : InfinitePlace F // v.IsReal} :=
  ⟨fun v => (InfinitePlace.not_isReal_iff_isComplex.mpr
    (NumberField.IsTotallyComplex.isComplex v.val)) v.property⟩

def coordinateTensor
    (f : (v : {v : InfinitePlace F // v.IsComplex}) → ℂ → ℂ)
    (x : SLocalProduct F S) : ℂ :=
  archTensor F f (PoissonArch.infiniteAdeleToSpace F x.1) *
    ∏ v : S, TateFiniteShell.annularTest F v.val (x.2 v)

theorem complexAnnular_zero_not_tsupport (f : ℂ → ℂ) (hf : IsComplexAnnular f) :
    (0 : ℂ) ∉ tsupport f := by
  obtain ⟨a, b, ha, hab, hs⟩ := hf.2.2
  intro h
  have := (hs h).1
  exact (not_le.mpr ha) (by simpa using this)

theorem coordinateTensor_ne_zero
    (f : (v : {v : InfinitePlace F // v.IsComplex}) → ℂ → ℂ)
    (hf : ∀ v, f v ≠ 0) : coordinateTensor F S f ≠ 0 := by
  have hpoints : ∀ v, ∃ z, f v z ≠ 0 := by
    intro v
    by_contra h
    exact hf v (funext (by simpa using not_exists.mp h))
  choose z hz using hpoints
  let x : SLocalProduct F S :=
    ⟨(InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (0, z), fun _ => 1⟩
  have hx : coordinateTensor F S f x ≠ 0 := by
    simp only [coordinateTensor, archTensor, x,
      PoissonArch.infiniteAdeleToSpace_coordinates, RingEquiv.apply_symm_apply]
    apply mul_ne_zero
    · exact Finset.prod_ne_zero_iff.mpr (fun v hv => hz v)
    · apply Finset.prod_ne_zero_iff.mpr
      intro v hv
      have hmem := (TateFiniteShell.mem_unitShell_iff F v.val 1).mpr (map_one _)
      simp [TateFiniteShell.annularTest, hmem]
  intro h
  exact hx (congrFun h x)

theorem archTensor_integral_zero
    (f : (v : {v : InfinitePlace F // v.IsComplex}) → ℂ → ℂ)
    (v₀ : {v : InfinitePlace F // v.IsComplex})
    (hzero : ∫ z : ℂ, f v₀ z = 0) :
    (∫ x, archTensor F f x ∂PoissonArch.traceMeasure F) = 0 := by
  rw [PoissonArch.traceMeasure, integral_smul_measure]
  have h : (∫ x : PoissonArch.Space F, archTensor F f x) = 0 := by
    unfold archTensor
    rw [(mixedEmbedding.euclidean.volumePreserving_toMixed F).integral_comp
      (mixedEmbedding.euclidean.toMixed F).toHomeomorph.measurableEmbedding
      (fun x => ∏ v, f v (x.2 v))]
    change (∫ x : mixedEmbedding.mixedSpace F, ∏ v, f v (x.2 v)) = 0
    rw [Measure.volume_eq_prod]
    have hi := integral_prod_mul (μ := volume) (ν := volume)
      (fun _ : ({v : InfinitePlace F // v.IsReal} → ℝ) => (1 : ℂ))
      (fun x : ({v : InfinitePlace F // v.IsComplex} → ℂ) => ∏ v, f v (x v))
    simp only [one_mul] at hi
    rw [hi]
    simp_rw [volume_pi]
    rw [integral_fintype_prod_eq_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ v₀) hzero, mul_zero]
  rw [h, smul_zero]

set_option backward.isDefEq.respectTransparency false in

theorem coordinateTensor_fourier_zero
    (f : (v : {v : InfinitePlace F // v.IsComplex}) → ℂ → ℂ)
    (v₀ : {v : InfinitePlace F // v.IsComplex})
    (hzero : ∫ z : ℂ, f v₀ z = 0) :
    fourier F S (coordinateTensor F S f) 0 = 0 := by
  simp only [fourier, mul_zero, neg_zero, AddChar.map_zero_eq_one,
    mul_one]
  simp only [Circle.coe_one, mul_one]
  unfold additiveMeasure coordinateTensor
  rw [integral_prod_mul
    (fun x : InfiniteAdeleRing F => archTensor F f (PoissonArch.infiniteAdeleToSpace F x))
    (fun x : ((v : S) → v.val.adicCompletion F) =>
      ∏ v : S, TateFiniteShell.annularTest F v.val (x v))]
  have harch :
      (∫ x : InfiniteAdeleRing F, archTensor F f (PoissonArch.infiniteAdeleToSpace F x)
        ∂Measure.map (PoissonArch.infiniteAdeleToSpace F).symm (PoissonArch.traceMeasure F)) = 0 := by
    change (∫ x : InfiniteAdeleRing F,
      archTensor F f (PoissonArch.infiniteAdeleToSpace F x)
      ∂Measure.map (PoissonArch.infiniteAdeleToSpace F).symm.toHomeomorph.toMeasurableEquiv
        (PoissonArch.traceMeasure F)) = 0
    rw [integral_map_equiv (PoissonArch.infiniteAdeleToSpace F).symm.toHomeomorph.toMeasurableEquiv]
    convert archTensor_integral_zero F f v₀ hzero using 1
    congr 1
    funext x
    exact congrArg (archTensor F f) ((PoissonArch.infiniteAdeleToSpace F).apply_symm_apply x)
  rw [harch, zero_mul]

theorem archTensor_integral
    (f : (v : {v : InfinitePlace F // v.IsComplex}) → ℂ → ℂ) :
    (∫ x, archTensor F f x ∂PoissonArch.traceMeasure F) =
      (PoissonArch.haarScalar F : ℂ) * ∏ v, ∫ z : ℂ, f v z := by
  rw [PoissonArch.traceMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (PoissonArch.haarScalar_pos F).le]
  change (PoissonArch.haarScalar F : ℂ) * _ = _
  congr 1
  have hm := (mixedEmbedding.euclidean.volumePreserving_toMixed F).integral_comp
    (mixedEmbedding.euclidean.toMixed F).toHomeomorph.measurableEmbedding
    (fun x : mixedEmbedding.mixedSpace F => ∏ v, f v (x.2 v))
  change (∫ x, archTensor F f x) = _ at hm ⊢
  rw [hm]
  have hp := integral_prod_mul
    (μ := (volume : Measure ({v : InfinitePlace F // v.IsReal} → ℝ)))
    (ν := (volume : Measure ({v : InfinitePlace F // v.IsComplex} → ℂ)))
    (fun _ => (1 : ℂ)) (fun x => ∏ v, f v (x v))
  simp only [one_mul] at hp
  rw [Measure.volume_eq_prod]
  rw [hp]
  simp only [integral_const, Measure.real, volume_pi, Measure.pi_univ,
    Finset.prod_of_isEmpty, ENNReal.toReal_one, one_smul, one_mul]
  exact integral_fintype_prod_eq_prod f

 def complexPlacesEquiv : InfinitePlace F ≃ {v : InfinitePlace F // v.IsComplex} where
  toFun v := ⟨v, NumberField.IsTotallyComplex.isComplex v⟩
  invFun v := v.val
  left_inv _ := rfl
  right_inv _ := rfl
private theorem complex_phase (v : {v : InfinitePlace F // v.IsComplex})
    (x y : InfiniteAdeleRing F) :
    (archTraceCharacter v.val ((-(x * y)) v.val) : ℂ) =
      Complex.exp (((-4 * Real.pi *
        (((InfiniteAdeleRing.ringEquiv_mixedSpace F x).2 v) *
          ((InfiniteAdeleRing.ringEquiv_mixedSpace F y).2 v)).re : ℝ) : ℂ) * Complex.I) := by
  rw [archTraceCharacter_of_isComplex v.val v.property, Circle.coe_exp]
  simp only [Pi.neg_apply, Pi.mul_apply, map_neg, map_mul,
    InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply, Complex.neg_re,
    InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
  change Complex.exp (↑(2 * Real.pi * (2 *
    ((InfinitePlace.Completion.extensionEmbedding v.val) (-(x v.val * y v.val))).re)) * Complex.I) = _
  simp only [map_neg, map_mul, Complex.neg_re]
  congr 2
  push_cast
  ring
private theorem arch_phase (x y : InfiniteAdeleRing F) :
    (∏ v : InfinitePlace F, (archTraceCharacter v ((-(x*y)) v) : ℂ)) =
      ∏ v : {v : InfinitePlace F // v.IsComplex},
        Complex.exp (((-4 * Real.pi *
          (((InfiniteAdeleRing.ringEquiv_mixedSpace F x).2 v) *
            ((InfiniteAdeleRing.ringEquiv_mixedSpace F y).2 v)).re : ℝ) : ℂ) * Complex.I) := by
  apply Fintype.prod_equiv (complexPlacesEquiv F)
  intro v
  exact complex_phase F (complexPlacesEquiv F v) x y

theorem archTensor_traceFourier
    (f : (v : {v : InfinitePlace F // v.IsComplex}) → ℂ → ℂ)
    (y : PoissonArch.Space F) :
    PoissonArch.traceFourier F (archTensor F f) y =
      ∏ v, complexTraceFourier (f v) ((mixedEmbedding.euclidean.toMixed F y).2 v) := by
  have hphase (x : PoissonArch.Space F) :
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (PoissonArch.tracePairing F x y : ℂ)) =
        ∏ v : {v : InfinitePlace F // v.IsComplex},
          Complex.exp (((-4 * Real.pi *
            (((mixedEmbedding.euclidean.toMixed F x).2 v) *
              ((mixedEmbedding.euclidean.toMixed F y).2 v)).re : ℝ) : ℂ) * Complex.I) := by
    rw [PoissonArch.tracePairing]
    simp only [Finset.sum_of_isEmpty, zero_add]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    ring
  unfold PoissonArch.traceFourier
  simp_rw [hphase, archTensor, ← Finset.prod_mul_distrib]
  change (∫ x, archTensor F (fun v z => f v z *
    Complex.exp (↑(-4 * Real.pi * (z * (mixedEmbedding.euclidean.toMixed F y).2 v).re) * Complex.I)) x
    ∂PoissonArch.traceMeasure F) = _
  rw [archTensor_integral]
  simp only [complexTraceFourier, Finset.prod_mul_distrib, Finset.prod_const,
    PoissonArch.haarScalar, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rfl
set_option backward.isDefEq.respectTransparency false in

theorem coordinateTensor_fourier
    (f : (v : {v : InfinitePlace F // v.IsComplex}) → ℂ → ℂ)
    (y : SLocalProduct F S) :
    fourier F S (coordinateTensor F S f) y =
      (∏ v, complexTraceFourier (f v)
        ((InfiniteAdeleRing.ringEquiv_mixedSpace F y.1).2 v)) *
      ∏ v : S, TateFiniteShell.fourier F v.val (localFiniteCharacter F v.val)
        (localNormalizedHaar F v.val) (TateFiniteShell.annularTest F v.val) (y.2 v) := by
  have hcoe {ι : Type} (t : Finset ι) (g : ι → Circle) :
      ((∏ i ∈ t, g i : Circle) : ℂ) = ∏ i ∈ t, (g i : ℂ) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih => simp [hi, Circle.coe_mul, ih]
  have hfactor (x : SLocalProduct F S) :
      coordinateTensor F S f x * (sLocalTraceCharacter F S (-(x * y)) : ℂ) =
      (archTensor F f (PoissonArch.infiniteAdeleToSpace F x.1) *
        ∏ v : InfinitePlace F, (archTraceCharacter v (-(x.1 v * y.1 v)) : ℂ)) *
      ∏ v : S, (TateFiniteShell.annularTest F v.val (x.2 v) *
        (localFiniteCharacter F v.val (-(x.2 v * y.2 v)) : ℂ)) := by
    rw [sLocalTraceCharacter_apply]
    simp only [Circle.coe_mul, SubmonoidClass.coe_finsetProd, coordinateTensor,
      Prod.fst_neg, Prod.fst_mul, Prod.snd_neg, Prod.snd_mul, Pi.neg_apply, Pi.mul_apply,
      Finset.prod_mul_distrib]
    simp only [hcoe]
    change (archTensor F f (PoissonArch.infiniteAdeleToSpace F x.1) *
      ∏ v : S, TateFiniteShell.annularTest F v.val (x.2 v)) *
        ((∏ v : InfinitePlace F, (archTraceCharacter v (-(x.1 v * y.1 v)) : ℂ)) *
        (∏ v : S, (localFiniteCharacter F v.val (-(x.2 v * y.2 v)) : ℂ))) = _
    ring
  unfold fourier additiveMeasure
  simp_rw [hfactor]
  rw [integral_prod_mul
    (fun x : InfiniteAdeleRing F => archTensor F f (PoissonArch.infiniteAdeleToSpace F x) *
      ∏ v : InfinitePlace F, (archTraceCharacter v (-(x v * y.1 v)) : ℂ))
    (fun x : ((v : S) → v.val.adicCompletion F) =>
      ∏ v : S, TateFiniteShell.annularTest F v.val (x v) *
        (localFiniteCharacter F v.val (-(x v * y.2 v)) : ℂ))]
  rw [integral_fintype_prod_eq_prod
    (μ := fun v : S => localNormalizedHaar F v.val)
    (fun (v : S) (x : v.val.adicCompletion F) =>
      TateFiniteShell.annularTest F v.val x *
        (localFiniteCharacter F v.val (-(x * y.2 v)) : ℂ))]
  congr 1
  swap
  · simp only [TateFiniteShell.fourier, neg_mul]
  have hap (x : InfiniteAdeleRing F) :
      (∏ v : InfinitePlace F, (archTraceCharacter v (-(x v * y.1 v)) : ℂ)) =
        ∏ v : {v : InfinitePlace F // v.IsComplex},
          Complex.exp (↑(-4 * Real.pi *
            (((InfiniteAdeleRing.ringEquiv_mixedSpace F x).2 v) *
              ((InfiniteAdeleRing.ringEquiv_mixedSpace F y.1).2 v)).re) * Complex.I) :=
    arch_phase F x y.1
  simp_rw [hap]
  have he : MeasurableEmbedding ((PoissonArch.infiniteAdeleToSpace F).symm :
      PoissonArch.Space F → InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).symm.toHomeomorph.measurableEmbedding
  rw [he.integral_map]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  have hy := PoissonArch.infiniteAdeleToSpace_coordinates F y.1
  have hx (x : PoissonArch.Space F) :
      InfiniteAdeleRing.ringEquiv_mixedSpace F ((PoissonArch.infiniteAdeleToSpace F).symm x) =
        mixedEmbedding.euclidean.toMixed F x := by
    rw [← PoissonArch.infiniteAdeleToSpace_coordinates,
      ContinuousLinearEquiv.apply_symm_apply]
  simp_rw [hx, ← hy]
  rw [← archTensor_traceFourier]
  unfold PoissonArch.traceFourier
  congr 1
  funext x
  congr 1
  rw [PoissonArch.tracePairing]
  simp only [Finset.sum_of_isEmpty, zero_add]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  ring

theorem modulus_nonneg (x : SLocalProduct F S) : 0 ≤ modulus F S x := by
  exact mul_nonneg
    (by rw [InfiniteAdeleRing.norm_def]; positivity)
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _))

theorem modulus_measurable : Measurable (modulus F S) := by
  unfold modulus
  apply Measurable.mul
  · simp only [InfiniteAdeleRing.norm_def]
    apply Finset.measurable_prod
    intro v hv
    have hm : Measurable (fun x : InfiniteAdeleRing F => ‖x v‖) :=
      (continuous_apply v).norm.measurable
    exact (hm.comp measurable_fst).pow_const v.mult
  · apply Finset.measurable_prod
    intro v hv
    exact ((measurable_pi_apply v).comp measurable_snd).norm

theorem multiplicativeDensityConstant_pos : 0 < multiplicativeDensityConstant F S := by
  unfold multiplicativeDensityConstant
  apply mul_pos
  · exact inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) _)
  · apply Finset.prod_pos
    intro v hv
    apply inv_pos.mpr
    apply mul_pos _ (localHalfDifferentFactor_pos F v.val)
    apply sub_pos.mpr
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast finiteCompletion_residueCard_gt_one F v.val

theorem multiplicative_integral (g : SLocalProduct F S → ℂ) :
    (∫ x, g x ∂multiplicativeMeasure F S) =
      ∫ x in {x | IsUnit x},
        (multiplicativeDensityConstant F S / modulus F S x) • g x
        ∂additiveMeasure F S := by
  unfold multiplicativeMeasure
  have hd : Measurable (fun x : SLocalProduct F S =>
      ENNReal.ofReal (multiplicativeDensityConstant F S / modulus F S x)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div (modulus_measurable F S))
  rw [integral_withDensity_eq_integral_toReal_smul hd
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) g]
  simp only [ENNReal.toReal_ofReal (div_nonneg
    (multiplicativeDensityConstant_pos F S).le (modulus_nonneg F S _))]

theorem modulus_pos_of_isUnit (x : SLocalProduct F S) (hx : IsUnit x) :
    0 < modulus F S x := by
  obtain ⟨ha, hb⟩ := Prod.isUnit_iff.mp hx
  unfold modulus
  apply mul_pos
  · rw [InfiniteAdeleRing.norm_def]
    apply Finset.prod_pos
    intro v hv
    apply pow_pos
    exact norm_pos_iff.mpr (isUnit_iff_ne_zero.mp (Pi.isUnit_iff.mp ha v))
  · apply Finset.prod_pos
    intro v hv
    exact norm_pos_iff.mpr (isUnit_iff_ne_zero.mp (Pi.isUnit_iff.mp hb v))

theorem normMellin_additive_integral
    (W : SLocalProduct F S → ℂ) (s : ℝ) :
    normMellin F S W s =
      ∫ x in {x | IsUnit x},
        (multiplicativeDensityConstant F S / modulus F S x) •
          (fourier F S W x * (modulus F S x ^ s : ℝ))
        ∂additiveMeasure F S := by
  unfold normMellin
  rw [multiplicative_integral]
  simp_rw [← Complex.ofReal_cpow (modulus_nonneg F S _)]

theorem modulus_pos_iff (x : SLocalProduct F S) : 0 < modulus F S x ↔ IsUnit x := by
  refine ⟨?_, modulus_pos_of_isUnit F S x⟩
  intro hx
  apply Prod.isUnit_iff.mpr
  constructor
  · apply Pi.isUnit_iff.mpr
    intro v
    apply isUnit_iff_ne_zero.mpr
    intro hv
    have hn : ‖x.1‖ = 0 := by
      rw [InfiniteAdeleRing.norm_def]
      apply Finset.prod_eq_zero (Finset.mem_univ v)
      rw [hv, norm_zero]
      exact zero_pow (by
        unfold InfinitePlace.mult
        split_ifs <;> norm_num)
    simpa [modulus, hn] using hx
  · apply Pi.isUnit_iff.mpr
    intro v
    apply isUnit_iff_ne_zero.mpr
    intro hv
    have hn : (∏ v : S, ‖x.2 v‖) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
    change 0 < ‖x.1‖ * (∏ v : S, ‖x.2 v‖) at hx
    rw [hn, mul_zero] at hx
    exact (lt_irrefl 0) hx

theorem measurableSet_units : MeasurableSet {x : SLocalProduct F S | IsUnit x} := by
  have heq : {x : SLocalProduct F S | IsUnit x} = {x | 0 < modulus F S x} := by
    ext x
    exact (modulus_pos_iff F S x).symm
  rw [heq]
  exact measurableSet_lt measurable_const (modulus_measurable F S)

theorem normMellin_weighted_additive
    (W : SLocalProduct F S → ℂ) (s : ℝ) :
    normMellin F S W s = multiplicativeDensityConstant F S •
      ∫ x in {x | IsUnit x}, fourier F S W x * (modulus F S x ^ (s - 1) : ℝ)
        ∂additiveMeasure F S := by
  rw [normMellin_additive_integral, ← integral_smul]
  apply setIntegral_congr_fun (measurableSet_units F S)
  intro x hx
  dsimp only
  rw [Real.rpow_sub_one (modulus_pos_of_isUnit F S x hx).ne']
  simp only [Complex.real_smul, Complex.ofReal_div]
  ring

theorem modulus_rpow (x : SLocalProduct F S) (r : ℝ) :
    modulus F S x ^ r = ‖x.1‖ ^ r * ∏ v : S, ‖x.2 v‖ ^ r := by
  rw [modulus, Real.mul_rpow
    (by rw [InfiniteAdeleRing.norm_def]; positivity)
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _))]
  congr 1
  exact (Real.finsetProd_rpow Finset.univ (fun v : S => ‖x.2 v‖)
    (fun _ _ => norm_nonneg _) r).symm

theorem weighted_tensor_integral
    (gArch : InfiniteAdeleRing F → ℂ)
    (g : (v : S) → v.val.adicCompletion F → ℂ) (r : ℝ) :
    (∫ x in {x : SLocalProduct F S | IsUnit x},
      (gArch x.1 * ∏ v : S, g v (x.2 v)) * (modulus F S x ^ r : ℝ)
      ∂additiveMeasure F S) =
    (∫ a in {a : InfiniteAdeleRing F | IsUnit a},
      gArch a * (‖a‖ ^ r : ℝ)
      ∂Measure.map (PoissonArch.infiniteAdeleToSpace F).symm (PoissonArch.traceMeasure F)) *
    ∏ v : S, ∫ z in ({0}ᶜ : Set (v.val.adicCompletion F)),
      g v z * (‖z‖ ^ r : ℝ) ∂localNormalizedHaar F v.val := by
  letI : SFinite (PoissonArch.traceMeasure F) := by
    unfold PoissonArch.traceMeasure
    infer_instance
  have hset : {x : SLocalProduct F S | IsUnit x} =
      {a : InfiniteAdeleRing F | IsUnit a} ×ˢ
      Set.pi Set.univ (fun v : S => ({0}ᶜ : Set (v.val.adicCompletion F))) := by
    ext x
    simp [Prod.isUnit_iff, Pi.isUnit_iff, isUnit_iff_ne_zero]
  have hfactor (x : SLocalProduct F S) :
      (gArch x.1 * ∏ v : S, g v (x.2 v)) * (modulus F S x ^ r : ℝ) =
      (gArch x.1 * (‖x.1‖ ^ r : ℝ)) *
        ∏ v : S, (g v (x.2 v) * (‖x.2 v‖ ^ r : ℝ)) := by
    rw [modulus_rpow]
    push_cast
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hfactor]
  rw [hset, additiveMeasure, setIntegral_prod_mul
    (fun a : InfiniteAdeleRing F => gArch a * (‖a‖ ^ r : ℝ))
    (fun z : (v : S) → v.val.adicCompletion F => ∏ v, g v (z v) * (‖z v‖ ^ r : ℝ))]
  congr 1
  rw [Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (fun v z => g v z * (‖z‖ ^ r : ℝ))

theorem coordinateTensor_normMellin_product
    (f : (v : {v : InfinitePlace F // v.IsComplex}) → ℂ → ℂ) (s : ℝ) :
    normMellin F S (coordinateTensor F S f) s = multiplicativeDensityConstant F S •
      ((∫ a in {a : InfiniteAdeleRing F | IsUnit a},
        ((∏ v, complexTraceFourier (f v)
          ((InfiniteAdeleRing.ringEquiv_mixedSpace F a).2 v)) * (‖a‖ ^ (s - 1) : ℝ))
        ∂Measure.map (PoissonArch.infiniteAdeleToSpace F).symm (PoissonArch.traceMeasure F)) *
      ∏ v : S, ∫ z in ({0}ᶜ : Set (v.val.adicCompletion F)),
        TateFiniteShell.fourier F v.val (localFiniteCharacter F v.val)
          (localNormalizedHaar F v.val) (TateFiniteShell.annularTest F v.val) z *
          (‖z‖ ^ (s - 1) : ℝ) ∂localNormalizedHaar F v.val) := by
  rw [normMellin_weighted_additive]
  simp_rw [coordinateTensor_fourier F S f]
  exact congrArg (fun z : ℂ => multiplicativeDensityConstant F S • z)
    (weighted_tensor_integral F S
      (fun a => ∏ v, complexTraceFourier (f v)
        ((InfiniteAdeleRing.ringEquiv_mixedSpace F a).2 v))
      (fun v => TateFiniteShell.fourier F v.val (localFiniteCharacter F v.val)
        (localNormalizedHaar F v.val) (TateFiniteShell.annularTest F v.val)) (s - 1))

theorem arch_norm_coordinates (a : InfiniteAdeleRing F) :
    ‖a‖ = ∏ v : {v : InfinitePlace F // v.IsComplex},
      ‖(InfiniteAdeleRing.ringEquiv_mixedSpace F a).2 v‖ ^ 2 := by
  rw [InfiniteAdeleRing.norm_def]
  apply Fintype.prod_equiv (complexPlacesEquiv F)
  intro v
  have hv := NumberField.IsTotallyComplex.isComplex v
  change ‖a v‖ ^ v.mult = ‖InfinitePlace.Completion.extensionEmbedding v (a v)‖ ^ 2
  rw [show v.mult = 2 from InfinitePlace.mult_isComplex ⟨v, hv⟩]
  have he := InfinitePlace.Completion.isometry_extensionEmbedding v
  have hz : InfinitePlace.Completion.extensionEmbedding v 0 = 0 := map_zero _
  have hn := he.dist_eq (a v) 0
  simpa only [dist_zero_right, hz] using congrArg (fun r : ℝ => r ^ 2) hn.symm

theorem arch_weighted_integral
    (g : (v : {v : InfinitePlace F // v.IsComplex}) → ℂ → ℂ)
    (s : ℝ) (hs : s ≠ 1) :
    (∫ a in {a : InfiniteAdeleRing F | IsUnit a},
      (∏ v, g v ((InfiniteAdeleRing.ringEquiv_mixedSpace F a).2 v)) * (‖a‖ ^ (s - 1) : ℝ)
      ∂Measure.map (PoissonArch.infiniteAdeleToSpace F).symm (PoissonArch.traceMeasure F)) =
      (PoissonArch.haarScalar F : ℂ) *
        ∏ v, ∫ z : ℂ, complexNormMellinIntegrand (g v) s z := by
  have hz : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hvanish (a : InfiniteAdeleRing F) (ha : a ∉ {a | IsUnit a}) :
      (∏ v, g v ((InfiniteAdeleRing.ringEquiv_mixedSpace F a).2 v)) *
        (‖a‖ ^ (s - 1) : ℝ) = 0 := by
    rw [InfiniteAdeleRing.norm_eq_zero_of_not_isUnit ha, Real.zero_rpow hz,
      Complex.ofReal_zero, mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hvanish]
  have he : MeasurableEmbedding ((PoissonArch.infiniteAdeleToSpace F).symm :
      PoissonArch.Space F → InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).symm.toHomeomorph.measurableEmbedding
  rw [he.integral_map]
  have hfactor (a : InfiniteAdeleRing F) :
      (∏ v, g v ((InfiniteAdeleRing.ringEquiv_mixedSpace F a).2 v)) * (‖a‖ ^ (s - 1) : ℝ) =
      ∏ v, complexNormMellinIntegrand (g v) s
        ((InfiniteAdeleRing.ringEquiv_mixedSpace F a).2 v) := by
    rw [arch_norm_coordinates,
      ← Real.finsetProd_rpow Finset.univ _ (fun _ _ => sq_nonneg _) (s - 1)]
    push_cast
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v hv
    unfold complexNormMellinIntegrand
    split_ifs with h
    · rw [h, norm_zero, zero_pow (by norm_num), Real.zero_rpow hz,
        Complex.ofReal_zero, mul_zero]
    · rfl
  simp_rw [hfactor]
  have hc (x : PoissonArch.Space F) :
      InfiniteAdeleRing.ringEquiv_mixedSpace F ((PoissonArch.infiniteAdeleToSpace F).symm x) =
        mixedEmbedding.euclidean.toMixed F x := by
    rw [← PoissonArch.infiniteAdeleToSpace_coordinates,
      ContinuousLinearEquiv.apply_symm_apply]
  simp_rw [hc]
  exact archTensor_integral F (fun v => complexNormMellinIntegrand (g v) s)

theorem coordinateTensor_normMellin_ne_zero_of_factors
    (f : (v : {v : InfinitePlace F // v.IsComplex}) → ℂ → ℂ)
    (s : ℝ) (hs : s ≠ 1)
    (ha : ∀ v, complexNormMellin (complexTraceFourier (f v)) s ≠ 0)
    (hg : ∀ v : S, (∫ z in ({0}ᶜ : Set (v.val.adicCompletion F)),
      TateFiniteShell.fourier F v.val (localFiniteCharacter F v.val)
        (localNormalizedHaar F v.val) (TateFiniteShell.annularTest F v.val) z *
        (‖z‖ ^ (s - 1) : ℝ) ∂localNormalizedHaar F v.val) ≠ 0) :
    normMellin F S (coordinateTensor F S f) s ≠ 0 := by
  rw [coordinateTensor_normMellin_product,
    arch_weighted_integral F (fun v => complexTraceFourier (f v)) s hs]
  simp only [Complex.real_smul]
  apply mul_ne_zero
  · exact Complex.ofReal_ne_zero.mpr (multiplicativeDensityConstant_pos F S).ne'
  · apply mul_ne_zero
    · apply mul_ne_zero
      · exact Complex.ofReal_ne_zero.mpr (PoissonArch.haarScalar_pos F).ne'
      · apply Finset.prod_ne_zero_iff.mpr
        intro v hv
        intro hz
        apply ha v
        simp only [complexNormMellin, hz, mul_zero]
    · exact Finset.prod_ne_zero_iff.mpr (fun v _ => hg v)

end
end TateTensorProfile
end DedekindZetaZeroFree

section

namespace DedekindZetaZeroFree
namespace TateTensorProfile

noncomputable section
open scoped Classical NumberField SchwartzMap
open NumberField IsDedekindDomain MeasureTheory

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

theorem archTensor_integrable_of_factors
    (g : (v : {v : InfinitePlace F // v.IsComplex}) → ℂ → ℂ)
    (hg : ∀ v, Integrable (g v) (volume : Measure ℂ)) :
    Integrable (archTensor F g) (PoissonArch.traceMeasure F) := by
  have hp := Integrable.fintype_prod_dep hg
  have ha : Integrable (fun _ : {v : InfinitePlace F // v.IsReal} → ℝ => (1 : ℂ)) volume := by
    apply integrable_const_iff.mpr
    right
    constructor
    simp only [volume_pi, Measure.pi_univ, Finset.prod_of_isEmpty]
    exact ENNReal.one_lt_top
  have hi := ha.mul_prod hp
  simp only [one_mul] at hi
  rw [← volume_pi, ← Measure.volume_eq_prod] at hi
  have hm := (mixedEmbedding.euclidean.volumePreserving_toMixed F).integrable_comp_emb
    (mixedEmbedding.euclidean.toMixed F).toHomeomorph.measurableEmbedding
    (g := fun x : mixedEmbedding.mixedSpace F => ∏ v, g v (x.2 v))
  exact (hm.mpr hi).smul_measure ENNReal.ofReal_ne_top

end
end TateTensorProfile
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Tate.Local.HaarMellinComparison
section









namespace DedekindZetaZeroFree.TateSLocalComparison
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory

variable (F : Type) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

local instance archMeasurable : MeasurableSpace (InfiniteAdeleRing F) := borel _
local instance archBorel : BorelSpace (InfiniteAdeleRing F) := ⟨rfl⟩
local instance completionMeasurable (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _
local instance completionBorel (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩
theorem units_val_isEmbedding : Topology.IsEmbedding (Units.val : (SLocalProduct F S)ˣ → SLocalProduct F S) := by
  let e : (SLocalProduct F S)ˣ ≃ₜ
      ((InfiniteAdeleRing F)ˣ × ((v : S) → v.val.adicCompletion F)ˣ) := Homeomorph.prodUnits
  have ha : Topology.IsEmbedding (Units.val : (InfiniteAdeleRing F)ˣ → InfiniteAdeleRing F) := by
    exact (Topology.IsEmbedding.piMap (fun _ => Units.isEmbedding_val₀)).comp
      ContinuousMulEquiv.piUnits.toHomeomorph.isEmbedding
  have hb : Topology.IsEmbedding
      (Units.val : ((v : S) → v.val.adicCompletion F)ˣ → ((v : S) → v.val.adicCompletion F)) := by
    exact (Topology.IsEmbedding.piMap (fun _ => Units.isEmbedding_val₀)).comp
      ContinuousMulEquiv.piUnits.toHomeomorph.isEmbedding
  exact (ha.prodMap hb).comp e.isEmbedding
local instance unitsBorel : BorelSpace (SLocalProduct F S)ˣ := by
  constructor
  change (inferInstance : MeasurableSpace (SLocalProduct F S)).comap Units.val = borel _
  rw [BorelSpace.measurable_eq (α := SLocalProduct F S), ← borel_comap,
    ← (units_val_isEmbedding F S).isInducing.eq_induced]

theorem modulus_continuous [NumberField.IsTotallyComplex F] :
    Continuous (TateTensorProfile.modulus F S) := by
  unfold TateTensorProfile.modulus
  apply Continuous.mul
  · simp only [InfiniteAdeleRing.norm_def]
    exact continuous_finsetProd _ (fun v _ => ((continuous_apply v).comp continuous_fst).norm.pow _)
  · exact continuous_finsetProd _ (fun v _ => ((continuous_apply v).comp continuous_snd).norm)

theorem units_val_isOpenEmbedding [NumberField.IsTotallyComplex F] :
    Topology.IsOpenEmbedding (Units.val : (SLocalProduct F S)ˣ → SLocalProduct F S) := by
  refine ⟨units_val_isEmbedding F S, ?_⟩
  have heq : Set.range (Units.val : (SLocalProduct F S)ˣ → SLocalProduct F S) =
      {x | 0 < TateTensorProfile.modulus F S x} := by
    ext x
    change IsUnit x ↔ 0 < TateTensorProfile.modulus F S x
    exact (TateTensorProfile.modulus_pos_iff F S x).symm
  rw [heq]
  exact isOpen_lt continuous_const (modulus_continuous F S)

theorem modulus_mul [NumberField.IsTotallyComplex F] (x y : SLocalProduct F S) :
    TateTensorProfile.modulus F S (x * y) =
      TateTensorProfile.modulus F S x * TateTensorProfile.modulus F S y := by
  unfold TateTensorProfile.modulus
  have ha : ‖x.1 * y.1‖ = ‖x.1‖ * ‖y.1‖ := by
    rw [InfiniteAdeleRing.norm_def, InfiniteAdeleRing.norm_def, InfiniteAdeleRing.norm_def]
    change (∏ v, ‖x.1 v * y.1 v‖ ^ v.mult) = _
    simp only [norm_mul, mul_pow, Finset.prod_mul_distrib]
  simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, norm_mul, Finset.prod_mul_distrib, ha]
  ring

private theorem canonical_additive_haar (S : Finset (HeightOneSpectrum (𝓞 F)))
    [NumberField.IsTotallyComplex F] :
    (TateTensorProfile.additiveMeasure F S).IsAddHaarMeasure := by
  letI := PoissonArch.traceMeasure_isAddHaarMeasure F
  letI : ∀ v : S, (localNormalizedHaar F v.val).IsAddHaarMeasure :=
    fun v => localNormalizedHaar_isAddHaarMeasure F v.val
  letI := (PoissonArch.infiniteAdeleToSpace F).symm.isAddHaarMeasure_map
    (PoissonArch.traceMeasure F)
  unfold TateTensorProfile.additiveMeasure
  infer_instance

theorem additive_fourier_comparison (S : Finset (HeightOneSpectrum (𝓞 F)))
    [NumberField.IsTotallyComplex F]
    (μ : @Measure (SLocalProduct F S) (borel _))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F S) _ _ (borel _) μ) :
    ∃ b : ℝ, 0 < b ∧ ∀ (W : SLocalProduct F S → ℂ) (y : SLocalProduct F S),
      (∫ x, W x * (sLocalTraceCharacter F S (-x * y) : ℂ) ∂μ) =
        (b : ℂ) * TateTensorProfile.fourier F S W y := by
  letI := canonical_additive_haar F S
  letI : ∀ v : S, SecondCountableTopology (v.val.adicCompletion F) :=
    fun v => PoissonS.completion_secondCountable F v.val
  letI : SecondCountableTopology (InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).toHomeomorph.secondCountableTopology
  have heq := BorelSpace.measurable_eq (α := SLocalProduct F S)
  revert μ hμ
  rw [← heq]
  intro μ hμ
  letI := hμ
  let b := Measure.addHaarScalarFactor μ (TateTensorProfile.additiveMeasure F S)
  refine ⟨(b : ℝ), ?_, ?_⟩
  · exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ
      (TateTensorProfile.additiveMeasure F S)
  · intro W y
    rw [Measure.isAddLeftInvariant_eq_smul μ (TateTensorProfile.additiveMeasure F S),
      integral_smul_nnreal_measure]
    simp only [TateTensorProfile.fourier, neg_mul, Complex.real_smul]
    rfl

def canonicalUnitsMeasure (S : Finset (HeightOneSpectrum (𝓞 F)))
    [NumberField.IsTotallyComplex F] : Measure (SLocalProduct F S)ˣ :=
  Measure.comap Units.val ((TateTensorProfile.additiveMeasure F S).withDensity
    (fun x => ENNReal.ofReal (TateTensorProfile.multiplicativeDensityConstant F S /
      TateTensorProfile.modulus F S x)))

theorem canonicalUnitsMeasure_map (S : Finset (HeightOneSpectrum (𝓞 F)))
    [NumberField.IsTotallyComplex F] :
    Measure.map Units.val (canonicalUnitsMeasure F S) =
      TateTensorProfile.multiplicativeMeasure F S := by
  unfold canonicalUnitsMeasure TateTensorProfile.multiplicativeMeasure
  rw [(units_val_isOpenEmbedding F S).measurableEmbedding.map_comap]
  rw [restrict_withDensity (units_val_isOpenEmbedding F S).measurableEmbedding.measurableSet_range]
  rfl

theorem canonicalUnitsMeasure_integral (S : Finset (HeightOneSpectrum (𝓞 F)))
    [NumberField.IsTotallyComplex F] (g : SLocalProduct F S → ℂ) :
    (∫ y, g y.val ∂canonicalUnitsMeasure F S) =
      ∫ x, g x ∂TateTensorProfile.multiplicativeMeasure F S := by
  rw [← canonicalUnitsMeasure_map]
  exact ((units_val_isOpenEmbedding F S).measurableEmbedding.integral_map g).symm

theorem canonicalUnitsMeasure_left (S : Finset (HeightOneSpectrum (𝓞 F)))
    [NumberField.IsTotallyComplex F]
    (hscale : ∀ g : (SLocalProduct F S)ˣ,
      Measure.map (fun x : SLocalProduct F S => g.val * x) (TateTensorProfile.additiveMeasure F S) =
        (ENNReal.ofReal (TateTensorProfile.modulus F S g.val))⁻¹ •
          TateTensorProfile.additiveMeasure F S) :
    (canonicalUnitsMeasure F S).IsMulLeftInvariant := by
  let ev := (units_val_isOpenEmbedding F S).measurableEmbedding
  let D := fun x : SLocalProduct F S => ENNReal.ofReal
    (TateTensorProfile.multiplicativeDensityConstant F S / TateTensorProfile.modulus F S x)
  have hD : Measurable D :=
    ENNReal.measurable_ofReal.comp (measurable_const.div (TateTensorProfile.modulus_measurable F S))
  constructor
  intro g
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  change ((TateTensorProfile.additiveMeasure F S).withDensity D).comap Units.val
    ((fun x => g * x) ⁻¹' s) =
      ((TateTensorProfile.additiveMeasure F S).withDensity D).comap Units.val s
  rw [ev.comap_apply, ev.comap_apply]
  have hpre : Units.val '' ((fun x => g * x) ⁻¹' s) =
      (fun x : SLocalProduct F S => g.val * x) ⁻¹' (Units.val '' s) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨g * u, hu, by simp⟩
    · rintro ⟨u, hu, he⟩
      refine ⟨g⁻¹ * u, ?_, ?_⟩
      · simpa using hu
      · change (g⁻¹ * u).val = x
        simp only [Units.val_mul]
        rw [he]; simp
  rw [hpre, withDensity_apply _ (by exact (ev.measurableSet_image.mpr hs).preimage (by fun_prop)),
    withDensity_apply _ (ev.measurableSet_image.mpr hs)]
  have hmul (x : SLocalProduct F S) : D (g.val * x) =
      (ENNReal.ofReal (TateTensorProfile.modulus F S g.val))⁻¹ * D x := by
    dsimp [D]
    rw [modulus_mul]
    rw [show TateTensorProfile.multiplicativeDensityConstant F S /
        (TateTensorProfile.modulus F S g.val * TateTensorProfile.modulus F S x) =
        (TateTensorProfile.modulus F S g.val)⁻¹ *
          (TateTensorProfile.multiplicativeDensityConstant F S / TateTensorProfile.modulus F S x) by
          simp only [div_eq_mul_inv, mul_inv]; ring]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (TateTensorProfile.modulus_nonneg F S _)),
      ENNReal.ofReal_inv_of_pos (TateTensorProfile.modulus_pos_of_isUnit F S _ g.isUnit)]
  have hm := setLIntegral_map (μ := TateTensorProfile.additiveMeasure F S)
    (g := fun x : SLocalProduct F S => g.val * x)
    (s := Units.val '' s) (ev.measurableSet_image.mpr hs) hD (by fun_prop)
  rw [hscale, Measure.restrict_smul, lintegral_smul_measure] at hm
  simp only [ENNReal.smul_def, smul_eq_mul] at hm
  simp_rw [hmul] at hm
  rw [lintegral_const_mul _ hD] at hm
  exact (ENNReal.mul_right_inj
    (by simp)
    (by simp only [ne_eq, ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero, not_le];
        exact TateTensorProfile.modulus_pos_of_isUnit F S _ g.isUnit)).mp hm.symm
theorem canonicalUnitsMeasure_isHaar (S : Finset (HeightOneSpectrum (𝓞 F)))
    [NumberField.IsTotallyComplex F]
    [LocallyCompactSpace (SLocalProduct F S)]
    [hleft : (canonicalUnitsMeasure F S).IsMulLeftInvariant] :
    (canonicalUnitsMeasure F S).IsHaarMeasure := by
  letI := canonical_additive_haar F S
  letI : LocallyCompactSpace (SLocalProduct F S)ˣ :=
    (units_val_isOpenEmbedding F S).locallyCompactSpace
  let ev := (units_val_isOpenEmbedding F S).measurableEmbedding
  let D := fun x : SLocalProduct F S => ENNReal.ofReal
    (TateTensorProfile.multiplicativeDensityConstant F S / TateTensorProfile.modulus F S x)
  have hD : Measurable D :=
    ENNReal.measurable_ofReal.comp (measurable_const.div (TateTensorProfile.modulus_measurable F S))
  obtain ⟨K, hK, hKmem⟩ := exists_compact_mem_nhds (1 : (SLocalProduct F S)ˣ)
  have hint : (interior K).Nonempty := ⟨1, mem_interior_iff_mem_nhds.mpr hKmem⟩
  apply Measure.isHaarMeasure_of_isCompact_nonempty_interior _ K hK hint
  · unfold canonicalUnitsMeasure
    rw [ev.comap_apply]
    change ((TateTensorProfile.additiveMeasure F S).withDensity D) (Units.val '' K) ≠ 0
    apply mt (withDensity_apply_eq_zero (μ := TateTensorProfile.additiveMeasure F S)
      (s := Units.val '' K) hD).mp
    have heq : {x | D x ≠ 0} ∩ (Units.val '' K) = Units.val '' K := by
      apply Set.inter_eq_right.mpr
      rintro x ⟨u, hu, rfl⟩
      exact (ENNReal.ofReal_pos.mpr (div_pos (TateTensorProfile.multiplicativeDensityConstant_pos F S)
        (TateTensorProfile.modulus_pos_of_isUnit F S _ u.isUnit))).ne'
    rw [heq]
    have hpos : 0 < (TateTensorProfile.additiveMeasure F S) (Units.val '' interior K) :=
      ((units_val_isOpenEmbedding F S).isOpenMap _ isOpen_interior).measure_pos _ (hint.image _)
    exact (hpos.trans_le (measure_mono (Set.image_mono interior_subset))).ne'
  · unfold canonicalUnitsMeasure
    rw [ev.comap_apply, withDensity_apply _ ((hK.image Units.continuous_val).measurableSet)]
    have hc : ContinuousOn (fun x : SLocalProduct F S =>
        TateTensorProfile.multiplicativeDensityConstant F S / TateTensorProfile.modulus F S x)
        (Units.val '' K) := by
      apply ContinuousOn.div continuousOn_const (modulus_continuous F S).continuousOn
      rintro x ⟨u, hu, rfl⟩
      exact (TateTensorProfile.modulus_pos_of_isUnit F S _ u.isUnit).ne'
    have hi := ContinuousOn.integrableOn_compact (μ := TateTensorProfile.additiveMeasure F S)
      (hK.image Units.continuous_val) hc
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun x =>
      div_nonneg (TateTensorProfile.multiplicativeDensityConstant_pos F S).le
        (TateTensorProfile.modulus_nonneg F S x)))]
    exact ENNReal.ofReal_ne_top

theorem units_normMellin_comparison_of_canonicalHaar
    (S : Finset (HeightOneSpectrum (𝓞 F))) [NumberField.IsTotallyComplex F]
    [SecondCountableTopology (SLocalProduct F S)ˣ]
    [(canonicalUnitsMeasure F S).IsHaarMeasure]
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (hν : @Measure.IsHaarMeasure (SLocalProduct F S)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)) ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ (W : SLocalProduct F S → ℂ) (s : ℝ),
      (∫ y, TateTensorProfile.fourier F S W y.val *
        (TateTensorProfile.modulus F S y.val : ℂ) ^ (s : ℂ) ∂ν) =
        (c : ℂ) * TateTensorProfile.normMellin F S W s := by
  have heq := BorelSpace.measurable_eq (α := SLocalProduct F S)
  revert ν hν
  rw [← heq]
  intro ν hν
  letI := hν
  let c := Measure.haarScalarFactor ν (canonicalUnitsMeasure F S)
  refine ⟨(c : ℝ), ?_, ?_⟩
  · exact_mod_cast Measure.haarScalarFactor_pos_of_isHaarMeasure ν (canonicalUnitsMeasure F S)
  · intro W s
    rw [Measure.isMulLeftInvariant_eq_smul ν (canonicalUnitsMeasure F S),
      integral_smul_nnreal_measure,
      canonicalUnitsMeasure_integral F S
        (fun x => TateTensorProfile.fourier F S W x *
          (TateTensorProfile.modulus F S x : ℂ) ^ (s : ℂ))]
    simp only [TateTensorProfile.normMellin]
    rfl

theorem haar_fourierMellin_comparison_of_canonicalHaar
    (S : Finset (HeightOneSpectrum (𝓞 F))) [NumberField.IsTotallyComplex F]
    [SecondCountableTopology (SLocalProduct F S)ˣ]
    [(canonicalUnitsMeasure F S).IsHaarMeasure]
    (μ : @Measure (SLocalProduct F S) (borel _))
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F S) _ _ (borel _) μ)
    (hν : @Measure.IsHaarMeasure (SLocalProduct F S)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)) ν) :
    ∃ a : ℝ, 0 < a ∧ ∀ (W : SLocalProduct F S → ℂ) (s : ℝ),
      (∫ y, (∫ x, W x * (sLocalTraceCharacter F S (-x * y.val) : ℂ) ∂μ) *
        (TateTensorProfile.modulus F S y.val : ℂ) ^ (s : ℂ) ∂ν) =
        (a : ℂ) * TateTensorProfile.normMellin F S W s := by
  obtain ⟨b, hb, hfourier⟩ := additive_fourier_comparison F S μ hμ
  obtain ⟨c, hc, hmellin⟩ := units_normMellin_comparison_of_canonicalHaar F S ν hν
  refine ⟨b * c, mul_pos hb hc, ?_⟩
  intro W s
  simp_rw [hfourier, mul_assoc]
  rw [integral_const_mul, hmellin, Complex.ofReal_mul, mul_assoc]

theorem additiveMeasure_map_mul (S : Finset (HeightOneSpectrum (𝓞 F)))
    [NumberField.IsTotallyComplex F] (g : (SLocalProduct F S)ˣ) :
    Measure.map (fun x : SLocalProduct F S => g.val * x)
        (TateTensorProfile.additiveMeasure F S) =
      (ENNReal.ofReal (TateTensorProfile.modulus F S g.val))⁻¹ •
        TateTensorProfile.additiveMeasure F S := by
  letI : LocallyCompactSpace (InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).toHomeomorph.isOpenEmbedding.locallyCompactSpace
  letI : SecondCountableTopology (InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).toHomeomorph.secondCountableTopology
  letI := PoissonArch.traceMeasure_isAddHaarMeasure F
  letI := (PoissonArch.infiniteAdeleToSpace F).symm.isAddHaarMeasure_map
    (PoissonArch.traceMeasure F)
  let ga : (InfiniteAdeleRing F)ˣ :=
    Units.map (MonoidHom.fst (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)) g
  let gf : ((v : S) → v.val.adicCompletion F)ˣ :=
    Units.map (MonoidHom.snd (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)) g
  have ha := TateSLocalMeasurability.archimedean_map_mul F ga
  have hf := TateSLocalMeasurability.finite_map_mul F S gf
  unfold TateTensorProfile.additiveMeasure
  change Measure.map (Prod.map (fun x => ga.val * x) (fun x => gf.val * x)) _ = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), ha, hf,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  congr 1
  unfold TateTensorProfile.modulus
  change (ENNReal.ofReal ‖g.val.1‖)⁻¹ *
      (ENNReal.ofReal (∏ v : S, ‖g.val.2 v‖))⁻¹ =
    (ENNReal.ofReal (‖g.val.1‖ * ∏ v : S, ‖g.val.2 v‖))⁻¹
  rw [ENNReal.ofReal_mul (by
    simp only [InfiniteAdeleRing.norm_def]
    positivity), ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
      (Or.inl ENNReal.ofReal_ne_top)]

theorem haar_fourierMellin_comparison (S : Finset (HeightOneSpectrum (𝓞 F)))
    [NumberField.IsTotallyComplex F]
    (μ : @Measure (SLocalProduct F S) (borel _))
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F S) _ _ (borel _) μ)
    (hν : @Measure.IsHaarMeasure (SLocalProduct F S)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)) ν) :
    ∃ a : ℝ, 0 < a ∧ ∀ (W : SLocalProduct F S → ℂ) (s : ℝ),
      (∫ y, (∫ x, W x * (sLocalTraceCharacter F S (-x * y.val) : ℂ) ∂μ) *
        (TateTensorProfile.modulus F S y.val : ℂ) ^ (s : ℂ) ∂ν) =
        (a : ℂ) * TateTensorProfile.normMellin F S W s := by
  letI : ∀ v : S, LocallyCompactSpace (v.val.adicCompletion F) :=
    (PoissonS.finite_components_locallyCompact F S).1
  letI : LocallyCompactSpace (InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).toHomeomorph.isOpenEmbedding.locallyCompactSpace
  letI : ∀ v : S, SecondCountableTopology (v.val.adicCompletion F) :=
    fun v => PoissonS.completion_secondCountable F v.val
  letI : SecondCountableTopology (InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).toHomeomorph.secondCountableTopology
  letI : SecondCountableTopology (SLocalProduct F S)ˣ :=
    (units_val_isEmbedding F S).secondCountableTopology
  letI : (canonicalUnitsMeasure F S).IsMulLeftInvariant :=
    canonicalUnitsMeasure_left F S (additiveMeasure_map_mul F S)
  letI := canonicalUnitsMeasure_isHaar F S
  exact haar_fourierMellin_comparison_of_canonicalHaar F S μ ν hμ hν

end
end DedekindZetaZeroFree.TateSLocalComparison

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.ExteriorIdealEulerProducts
section









namespace DedekindZetaZeroFree.ExteriorIdealEuler

noncomputable section
open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]

def one (cS : Ideal (𝓞 F)) : ExteriorIdeal cS :=
  ⟨⊤, by simp⟩

def mul {cS : Ideal (𝓞 F)} (I J : ExteriorIdeal cS) : ExteriorIdeal cS :=
  ⟨I.val * J.val, mul_ne_zero I.property.1 J.property.1,
    by rw [Ideal.mul_sup_eq_of_coprime_left I.property.2]; exact J.property.2⟩

def pow {cS : Ideal (𝓞 F)} (I : ExteriorIdeal cS) (k : ℕ) : ExteriorIdeal cS :=
  ⟨I.val ^ k, pow_ne_zero k I.property.1, Ideal.pow_sup_eq_top I.property.2⟩

def PrimeIndex (cS : Ideal (𝓞 F)) :=
  {p : ExteriorIdeal cS // Prime p.val}

structure IsCoefficient {cS : Ideal (𝓞 F)} (a : ExteriorIdeal cS → ℂ) : Prop where
  map_one : a (one cS) = 1
  map_mul : ∀ I J : ExteriorIdeal cS, I.val ⊔ J.val = ⊤ →
    a (mul I J) = a I * a J
  norm_le_one : ∀ I : ExteriorIdeal cS, ‖a I‖ ≤ 1
  map_prime_pow : ∀ (p : PrimeIndex cS) (k : ℕ),
    a (pow p.val k) = a p.val ^ k

def summand {cS : Ideal (𝓞 F)} (a : ExteriorIdeal cS → ℂ) (s : ℂ)
    (I : ExteriorIdeal cS) : ℂ :=
  a I * (Ideal.absNorm I.val : ℂ) ^ (-s)

def primeTerm {cS : Ideal (𝓞 F)} (a : ExteriorIdeal cS → ℂ) (s : ℂ)
    (p : PrimeIndex cS) : ℂ :=
  summand a s p.val

def factor {cS : Ideal (𝓞 F)} (a : ExteriorIdeal cS → ℂ) (s : ℂ)
    (p : PrimeIndex cS) : ℂ :=
  (1 - primeTerm a s p)⁻¹

theorem summand_one {cS : Ideal (𝓞 F)} (a : ExteriorIdeal cS → ℂ)
    (ha : IsCoefficient a) (s : ℂ) : summand a s (one cS) = 1 := by
  unfold summand
  rw [ha.map_one]
  simp [one]

theorem summand_mul {cS : Ideal (𝓞 F)} (a : ExteriorIdeal cS → ℂ)
    (ha : IsCoefficient a) (s : ℂ) (I J : ExteriorIdeal cS)
    (h : I.val ⊔ J.val = ⊤) :
    summand a s (mul I J) = summand a s I * summand a s J := by
  unfold summand
  rw [ha.map_mul I J h]
  change a I * a J * (Ideal.absNorm (I.val * J.val) : ℂ) ^ (-s) = _
  rw [map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  ring

theorem summand_prime_pow {cS : Ideal (𝓞 F)} (a : ExteriorIdeal cS → ℂ)
    (ha : IsCoefficient a) (s : ℂ) (p : PrimeIndex cS) (k : ℕ) :
    summand a s (pow p.val k) = primeTerm a s p ^ k := by
  simp only [primeTerm, summand]
  rw [ha.map_prime_pow p k]
  change a p.val ^ k * (Ideal.absNorm (p.val.val ^ k) : ℂ) ^ (-s) = _
  rw [map_pow, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
    Complex.cpow_nat_mul, mul_pow]

theorem norm_summand_le {cS : Ideal (𝓞 F)}
    (a : ExteriorIdeal cS → ℂ) (ha : IsCoefficient a) (s : ℂ)
    (I : ExteriorIdeal cS) :
    ‖summand a s I‖ ≤ (idealNorm I.val) ^ (-s.re) := by
  have hq0 : 0 < idealNorm I.val := lt_of_lt_of_le zero_lt_one
    (idealNorm_ge_one _ I.property.1)
  have hc : (Ideal.absNorm I.val : ℂ) = (idealNorm I.val : ℂ) := by simp [idealNorm]
  rw [summand, norm_mul, hc, Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re]
  simpa using mul_le_mul_of_nonneg_right (ha.norm_le_one I)
    (Real.rpow_nonneg hq0.le (-s.re))

theorem summable_norm_summand {cS : Ideal (𝓞 F)}
    (a : ExteriorIdeal cS → ℂ) (ha : IsCoefficient a) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun I : ExteriorIdeal cS => ‖summand a s I‖) := by
  let incl : ExteriorIdeal cS → NonzeroIdeal F := fun I => ⟨I.val, I.property.1⟩
  have hi : Function.Injective incl := by
    intro I J h
    exact Subtype.ext (congrArg (fun J : NonzeroIdeal F => J.val) h)
  exact ((ideal_norm_rpow_summable F s.re hs).comp_injective hi).of_nonneg_of_le
    (fun I => norm_nonneg _) (norm_summand_le a ha s)

theorem norm_primeTerm_lt_one {cS : Ideal (𝓞 F)}
    (a : ExteriorIdeal cS → ℂ) (ha : IsCoefficient a) (s : ℂ) (hs : 1 < s.re)
    (p : PrimeIndex cS) : ‖primeTerm a s p‖ < 1 := by
  have hq : 2 ≤ idealNorm p.val.val := idealNorm_prime_ge_two _ p.property
  have hq0 : 0 < idealNorm p.val.val := by linarith
  calc
    ‖primeTerm a s p‖ ≤ (idealNorm p.val.val) ^ (-s.re) := norm_summand_le a ha s p.val
    _ ≤ (idealNorm p.val.val) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (idealNorm p.val.val)⁻¹ := Real.rpow_neg_one _
    _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq
    _ < 1 := by norm_num

theorem summable_norm_primeTerm {cS : Ideal (𝓞 F)}
    (a : ExteriorIdeal cS → ℂ) (ha : IsCoefficient a) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun p : PrimeIndex cS => ‖primeTerm a s p‖) :=
  (summable_norm_summand a ha s hs).comp_injective Subtype.val_injective

theorem inverse_factors_hasProd_ne_zero {cS : Ideal (𝓞 F)}
    (a : ExteriorIdeal cS → ℂ) (ha : IsCoefficient a) (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun p : PrimeIndex cS => 1 - primeTerm a s p)
      (∏' (p : PrimeIndex cS), (1 - primeTerm a s p)) ∧
      (∏' (p : PrimeIndex cS), (1 - primeTerm a s p)) ≠ 0 := by
  have hn : Summable (fun p : PrimeIndex cS => ‖-primeTerm a s p‖) := by
    simpa using summable_norm_primeTerm a ha s hs
  have hne (p : PrimeIndex cS) : 1 + -primeTerm a s p ≠ 0 := by
    rw [← sub_eq_add_neg, sub_ne_zero]
    intro h
    have hb := norm_primeTerm_lt_one a ha s hs p
    rw [← h, norm_one] at hb
    exact lt_irrefl _ hb
  simpa only [← sub_eq_add_neg] using
    And.intro (multipliable_one_add_of_summable hn).hasProd
      (tprod_one_add_ne_zero_of_summable hne hn)

theorem factors_hasProd {cS : Ideal (𝓞 F)}
    (a : ExteriorIdeal cS → ℂ) (ha : IsCoefficient a) (s : ℂ) (hs : 1 < s.re) :
    HasProd (factor a s) (∏' (p : PrimeIndex cS), (1 - primeTerm a s p))⁻¹ :=
  (inverse_factors_hasProd_ne_zero a ha s hs).1.inv₀
    (inverse_factors_hasProd_ne_zero a ha s hs).2

theorem exterior_ideal_euler {cS : Ideal (𝓞 F)}
    (a : ExteriorIdeal cS → ℂ) (ha : IsCoefficient a)
    (s : ℂ) (hs : 1 < s.re) :
    Summable (fun I : ExteriorIdeal cS => ‖summand a s I‖) ∧
    HasProd (factor a s) (∑' I : ExteriorIdeal cS, summand a s I) ∧
    (∑' I : ExteriorIdeal cS, summand a s I) ≠ 0 ∧
    HasProd (fun p : PrimeIndex cS => 1 - primeTerm a s p)
      (∑' I : ExteriorIdeal cS, summand a s I)⁻¹ := by
  let e := ExteriorEulerPrimeIndex.exponentEquiv cS
  let r : ExteriorEulerPrimeIndex.exteriorPrimeRawIndex cS → ℂ := primeTerm a s
  let g : (ExteriorEulerPrimeIndex.exteriorPrimeRawIndex cS →₀ ℕ) → ℂ :=
    fun v => v.prod (fun p k => r p ^ k)
  have hfac (I : ExteriorIdeal cS) : summand a s I = g (e I) :=
    ExteriorEulerPrimeIndex.coefficient_factorization (summand a s)
      (summand_one a ha s) (summand_mul a ha s) (summand_prime_pow a ha s) I
  have hn := summable_norm_summand a ha s hs
  have hg : Summable (fun v => ‖g v‖) := by
    apply e.summable_iff.mp
    simpa only [Function.comp_def, ← hfac] using hn
  have ht : (∑' v, g v) = ∑' I : ExteriorIdeal cS, summand a s I := by
    rw [← e.tsum_eq g]
    exact tsum_congr (fun I => (hfac I).symm)
  have hp : HasProd (factor a s) (∑' I : ExteriorIdeal cS, summand a s I) := by
    have h := ExteriorEulerGeometricProduct.hasProd_geometric r
      (norm_primeTerm_lt_one a ha s hs) hg
    rw [ht] at h
    exact h
  have hi := inverse_factors_hasProd_ne_zero a ha s hs
  have heq : (∑' I : ExteriorIdeal cS, summand a s I) =
      (∏' (p : PrimeIndex cS), (1 - primeTerm a s p))⁻¹ :=
    hp.unique (factors_hasProd a ha s hs)
  refine ⟨hn, hp, ?_, ?_⟩
  · rw [heq]
    exact inv_ne_zero hi.2
  · rw [heq, inv_inv]
    exact hi.1

theorem constant_one_isCoefficient (cS : Ideal (𝓞 F)) :
    IsCoefficient (fun _ : ExteriorIdeal cS => (1 : ℂ)) := by
  constructor <;> intros <;> simp

def zeroMaskedRayCoefficient {cS : Ideal (𝓞 F)}
    {𝔪 : Ideal (𝓞 F)} (η : RayClassCharacter F 𝔪)
    (mask : Ideal (𝓞 F)) (I : ExteriorIdeal cS) : ℂ :=
  if I.val ⊔ mask = ⊤ then η I.val else 0

theorem zeroMaskedRay_isCoefficient {cS : Ideal (𝓞 F)}
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (mask : Ideal (𝓞 F)) :
    IsCoefficient (zeroMaskedRayCoefficient (cS := cS) η mask) := by
  have hmul (I J : Ideal (𝓞 F)) :
      I * J ⊔ mask = ⊤ ↔ I ⊔ mask = ⊤ ∧ J ⊔ mask = ⊤ := by
    constructor
    · intro h
      exact ⟨top_unique (h ▸ sup_le_sup_right Ideal.mul_le_left mask),
        top_unique (h ▸ sup_le_sup_right Ideal.mul_le_right mask)⟩
    · rintro ⟨hI, hJ⟩
      rw [Ideal.mul_sup_eq_of_coprime_left hI]
      exact hJ
  constructor
  · simp [zeroMaskedRayCoefficient, one, η.map_top']
  · intro I J _
    simp only [zeroMaskedRayCoefficient, mul, hmul, η.map_mul']
    split_ifs <;> simp_all
  · intro I
    unfold zeroMaskedRayCoefficient
    split_ifs
    · exact RayUnitary.ray_character_norm_le_one F 𝔪 h𝔪 η I.val
    · simp
  · intro p k
    have hη : η (p.val.val ^ k) = η p.val.val ^ k := by
      induction k with
      | zero => simp [η.map_top']
      | succ k ih => rw [pow_succ, η.map_mul', ih, pow_succ]
    by_cases hk : k = 0
    · simp [hk, zeroMaskedRayCoefficient, pow, η.map_top']
    have hpow : p.val.val ^ k ⊔ mask = ⊤ ↔ p.val.val ⊔ mask = ⊤ := by
      constructor
      · intro h
        have hle : p.val.val ^ k ⊔ mask ≤ p.val.val ⊔ mask :=
          sup_le_sup_right (Ideal.pow_le_self hk) mask
        rw [h] at hle
        exact top_unique hle
      · exact Ideal.pow_sup_eq_top
    simp only [zeroMaskedRayCoefficient, pow, hpow, hη]
    split_ifs <;> simp [hk]

end
end DedekindZetaZeroFree.ExteriorIdealEuler

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.EulerLogarithm
section







namespace DedekindZetaZeroFree.HeckeLogProof
noncomputable section
open scoped NumberField Classical
open ExteriorIdealEuler
variable {F : Type} [Field F] [NumberField F]

private theorem primeTerm_bound {cS : Ideal (𝓞 F)}
    (a : ExteriorIdeal cS → ℂ) (ha : IsCoefficient a)
    (σ : ℝ) (hσ : 1 < σ) (s : ℂ) (hs : σ ≤ s.re) (p : PrimeIndex cS) :
    ‖primeTerm a s p‖ ≤ (idealNorm p.val.val) ^ (-σ) ∧
      (idealNorm p.val.val) ^ (-σ) ≤ 1 / 2 := by
  have hq : 2 ≤ idealNorm p.val.val := idealNorm_prime_ge_two _ p.property
  have hq0 : 0 < idealNorm p.val.val := by linarith
  have hq1 : 1 ≤ idealNorm p.val.val := by linarith
  constructor
  · unfold primeTerm summand
    rw [norm_mul]
    have hc : (Ideal.absNorm p.val.val : ℂ) = (idealNorm p.val.val : ℂ) := by simp [idealNorm]
    rw [hc, Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re]
    calc
      ‖a p.val‖ * (Ideal.absNorm p.val.val : ℝ) ^ (-s.re) ≤
          1 * (idealNorm p.val.val) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (ha.norm_le_one _) (Real.rpow_nonneg hq0.le _)
      _ ≤ (idealNorm p.val.val) ^ (-σ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hq1 (neg_le_neg hs)
  · calc
      (idealNorm p.val.val) ^ (-σ) ≤ (idealNorm p.val.val) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      _ = (idealNorm p.val.val)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hq

private theorem primeLog_bound {cS : Ideal (𝓞 F)}
    (a : ExteriorIdeal cS → ℂ) (ha : IsCoefficient a)
    (σ : ℝ) (hσ : 1 < σ) (s : ℂ) (hs : σ ≤ s.re) (p : PrimeIndex cS) :
    ‖-Complex.log (1 - primeTerm a s p)‖ ≤
      (3 / 2 : ℝ) * (idealNorm p.val.val) ^ (-σ) := by
  have h := primeTerm_bound a ha σ hσ s hs p
  rw [norm_neg]
  have hb := Complex.norm_log_one_add_half_le_self (z := -primeTerm a s p) (by simpa using h.1.trans h.2)
  simp only [norm_neg, ← sub_eq_add_neg] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left h.1 (by norm_num))

 def primeToNonzero {cS : Ideal (𝓞 F)} (p : PrimeIndex cS) : NonzeroIdeal F :=
  ⟨p.val.val, p.val.property.1⟩

private theorem primeToNonzero_injective {cS : Ideal (𝓞 F)} :
    Function.Injective (primeToNonzero (F := F) (cS := cS)) := by
  intro p q h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : NonzeroIdeal F => z.val) h

private theorem primeMajorant_summable {cS : Ideal (𝓞 F)} (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun p : PrimeIndex cS => (3 / 2 : ℝ) * (idealNorm p.val.val) ^ (-σ)) := by
  exact ((ideal_norm_rpow_summable F σ hσ).comp_injective primeToNonzero_injective).mul_left _

private theorem primeLog_summable_norm {cS : Ideal (𝓞 F)}
    (a : ExteriorIdeal cS → ℂ) (ha : IsCoefficient a)
    (σ : ℝ) (hσ : 1 < σ) (s : ℂ) (hs : σ ≤ s.re) :
    Summable (fun p : PrimeIndex cS => ‖-Complex.log (1 - primeTerm a s p)‖) := by
  exact (primeMajorant_summable σ hσ).of_nonneg_of_le (fun _ => norm_nonneg _) (primeLog_bound a ha σ hσ s hs)

private theorem primeTerm_differentiable {cS : Ideal (𝓞 F)}
    (a : ExteriorIdeal cS → ℂ) (p : PrimeIndex cS) :
    Differentiable ℂ (fun s => primeTerm a s p) := by
  have hn : (Ideal.absNorm p.val.val : ℂ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr p.val.property.1)
  exact ((differentiable_id (𝕜 := ℂ)).neg.const_cpow (Or.inl hn)).const_mul (a p.val)

private theorem primeLog_differentiable {cS : Ideal (𝓞 F)}
    (a : ExteriorIdeal cS → ℂ) (ha : IsCoefficient a) (σ : ℝ) (hσ : 1 < σ)
    (p : PrimeIndex cS) :
    DifferentiableOn ℂ (fun s => -Complex.log (1 - primeTerm a s p)) {s : ℂ | σ < s.re} := by
  apply DifferentiableOn.neg
  apply ((primeTerm_differentiable a p).differentiableOn.const_sub 1).clog
  intro s hs
  have h := primeTerm_bound a ha σ hσ s hs.le p
  have hb : ‖-primeTerm a s p‖ < 1 := by rw [norm_neg]; linarith [h.1.trans h.2]
  simpa only [← sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hb

def eulerLog {cS : Ideal (𝓞 F)} (a : ExteriorIdeal cS → ℂ) (s : ℂ) : ℂ :=
  ∑' p : PrimeIndex cS, -Complex.log (1 - primeTerm a s p)

theorem eulerLog_differentiableOn {cS : Ideal (𝓞 F)}
    (a : ExteriorIdeal cS → ℂ) (ha : IsCoefficient a) :
    DifferentiableOn ℂ (eulerLog a) {s : ℂ | 1 < s.re} := by
  intro s hs
  change 1 < s.re at hs
  let σ := (1 + s.re) / 2
  have hσ : 1 < σ := by dsimp [σ]; linarith
  have hsσ : σ < s.re := by dsimp [σ]; linarith
  have hopen : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (eulerLog a) {s : ℂ | σ < s.re} :=
    Complex.differentiableOn_tsum_of_summable_norm (primeMajorant_summable σ hσ)
      (primeLog_differentiable a ha σ hσ) hopen
      (fun p z hz => primeLog_bound a ha σ hσ z hz.le p)
  exact (hd.differentiableAt (hopen.mem_nhds hsσ)).differentiableWithinAt

theorem eulerLog_norm_le {cS : Ideal (𝓞 F)}
    (a : ExteriorIdeal cS → ℂ) (ha : IsCoefficient a)
    (σ : ℝ) (hσ : 1 < σ) (s : ℂ) (hs : σ ≤ s.re) :
    ‖eulerLog a s‖ ≤ (3 / 2 : ℝ) * ∑' I : NonzeroIdeal F, (idealNorm I.val) ^ (-σ) := by
  have hmaj := primeMajorant_summable (cS := cS) σ hσ
  have hn := primeLog_summable_norm a ha σ hσ s hs
  apply (norm_tsum_le_tsum_norm hn).trans
  apply (hn.tsum_le_tsum (primeLog_bound a ha σ hσ s hs) hmaj).trans
  rw [← tsum_mul_left]
  exact hmaj.tsum_le_tsum_of_inj primeToNonzero primeToNonzero_injective
    (fun I _ => mul_nonneg (by norm_num) (Real.rpow_nonneg (by dsimp [idealNorm]; positivity) _)) (fun _ => le_rfl)
    ((ideal_norm_rpow_summable F σ hσ).mul_left _)

theorem exp_eulerLog {cS : Ideal (𝓞 F)}
    (a : ExteriorIdeal cS → ℂ) (ha : IsCoefficient a) (s : ℂ) (hs : 1 < s.re) :
    Complex.exp (eulerLog a s) = ∑' I : ExteriorIdeal cS, summand a s I := by
  have hn := primeLog_summable_norm a ha s.re hs s le_rfl
  have hp := hn.of_norm.hasSum.cexp
  have hlocal : ∀ p : PrimeIndex cS,
      Complex.exp (-Complex.log (1 - primeTerm a s p)) = factor a s p := by
    intro p
    have h := primeTerm_bound a ha s.re hs s le_rfl p
    have hne : 1 - primeTerm a s p ≠ 0 := by
      intro hz
      have : primeTerm a s p = 1 := (sub_eq_zero.mp hz).symm
      rw [this, norm_one] at h
      linarith [h.1.trans h.2]
    rw [Complex.exp_neg, Complex.exp_log hne]
    rfl
  have hp' : HasProd (factor a s) (Complex.exp (eulerLog a s)) := by
    convert hp using 1
    · ext p
      exact (hlocal p).symm
    · rfl
  exact hp'.unique (exterior_ideal_euler a ha s hs).2.1

theorem ray_isCoefficient (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (ω : RayClassCharacter F 𝔪) :
    IsCoefficient (fun I : ExteriorIdeal (⊤ : Ideal (𝓞 F)) => ω I.val) := by
  constructor
  · exact ω.map_top'
  · intro I J _
    exact ω.map_mul' I.val J.val
  · intro I
    exact RayUnitary.ray_character_norm_le_one F 𝔪 h𝔪 ω I.val
  · intro p k
    change ω (p.val.val ^ k) = ω p.val.val ^ k
    induction k with
    | zero => simpa using ω.map_top'
    | succ k ih => rw [pow_succ, ω.map_mul', ih, pow_succ]

theorem ray_exp_eulerLog (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (ω : RayClassCharacter F 𝔪)
    (D : NonprincipalRayHeckeData F 𝔪 ω) (s : ℂ) (hs : 1 < s.re) :
    Complex.exp (eulerLog (fun I : ExteriorIdeal (⊤ : Ideal (𝓞 F)) => ω I.val) s) = D.L s := by
  rw [exp_eulerLog _ (ray_isCoefficient 𝔪 h𝔪 ω) s hs]
  have hsupport : Function.support (fun I : Ideal (𝓞 F) => ω I * (Ideal.absNorm I : ℂ) ^ (-s)) ⊆
      {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I ⊔ ⊤ = ⊤} := by
    intro I hI
    simp only [Function.mem_support] at hI
    refine ⟨?_, by simp⟩
    intro hzero
    have hω : ω I = 0 := (ω.eq_zero_iff' I).mpr (Or.inl hzero)
    exact hI (by rw [hω, zero_mul])
  have hsum := (hasSum_subtype_iff_of_support_subset hsupport).mpr (D.series s hs)
  exact hsum.tsum_eq

end
end DedekindZetaZeroFree.HeckeLogProof

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.ConductorControlledFarRegionDescent
section








noncomputable section

open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Sieve

private lemma rpow_add' {x : ℝ} (hx : 0 < x) (y z : ℝ) :
    Real.rpow x y * Real.rpow x z = Real.rpow x (y + z) :=
  (Real.rpow_add hx y z).symm

private lemma rpow_mul' {x : ℝ} (hx : 0 ≤ x) (y z : ℝ) :
    Real.rpow (Real.rpow x y) z = Real.rpow x (y * z) :=
  (Real.rpow_mul hx y z).symm

private lemma rpow_natCast' (x : ℝ) (n : ℕ) : x ^ n = Real.rpow x (n : ℝ) :=
  (Real.rpow_natCast x n).symm

private lemma rpow_le_rpow' {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hz : 0 ≤ z) :
    Real.rpow x z ≤ Real.rpow y z := Real.rpow_le_rpow hx hxy hz

private lemma rpow_le_rpow_exp' {x y z : ℝ} (hx : 1 ≤ x) (h : y ≤ z) :
    Real.rpow x y ≤ Real.rpow x z := Real.rpow_le_rpow_of_exponent_le hx h

private lemma one_le_rpow' {x z : ℝ} (hx : 1 ≤ x) (hz : 0 ≤ z) :
    1 ≤ Real.rpow x z := Real.one_le_rpow hx hz

private lemma rpow_nonneg' {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : 0 ≤ Real.rpow x y :=
  Real.rpow_nonneg hx y

private lemma rpow_mul_add (T δ α : ℝ) (hT : 0 < T) :
    Real.rpow T δ * Real.rpow T (δ * (α + 1)) = Real.rpow T (δ * (α + 2)) := by
  have h : Real.rpow T δ * Real.rpow T (δ * (α + 1)) = Real.rpow T (δ + δ * (α + 1)) :=
    rpow_add' hT δ (δ * (α + 1))
  rw [h]
  congr 1
  ring

private lemma far_iteration_absorb (α M N η : ℝ) (r : ℕ) (δ : ℝ)
    (hα : 1 ≤ α) (hM : 1 ≤ M) (hN : 1 ≤ N) (hη : 0 < η)
    (hr : 1 ≤ r) (hrη : 20 / η ≤ (r : ℝ))
    (hδ : δ = η / (8 * (r : ℝ) * (α + 1))) :
    (Real.rpow (M * N) (δ * (α + 2))) ^ r *
      Real.rpow (Real.rpow N (1 / (r : ℝ))) 5 ≤ Real.rpow (M * N) η := by
  have hr0 : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hT1 : 1 ≤ M * N := by nlinarith
  have hT0 : 0 < M * N := by nlinarith
  have hH5 : Real.rpow (Real.rpow N (1 / (r : ℝ))) 5 ≤ Real.rpow (M * N) (η / 4) :=
    (recursion_parameter_basic α M N η r hα hM hN hη hr hrη).2.2
  have hα0 : 0 ≤ α := by linarith
  have hexp : δ * (α + 2) * (r : ℝ) ≤ η / 4 := by
    rw [hδ, show η / (8 * ↑r * (α + 1)) * (α + 2) * ↑r
          = η * (α + 2) * ↑r / (8 * ↑r * (α + 1)) by ring]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (le_of_lt hη) hα0) (le_of_lt hr0)]
  have hL : (Real.rpow (M * N) (δ * (α + 2))) ^ r ≤ Real.rpow (M * N) (η / 4) := by
    rw [rpow_natCast' (Real.rpow (M * N) (δ * (α + 2))) r,
      rpow_mul' (le_of_lt hT0) (δ * (α + 2)) (r : ℝ)]
    exact rpow_le_rpow_exp' hT1 hexp
  calc (Real.rpow (M * N) (δ * (α + 2))) ^ r *
        Real.rpow (Real.rpow N (1 / (r : ℝ))) 5
      ≤ Real.rpow (M * N) (η / 4) * Real.rpow (M * N) (η / 4) :=
        mul_le_mul hL hH5 (rpow_nonneg' (rpow_nonneg' (le_of_lt hN0) _) 5)
          (rpow_nonneg' (le_of_lt hT0) _)
    _ = Real.rpow (M * N) (η / 4 + η / 4) := rpow_add' hT0 (η / 4) (η / 4)
    _ ≤ Real.rpow (M * N) η := rpow_le_rpow_exp' hT1 (by linarith)

private theorem far_core_aux
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (c : Ideal (𝓞 F)) (hc : c ≠ ⊥)
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c) (hGood : CoreGood Q)
    (W : ℝ → ℝ) (hW : SieveWeight W) (α : ℝ) (hα : 1 ≤ α) (hα₂ : α ≤ 2)
    (hExponent : HasSieveExponent F c Q α)
    (η : ℝ) (hη : 0 < η) (r : ℕ) (hr : r = max 1 (Nat.ceil (20 / η)))
    (δ : ℝ) (hδ : δ = η / (8 * (r : ℝ) * (α + 1))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
        2 * N * (M * N) ^ δ ≤ M →
        B1 F c Q M N ≤
          C * (M * N) ^ η * (M + N + N ^ (2 * α - 1) * M ^ (1 - α)) ∧
        B2 F c Q W M N (N ^ 2 / M * (M * N) ^ δ) ≤
          C * (M * N) ^ η * (M + N + N ^ (2 * α - 1) * M ^ (1 - α)) := by
  have hr1 : 1 ≤ r := by rw [hr]; exact le_max_left _ _
  have hrη : 20 / η ≤ (r : ℝ) := by
    rw [hr]
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 (Nat.ceil (20 / η)))
  have hδpos : 0 < δ := by rw [hδ]; positivity
  obtain ⟨A, hA1, hA⟩ :=
    oneStepWeightedDescent_core F hF c hc Q hGood W hW α hα hα₂ hExponent δ hδpos
  obtain ⟨C0, hC01, htriv⟩ := B2_trivial_bound F W hW
  refine ⟨A ^ r * (C0 + (r : ℝ) * 2), ?_, ?_⟩
  · have hA0 : 0 ≤ A := le_trans zero_le_one hA1
    exact mul_nonneg (pow_nonneg hA0 r)
      (add_nonneg (le_trans zero_le_one hC01) (by positivity))
  · intro M N hM hN hfar
    change B1 F c Q M N ≤
        A ^ r * (C0 + (r : ℝ) * 2) * Real.rpow (M * N) η *
          (M + N + Real.rpow N (2 * α - 1) * Real.rpow M (1 - α)) ∧
      B2 F c Q W M N (N ^ 2 / M * Real.rpow (M * N) δ) ≤
        A ^ r * (C0 + (r : ℝ) * 2) * Real.rpow (M * N) η *
          (M + N + Real.rpow N (2 * α - 1) * Real.rpow M (1 - α))
    set H : ℝ := Real.rpow N (1 / (r : ℝ)) with hH
    set K : ℝ := N ^ 2 / M * Real.rpow (M * N) δ with hK
    set R : ℝ := M + N + Real.rpow N (2 * α - 1) * Real.rpow M (1 - α) with hR
    have hM0 : 0 < M := by linarith
    have hN0 : 0 < N := by linarith
    have hT1 : 1 ≤ M * N := by nlinarith
    have hT0 : 0 < M * N := by nlinarith
    have hA0 : 0 ≤ A := le_trans zero_le_one hA1
    have hRnn : 0 ≤ R := by
      rw [hR]
      have h1 : 0 ≤ Real.rpow N (2 * α - 1) * Real.rpow M (1 - α) :=
        mul_nonneg (rpow_nonneg' (le_of_lt hN0) _) (rpow_nonneg' (le_of_lt hM0) _)
      linarith
    have hMR : M ≤ R := by
      rw [hR]
      have h1 : 0 ≤ Real.rpow N (2 * α - 1) * Real.rpow M (1 - α) :=
        mul_nonneg (rpow_nonneg' (le_of_lt hN0) _) (rpow_nonneg' (le_of_lt hM0) _)
      linarith
    obtain ⟨-, hH1raw, hH5raw⟩ := recursion_parameter_basic α M N η r hα hM hN hη hr1 hrη
    have hH1 : 1 ≤ H := by rw [hH]; exact hH1raw
    have hH5 : Real.rpow H 5 ≤ Real.rpow (M * N) (η / 4) := by rw [hH]; exact hH5raw
    have hHnn : 0 ≤ H := le_trans zero_le_one hH1
    have hfar2 : 2 * N * Real.rpow (M * N) (η / (8 * (r : ℝ) * (α + 1))) ≤ M := by
      rw [hδ] at hfar
      exact hfar
    obtain ⟨hKpos0, hKM20, hparam0⟩ :=
      recursion_parameter_far α M N η r hα hM hN hη hr1 hrη hfar2
    rw [← hδ, ← hK] at hKpos0 hKM20
    rw [← hδ, ← hK, ← hR] at hparam0
    have hKpos : 0 < K := hKpos0
    have hKM2 : K < M / 2 := hKM20
    set L : ℝ := A * Real.rpow (M * N) (δ * (α + 2)) with hL
    have hL1 : 1 ≤ L := by
      rw [hL]
      exact one_le_mul_of_one_le_of_one_le hA1
        (one_le_rpow' hT1 (mul_nonneg (le_of_lt hδpos) (by linarith)))
    have hsmall : ∀ n : ℝ, 1 ≤ n → n ≤ H → B2 F c Q W M n K ≤ C0 * R * H := by
      intro n hn1 hnH
      have h1 : B2 F c Q W M n K ≤ C0 * M * n := htriv c Q M n K hM hn1 hKpos
      have h2 : C0 * M * n ≤ C0 * M * H :=
        mul_le_mul_of_nonneg_left hnH (mul_nonneg (le_trans zero_le_one hC01) (le_of_lt hM0))
      have h3 : C0 * M * H ≤ C0 * R * H :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMR (le_trans zero_le_one hC01)) hHnn
      exact h1.trans (h2.trans h3)
    have hstep : ∀ n : ℝ, H < n → n ≤ N →
        ∃ n' : ℝ, 1 ≤ n' ∧ n' ≤ n / H ∧
          B2 F c Q W M n K ≤ L * B2 F c Q W M n' K + L * 2 * Real.rpow H 5 * R := by
      intro n hnH hnN
      have hn1 : 1 ≤ n := by linarith
      obtain ⟨n', hn'1, hn'le, hb⟩ :=
        hA M n H K hM hn1 hH1 hnH hKpos hKM2
          (hparam0 n hn1 hnN).1 (hparam0 n hn1 hnN).2.1
      rw [rpow_natCast' H 5] at hb
      refine ⟨n', hn'1, hn'le, ?_⟩
      have hbr : M + n + Real.sqrt M * Real.rpow K (α - 1 / 2) + Real.sqrt (M / K) * n ≤
          2 * Real.rpow (M * N) (δ * (α + 1)) * R := (hparam0 n hn1 hnN).2.2
      have hbrnn : 0 ≤ M + n + Real.sqrt M * Real.rpow K (α - 1 / 2) +
          Real.sqrt (M / K) * n := by
        have h1 : 0 ≤ M := le_of_lt hM0
        have h2 : 0 ≤ n := by linarith
        have h3 : 0 ≤ Real.sqrt M * Real.rpow K (α - 1 / 2) :=
          mul_nonneg (Real.sqrt_nonneg M) (rpow_nonneg' (le_of_lt hKpos) _)
        have h4 : 0 ≤ Real.sqrt (M / K) * n := mul_nonneg (Real.sqrt_nonneg _) h2
        linarith
      have hB2nn : 0 ≤ B2 F c Q W M n' K := B2_nonneg Q W M n' K
      have hH5nn : 0 ≤ Real.rpow H 5 := rpow_nonneg' hHnn 5
      have hrp1 : Real.rpow (M * n) δ ≤ Real.rpow (M * N) δ :=
        rpow_le_rpow' (mul_nonneg (le_of_lt hM0) (by linarith)) (by nlinarith)
          (le_of_lt hδpos)
      have t1 : A * Real.rpow (M * n) δ * B2 F c Q W M n' K ≤ L * B2 F c Q W M n' K := by
        rw [hL]
        apply mul_le_mul_of_nonneg_right _ hB2nn
        apply mul_le_mul_of_nonneg_left _ hA0
        exact hrp1.trans (rpow_le_rpow_exp' hT1 (by nlinarith [hδpos, hα]))
      have t2 : A * Real.rpow H 5 * Real.rpow (M * n) δ *
            (M + n + Real.sqrt M * Real.rpow K (α - 1 / 2) + Real.sqrt (M / K) * n) ≤
          L * 2 * Real.rpow H 5 * R := by
        have hstep1 : A * Real.rpow H 5 * Real.rpow (M * n) δ ≤
            A * Real.rpow H 5 * Real.rpow (M * N) δ :=
          mul_le_mul_of_nonneg_left hrp1 (mul_nonneg hA0 hH5nn)
        have hstep2 : A * Real.rpow H 5 * Real.rpow (M * n) δ *
              (M + n + Real.sqrt M * Real.rpow K (α - 1 / 2) + Real.sqrt (M / K) * n) ≤
            A * Real.rpow H 5 * Real.rpow (M * N) δ *
              (2 * Real.rpow (M * N) (δ * (α + 1)) * R) :=
          mul_le_mul hstep1 hbr hbrnn
            (mul_nonneg (mul_nonneg hA0 hH5nn) (rpow_nonneg' (le_of_lt hT0) _))
        refine hstep2.trans ?_
        rw [hL]
        have hrpadd := rpow_mul_add (M * N) δ α hT0
        have heq : A * Real.rpow H 5 * Real.rpow (M * N) δ *
              (2 * Real.rpow (M * N) (δ * (α + 1)) * R)
            = A * Real.rpow (M * N) (δ * (α + 2)) * 2 * Real.rpow H 5 * R := by
          calc A * Real.rpow H 5 * Real.rpow (M * N) δ *
                (2 * Real.rpow (M * N) (δ * (α + 1)) * R)
              = A * Real.rpow H 5 *
                  (Real.rpow (M * N) δ * (2 * Real.rpow (M * N) (δ * (α + 1)) * R)) := by ring
            _ = A * Real.rpow H 5 *
                  (2 * (Real.rpow (M * N) δ * Real.rpow (M * N) (δ * (α + 1))) * R) := by ring
            _ = A * Real.rpow H 5 * (2 * Real.rpow (M * N) (δ * (α + 2)) * R) := by rw [hrpadd]
            _ = A * Real.rpow (M * N) (δ * (α + 2)) * 2 * Real.rpow H 5 * R := by ring
        exact heq.le
      exact hb.trans (add_le_add t1 t2)
    have hdesc : B2 F c Q W M N K ≤
        L ^ r * (C0 + (r : ℝ) * 2) * Real.rpow H 5 * R := by
      have hfd := DedekindZetaZeroFree.LargeSieve.Vendor.finiteDescent (fun n => B2 F c Q W M n K) N r L 2 R C0
        hN hr1 hL1 (by norm_num) hRnn (le_trans zero_le_one hC01)
        (fun n _ _ => B2_nonneg Q W M n K) hsmall hstep
      exact hfd
    have habs : L ^ r * Real.rpow H 5 ≤ A ^ r * Real.rpow (M * N) η := by
      have h1 : L ^ r * Real.rpow H 5 =
          A ^ r * ((Real.rpow (M * N) (δ * (α + 2))) ^ r * Real.rpow H 5) := by
        rw [hL, mul_pow]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        (far_iteration_absorb α M N η r δ hα hM hN hη hr1 hrη hδ) (pow_nonneg hA0 r)
    have hfinal : B2 F c Q W M N K ≤
        A ^ r * (C0 + (r : ℝ) * 2) * Real.rpow (M * N) η * R := by
      have hcoefnn : 0 ≤ C0 + (r : ℝ) * 2 :=
        add_nonneg (le_trans zero_le_one hC01) (by positivity)
      calc B2 F c Q W M N K
          ≤ L ^ r * (C0 + (r : ℝ) * 2) * Real.rpow H 5 * R := hdesc
        _ = (L ^ r * Real.rpow H 5) * (C0 + (r : ℝ) * 2) * R := by ring
        _ ≤ (A ^ r * Real.rpow (M * N) η) * (C0 + (r : ℝ) * 2) * R :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habs hcoefnn) hRnn
        _ = A ^ r * (C0 + (r : ℝ) * 2) * Real.rpow (M * N) η * R := by ring
    refine ⟨?_, ?_⟩
    · calc B1 F c Q M N ≤ B2 F c Q W M N K :=
          B1_le_B2 Q W hW M N K hM hN hKpos (by linarith)
        _ ≤ A ^ r * (C0 + (r : ℝ) * 2) * Real.rpow (M * N) η * R := hfinal
    · exact hfinal

theorem recursion_far_region_core
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (c : Ideal (𝓞 F)) (hc : c ≠ ⊥)
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c) (hGood : CoreGood Q)
    (W : ℝ → ℝ) (hW : SieveWeight W) (α : ℝ) (hα : 1 ≤ α)
    (hα₂ : α ≤ 2) (hExponent : HasSieveExponent F c Q α)
     :
    ∀ η : ℝ, 0 < η →
      let r : ℕ := max 1 (Nat.ceil (20 / η))
      let δ : ℝ := η / (8 * (r : ℝ) * (α + 1))
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
          2 * N * (M * N) ^ δ ≤ M →
          B1 F c Q M N ≤
            C * (M * N) ^ η *
              (M + N + N ^ (2 * α - 1) * M ^ (1 - α)) ∧
          B2 F c Q W M N (N ^ 2 / M * (M * N) ^ δ) ≤
            C * (M * N) ^ η *
              (M + N + N ^ (2 * α - 1) * M ^ (1 - α)) := by
  intro η hη
  exact far_core_aux F hF c hc Q hGood W hW α hα hα₂ hExponent η hη
    (max 1 (Nat.ceil (20 / η))) rfl
    (η / (8 * (((max 1 (Nat.ceil (20 / η)) : ℕ)) : ℝ) * (α + 1))) rfl

end DedekindZetaZeroFree.LargeSieve.Sieve

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.ConductorControlledRecursiveEnvelope
section








open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Sieve

private theorem annularWeight_sieveWeight : SieveWeight DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight where
  smooth := DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight_contDiff
  nonneg := DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight_nonneg
  one_le := fun t ht => by
    have h := DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight_eq_one ht.1 ht.2
    exact le_of_eq h.symm
  zero_outside := fun t ht => by
    rcases lt_or_ge t (1 / 2 : ℝ) with h | h
    · exact DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight_eq_zero_of_le (le_of_lt h)
    · have h2 : (5 / 2 : ℝ) ≤ t := by
        by_contra hc
        exact ht ⟨h, le_of_lt (lt_of_not_ge hc)⟩
      exact DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight_eq_zero_of_ge h2

theorem recursiveEnvelope_of_core
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (c : Ideal (𝓞 F)) (hc : c ≠ ⊥)
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (hCore : CoreGood Q)
    (α : ℝ) (hα : 1 ≤ α) (hα₂ : α ≤ 2)
    (hExponent : HasSieveExponent F c Q α) :
    DedekindZetaZeroFree.LargeSieve.HasRecursiveEnvelope (B1 F c Q) α := by
  have hW : SieveWeight DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight := annularWeight_sieveWeight
  intro ε hε
  set η : ℝ := ε / 2 with hηdef
  have hηpos : 0 < η := by rw [hηdef]; linarith
  have hηle : η ≤ ε := by rw [hηdef]; linarith

  obtain ⟨Cf, hCf0, hfar⟩ :=
    recursion_far_region_core F hF c hc Q hCore DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight hW α hα hα₂
      hExponent η hηpos

  obtain ⟨Cn, hCn0, hnear⟩ := recursion_near_region F c Q α hα hExponent η hηpos
  refine ⟨max Cf Cn + 1, ?_, ?_⟩
  · have h1 := le_max_left Cf Cn
    linarith
  · intro M N hM hN

    set X : ℝ := M + N + N ^ (2 * α - 1) * M ^ (1 - α) with hXdef
    set P : ℝ := (M * N) ^ η with hPdef
    set R : ℝ := (M * N) ^ ε with hRdef
    set δ : ℝ := η / (8 * ↑(max 1 (Nat.ceil (20 / η))) * (α + 1)) with hδdef
    have hXnn : 0 ≤ X := by
      rw [hXdef]
      have h1 : 0 ≤ N ^ (2 * α - 1) := Real.rpow_nonneg (by linarith) _
      have h2 : 0 ≤ M ^ (1 - α) := Real.rpow_nonneg (by linarith) _
      linarith [mul_nonneg h1 h2]
    have hMN1 : 1 ≤ M * N := by nlinarith
    have hCfC : Cf ≤ max Cf Cn + 1 := by
      have h1 := le_max_left Cf Cn
      linarith
    have hCnn : 0 ≤ max Cf Cn + 1 := by linarith
    have hPR : P ≤ R := by
      rw [hPdef, hRdef]
      exact Real.rpow_le_rpow_of_exponent_le hMN1 hηle
    have hPXnn : 0 ≤ P * X := by
      refine mul_nonneg ?_ hXnn
      rw [hPdef]
      exact Real.rpow_nonneg (by linarith) _
    by_cases hcase : M ≤ 2 * N * (M * N) ^ δ
    ·
      have h := hnear M N hM hN hcase
      calc B1 F c Q M N ≤ Cn * P * X := h
        _ = Cn * (P * X) := by ring
        _ ≤ (max Cf Cn + 1) * (P * X) := by
            refine mul_le_mul ?_ le_rfl hPXnn hCnn
            have h1 := le_max_right Cf Cn
            linarith
        _ ≤ (max Cf Cn + 1) * (R * X) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPR hXnn) hCnn
        _ = (max Cf Cn + 1) * R * X := by ring
    ·
      have h := (hfar M N hM hN (le_of_lt (lt_of_not_ge hcase))).1
      calc B1 F c Q M N ≤ Cf * P * X := h
        _ = Cf * (P * X) := by ring
        _ ≤ (max Cf Cn + 1) * (P * X) := mul_le_mul hCfC le_rfl hPXnn hCnn
        _ ≤ (max Cf Cn + 1) * (R * X) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPR hXnn) hCnn
        _ = (max Cf Cn + 1) * R * X := by ring

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.ExponentOneByApproximation
section







/-
https://github.com/openai/math
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/OAI/NumberTheory/DirichletL/QuadraticSieve/PoissonComparison.lean.
-/

namespace DedekindZetaZeroFree.LargeSieve

theorem hasExponent_one_of_approximation (B : ℝ → ℝ → ℝ)
    (h : ∀ η : ℝ, 0 < η → ∃ α : ℝ, α ≤ 1 + η ∧ HasExponent B α) :
    HasExponent B 1 := by
  intro ε hε
  have hη : 0 < ε / 2 := by linarith
  obtain ⟨α, hα, hExp⟩ := h (ε / 2) hη
  obtain ⟨C₀, hC₀pos, hC₀⟩ := hExp (ε / 2) hη
  refine ⟨2 * C₀, by linarith, ?_⟩
  intro M N hM hN
  rw [Real.rpow_one]
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hMNpos : 0 < M * N := mul_pos hMpos hNpos
  have hMN1 : 1 ≤ M * N := by nlinarith
  have hhalf : 0 ≤ ε / 2 := le_of_lt hη
  have hp : 0 < (M * N) ^ (ε / 2) := Real.rpow_pos_of_pos hMNpos _

  have hNα : N ^ α ≤ N * (M * N) ^ (ε / 2) := by
    have h1 : N ^ α ≤ N ^ (1 + ε / 2) := Real.rpow_le_rpow_of_exponent_le hN hα
    have h2 : N ^ (1 + ε / 2) = N * N ^ (ε / 2) := by
      rw [Real.rpow_add hNpos, Real.rpow_one]
    have hNM : N ≤ M * N := by nlinarith
    have h3 : N ^ (ε / 2) ≤ (M * N) ^ (ε / 2) :=
      Real.rpow_le_rpow (le_of_lt hNpos) hNM hhalf
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left h3 (le_of_lt hNpos))

  have hMle : M ≤ (M + N) * (M * N) ^ (ε / 2) := by
    have h1 : 1 ≤ (M * N) ^ (ε / 2) := Real.one_le_rpow hMN1 hhalf
    have h2 : 0 ≤ M + N := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have hsum : M + N ^ α ≤ 2 * (M + N) * (M * N) ^ (ε / 2) := by
    have hNM' : N ≤ M + N := by linarith
    nlinarith [hMle, hNα, le_of_lt hp, hNM']
  calc B M N ≤ C₀ * (M * N) ^ (ε / 2) * (M + N ^ α) := hC₀ M N hM hN
    _ ≤ C₀ * (M * N) ^ (ε / 2) * (2 * (M + N) * (M * N) ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * C₀ * (M * N) ^ ε * (M + N) := by
        have hrw : (M * N) ^ ε = (M * N) ^ (ε / 2) * (M * N) ^ (ε / 2) := by
          conv_lhs => rw [show ε = ε / 2 + ε / 2 by ring]
          rw [Real.rpow_add hMNpos]
        rw [hrw]; ring

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.BootstrapIteration
section






/-
https://github.com/openai/math
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/OAI/NumberTheory/DirichletL/QuadraticSieve/PoissonComparison.lean.
-/

namespace DedekindZetaZeroFree.LargeSieve

noncomputable def bootstrapExponent (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)

theorem bootstrapExponent_bounds (n : ℕ) :
    1 < bootstrapExponent n ∧ bootstrapExponent n ≤ 2 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  constructor
  · rw [bootstrapExponent]
    have : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr hpos
    linarith
  · rw [bootstrapExponent]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hpos]; linarith
    linarith

@[simp] theorem bootstrapExponent_zero : bootstrapExponent 0 = 2 := by
  norm_num [bootstrapExponent]

theorem bootstrapExponent_succ (n : ℕ) :
    bootstrapExponent (n + 1) = 2 - 1 / bootstrapExponent n := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn1 : ((n : ℝ) + 1) + 1 ≠ 0 := by positivity
  rw [bootstrapExponent, bootstrapExponent]
  push_cast
  field_simp
  ring

theorem hasExponent_one_of_improvement (B : ℝ → ℝ → ℝ)
    (hTwo : HasExponent B 2)
    (hImprove : ∀ α : ℝ, 1 < α → α ≤ 2 → HasExponent B α →
      HasExponent B (2 - 1 / α)) :
    HasExponent B 1 := by
  have hInd : ∀ n : ℕ, HasExponent B (bootstrapExponent n) := by
    intro n
    induction n with
    | zero => simpa using hTwo
    | succ n ih =>
      rw [bootstrapExponent_succ]
      exact hImprove _ (bootstrapExponent_bounds n).1 (bootstrapExponent_bounds n).2 ih
  refine hasExponent_one_of_approximation B ?_
  intro η hη
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  refine ⟨bootstrapExponent n, ?_, hInd n⟩
  rw [bootstrapExponent]
  linarith

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.LargeScaleCrossoverBounds
section







open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve

theorem crossover_large_scale_bound (α M N : ℝ) (hα : 1 ≤ α) (hα₂ : α ≤ 2)
    (hM : 1 ≤ M) (hN : 1 ≤ N) :
    let β : ℝ := 2 - 1 / α
    (1 ≤ β ∧ β ≤ 2) ∧ 1 ≤ N ^ β ∧ N ≤ N ^ β ∧
      N ^ β * N ≤ (M * N) ^ (3 : ℝ) := by
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hdiv1 : 1 / α ≤ 1 := (div_le_one hα0).mpr hα
  have hdiv0 : 0 ≤ 1 / α := by positivity
  have hβ1 : 1 ≤ 2 - 1 / α := by linarith
  have hβ2 : 2 - 1 / α ≤ 2 := by linarith
  have hβ0 : 0 ≤ 2 - 1 / α := le_trans zero_le_one hβ1
  have hN0 : 0 ≤ N := le_trans zero_le_one hN
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  refine ⟨⟨hβ1, hβ2⟩, Real.one_le_rpow hN hβ0, ?_, ?_⟩
  · calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      _ ≤ N ^ (2 - 1 / α) := Real.rpow_le_rpow_of_exponent_le hN hβ1
  · have h3 : N ^ (2 - 1 / α) ≤ N ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN hβ2
    have h4 : N ^ (2 - 1 / α) * N ≤ N ^ (2 : ℝ) * N :=
      mul_le_mul_of_nonneg_right h3 hN0
    have h5 : N ^ (2 : ℝ) * N = N ^ (3 : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one N]
      rw [← Real.rpow_add hNpos]
      norm_num
    have h6 : N ^ (3 : ℝ) ≤ (M * N) ^ (3 : ℝ) := by
      refine Real.rpow_le_rpow hN0 ?_ (by norm_num)
      nlinarith [hM, hN0]
    calc N ^ (2 - 1 / α) * N ≤ N ^ (2 : ℝ) * N := h4
      _ = N ^ (3 : ℝ) := h5
      _ ≤ (M * N) ^ (3 : ℝ) := h6

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.FiniteBandImprovement
section







open scoped BigOperators

namespace DedekindZetaZeroFree.LargeSieve

theorem HasRecursiveEnvelope.improve_of_band {B : ℝ → ℝ → ℝ}
    (hNonneg : ∀ M N : ℝ, 1 ≤ M → 1 ≤ N → 0 ≤ B M N)
    (hBand : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ (A : ℝ) (J : ℕ) (D : ℝ), 1 ≤ A ∧ 0 < D ∧
        ∀ M N V : ℝ, 1 ≤ M → 1 ≤ N → M ≤ V →
          B M N ≤ D * ∑ j ∈ Finset.range (J + 1),
            B ((2 : ℝ) ^ j * A * V * (2 * M * N) ^ δ) N)
    {α : ℝ} (hα : 1 ≤ α) (hα₂ : α ≤ 2)
    (hEnvelope : HasRecursiveEnvelope B α) :
    HasExponent B (2 - 1 / α) := by
  intro ε hε
  let δ : ℝ := min 1 (ε / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / 2 := min_le_right _ _
  let η : ℝ := ε / (2 * (3 + δ))
  have hη : 0 < η := by dsimp [η]; positivity
  have hloss : δ + (3 + δ) * η ≤ ε := by
    have he : (3 + δ) * η = ε / 2 := by
      dsimp [η]
      field_simp
      <;> ring
    rw [he]
    linarith
  obtain ⟨A, J, D, hA, hD, hband⟩ := hBand δ hδ hδ1
  obtain ⟨C, hC, henv⟩ := hEnvelope η hη
  let K : ℝ := (2 : ℝ) ^ J * A * (2 : ℝ) ^ δ
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨D * (J + 1) * (3 * C * K ^ η * K), by positivity, ?_⟩
  intro M N hM hN
  let β : ℝ := 2 - 1 / α
  let T : ℝ := M * N
  let V : ℝ := max M (N ^ β)
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le hM hN
  have hT0 : 0 < T := by dsimp [T]; positivity
  obtain ⟨hβ, hNb, hNNb, hprod⟩ := crossover_large_scale_bound α M N hα hα₂ hM hN
  change 1 ≤ N ^ β at hNb
  change N ≤ N ^ β at hNNb
  change N ^ β * N ≤ T ^ (3 : ℝ) at hprod
  have hMV : M ≤ V := le_max_left _ _
  have hNV : N ^ β ≤ V := le_max_right _ _
  have hV0 : 0 < V := hM0.trans_le hMV
  have hVN : V * N ≤ T ^ (3 : ℝ) := by
    dsimp [V]
    rw [max_mul_of_nonneg _ _ hN0.le]
    apply max_le
    · exact (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (1 : ℝ) ≤ 3))
    · exact hprod
  have hVsum : V ≤ M + N ^ β := max_le (by linarith [Real.rpow_nonneg hN0.le β]) (by linarith)
  have hterm : ∀ j ∈ Finset.range (J + 1),
      B ((2 : ℝ) ^ j * A * V * (2 * M * N) ^ δ) N ≤
        (3 * C * K ^ η * K) * T ^ ε * (M + N ^ β) := by
    intro j hj
    have hjJ : j ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    let R : ℝ := (2 : ℝ) ^ j * A * V * (2 * M * N) ^ δ
    have h2j : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have h2jJ : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hjJ
    have h2T : 1 ≤ 2 * M * N := by nlinarith
    have hpow : 1 ≤ (2 * M * N) ^ δ := Real.one_le_rpow h2T hδ.le
    have hVR : V ≤ R := by
      dsimp [R]
      nlinarith [mul_le_mul h2j hA (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ (2 : ℝ) ^ j),
        mul_pos hV0 (by positivity : 0 < (2 * M * N) ^ δ)]
    have hR1 : 1 ≤ R := hM.trans (hMV.trans hVR)
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hNR : N ≤ R := hNNb.trans (hNV.trans hVR)
    have hmixed : N ^ (2 * α - 1) * R ^ (1 - α) ≤ R := by
      calc
        N ^ (2 * α - 1) * R ^ (1 - α) ≤
            N ^ (2 * α - 1) * (N ^ β) ^ (1 - α) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN0 _) (hNV.trans hVR) (by linarith))
            (Real.rpow_nonneg hN0.le _)
        _ = N ^ β := crossover_identity α M N hα hα₂ hM hN
        _ ≤ R := hNV.trans hVR
    have hRup : R ≤ K * V * T ^ δ := by
      dsimp [R, K, T]
      rw [show 2 * M * N = 2 * (M * N) by ring,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (mul_pos hM0 hN0).le]
      calc
        (2 : ℝ) ^ j * A * V * (2 ^ δ * (M * N) ^ δ) ≤
          (2 : ℝ) ^ J * A * V * (2 ^ δ * (M * N) ^ δ) := by gcongr
        _ = _ := by ring
    have hRN : R * N ≤ K * T ^ (3 + δ) := by
      calc
        R * N ≤ (K * V * T ^ δ) * N := mul_le_mul_of_nonneg_right hRup hN0.le
        _ = K * (V * N) * T ^ δ := by ring
        _ ≤ K * T ^ (3 : ℝ) * T ^ δ := by gcongr
        _ = K * T ^ (3 + δ) := by rw [mul_assoc, ← Real.rpow_add hT0]
    have hRp : (R * N) ^ η ≤ K ^ η * T ^ ((3 + δ) * η) := by
      calc
        (R * N) ^ η ≤ (K * T ^ (3 + δ)) ^ η := Real.rpow_le_rpow (by positivity) hRN hη.le
        _ = _ := by rw [Real.mul_rpow hK.le (Real.rpow_nonneg hT0.le _), ← Real.rpow_mul hT0.le]
    have hRsum : R ≤ K * (M + N ^ β) * T ^ δ := by
      exact hRup.trans (by gcongr)
    calc
      B R N ≤ C * (R * N) ^ η * (R + N + N ^ (2 * α - 1) * R ^ (1 - α)) := henv R N hR1 hN
      _ ≤ C * (K ^ η * T ^ ((3 + δ) * η)) * (3 * (K * (M + N ^ β) * T ^ δ)) := by
        gcongr
        linarith
      _ = (3 * C * K ^ η * K) * T ^ (δ + (3 + δ) * η) * (M + N ^ β) := by
        rw [Real.rpow_add hT0]
        ring
      _ ≤ (3 * C * K ^ η * K) * T ^ ε * (M + N ^ β) := by
        gcongr
  calc
    B M N ≤ D * ∑ j ∈ Finset.range (J + 1), B ((2 : ℝ) ^ j * A * V * (2 * M * N) ^ δ) N := hband M N V hM hN hMV
    _ ≤ D * ∑ j ∈ Finset.range (J + 1), (3 * C * K ^ η * K) * T ^ ε * (M + N ^ β) := by
      apply mul_le_mul_of_nonneg_left _ hD.le
      exact Finset.sum_le_sum hterm
    _ = D * (J + 1) * (3 * C * K ^ η * K) * T ^ ε * (M + N ^ β) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.ConductorControlledBandBootstrap
section










open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Sieve

private theorem core_band_hypothesis
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (hc : c ≠ ⊥)
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c) (hCore : CoreGood Q) :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ (A : ℝ) (J : ℕ) (D : ℝ), 1 ≤ A ∧ 0 < D ∧
        ∀ M N V : ℝ, 1 ≤ M → 1 ≤ N → M ≤ V →
          B1 F c Q M N ≤ D * ∑ j ∈ Finset.range (J + 1),
            B1 F c Q ((2 : ℝ) ^ j * A * V * (2 * M * N) ^ δ) N := by
  intro δ hδ hδ1
  let d : ℕ := Module.finrank ℚ F
  let H : ℝ := max 2 (max ((NumberField.discr F).natAbs : ℝ) (Ideal.absNorm c : ℝ))
  refine ⟨H ^ d, (Nat.ceil (6 * (d : ℝ) / δ) + 1) * d, 4, ?_, by norm_num, ?_⟩
  · have hH : (1 : ℝ) ≤ H := by
      have : (2 : ℝ) ≤ H := le_max_left 2 _
      linarith
    exact one_le_pow₀ hH
  · intro M N V hM hN hV
    have h := rational_band_inflation F c hc Q c hc (dvd_refl c)
      (fun b hb hbq => (hCore b hb hbq).2) δ hδ hδ1 M N V hM hN hV
    simpa only [mul_assoc] using h

theorem hasSieveExponent_one_core
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (c : Ideal (𝓞 F)) (hc : c ≠ ⊥)
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (hCore : CoreGood Q) :
    HasSieveExponent F c Q 1 := by

  have hTwo : DedekindZetaZeroFree.LargeSieve.HasExponent (B1 F c Q) 2 :=
    DedekindZetaZeroFree.LargeSieve.exponent_initial F hF c Q

  have hImprove : ∀ α : ℝ, 1 < α → α ≤ 2 → DedekindZetaZeroFree.LargeSieve.HasExponent (B1 F c Q) α →
      DedekindZetaZeroFree.LargeSieve.HasExponent (B1 F c Q) (2 - 1 / α) := by
    intro α hα1 hα2 hExp

    have hCanon : HasSieveExponent F c Q α := by
      intro ε hε
      obtain ⟨C, hC, hb⟩ := hExp ε hε
      exact ⟨C, le_of_lt hC, hb⟩
    exact DedekindZetaZeroFree.LargeSieve.HasRecursiveEnvelope.improve_of_band
      (fun M N _ _ => B1_nonneg Q M N)
      (core_band_hypothesis F c hc Q hCore) (le_of_lt hα1) hα2
      (recursiveEnvelope_of_core F hF c hc Q hCore α (le_of_lt hα1) hα2 hCanon)

  have hOne : DedekindZetaZeroFree.LargeSieve.HasExponent (B1 F c Q) 1 :=
    DedekindZetaZeroFree.LargeSieve.hasExponent_one_of_improvement (B1 F c Q) hTwo hImprove
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hOne ε hε
  exact ⟨C, le_of_lt hC, hbound⟩

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.ConductorControlledTransfer
section







namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

theorem hasSieveExponent_one_from_core
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (hc : c ≠ ⊥)
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hcq : c ∣ q)
    (H : ∀ b : Ideal (𝓞 F), Squarefree b → b ⊔ c = ⊤ →
      Q.cond b ∣ b * q ∧ b ∣ Q.cond b * q)
    (hCore : HasSieveExponent F q (restrictFamily Q q hcq) 1) :
    HasSieveExponent F c Q 1 := by
  intro ε hε

  obtain ⟨Ccore, hCcore, hBcore⟩ := hCore ε hε

  obtain ⟨A, hA1, hAcard, _⟩ := DedekindZetaZeroFree.LargeSieve.exists_ideal_count_bound_finset F
  refine ⟨peelingSharpConstant F c Q q Ccore A, ?_, ?_⟩
  · exact peelingSharpConstant_nonneg Q q Ccore A hCcore hA1
  · intro M N hM hN

    have hcore : ∀ S T : ℝ, 1 ≤ S → 1 ≤ T → ∀ μ : Ideal (𝓞 F) → ℂ,
        (∑ v ∈ paperShell F q S, ‖∑ u ∈ paperShell F q T, μ u * (Q.χ u) v‖ ^ 2) ≤
          Ccore * (S * T) ^ ε * (S + T) * ∑ u ∈ paperShell F q T, ‖μ u‖ ^ 2 := by
      intro S T hS hT μ
      have h1 := Q1_le_B1_mul_energy (restrictFamily Q q hcq) S T μ
      simp only [Q1, rowSum, restrictFamily_χ] at h1
      have h2 : B1 F q (restrictFamily Q q hcq) S T ≤
          Ccore * (S * T) ^ ε * (S + T) := by
        simpa [Real.rpow_one] using hBcore S T hS hT
      have hE : 0 ≤ energy F q T μ := by
        rw [energy]
        exact Finset.sum_nonneg (fun b _ => by positivity)
      calc (∑ v ∈ paperShell F q S, ‖∑ u ∈ paperShell F q T, μ u * (Q.χ u) v‖ ^ 2)
          ≤ B1 F q (restrictFamily Q q hcq) S T * energy F q T μ := h1
        _ ≤ (Ccore * (S * T) ^ ε * (S + T)) * energy F q T μ :=
            mul_le_mul_of_nonneg_right h2 hE
        _ = Ccore * (S * T) ^ ε * (S + T) * energy F q T μ := by ring

    have hbound : B1 F c Q M N ≤
        peelingSharpConstant F c Q q Ccore A * (M * N) ^ ε * (M + N) := by
      rw [B1]
      apply csSup_le
      · exact ⟨0, Or.inl rfl⟩
      · rintro x (rfl | ⟨lam, hlam, rfl⟩)
        · have hP := peelingSharpConstant_nonneg Q q Ccore A hCcore hA1
          have hMN : 0 ≤ (M * N) ^ ε :=
            Real.rpow_nonneg (by nlinarith [hM, hN]) ε
          exact mul_nonneg (mul_nonneg hP hMN) (by linarith)
        · have hp := peeling_sharp_domination_bound Q q hq hcq H ε Ccore A
            (le_of_lt hε) hCcore hA1 hAcard hcore M N hM hN lam
          have hfac : 0 ≤ peelingSharpConstant F c Q q Ccore A * (M * N) ^ ε *
              (M + N) := by
            have hP := peelingSharpConstant_nonneg Q q Ccore A hCcore hA1
            have hMN : 0 ≤ (M * N) ^ ε :=
              Real.rpow_nonneg (by nlinarith [hM, hN]) ε
            exact mul_nonneg (mul_nonneg hP hMN) (by linarith)
          calc Q1 F c Q M N lam ≤
                peelingSharpConstant F c Q q Ccore A * (M * N) ^ ε * (M + N) *
                  energy F c N lam := hp
            _ ≤ peelingSharpConstant F c Q q Ccore A * (M * N) ^ ε * (M + N) * 1 :=
                mul_le_mul_of_nonneg_left hlam hfac
            _ = peelingSharpConstant F c Q q Ccore A * (M * N) ^ ε * (M + N) := by
                rw [mul_one]
    simpa [Real.rpow_one] using hbound

theorem hasSieveExponent_one_of_core_transfer
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c) :
    HasSieveExponent F c Q 1 := by
  by_cases hc : c = ⊥
  · subst hc
    intro ε hε
    refine ⟨0, le_refl 0, ?_⟩
    intro M N hM hN
    rw [B1_bottom_eq_zero F Q M N hM]
    simp
  · obtain ⟨q, hq, hcq, H, hgood⟩ := exists_coreGood_restrictFamily hc Q
    exact hasSieveExponent_one_from_core F c hc Q q hq hcq H
      (hasSieveExponent_one_core F hF q hq (restrictFamily Q q hcq) hgood)

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.QuadraticHeckeBandBootstrap
section






open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Sieve

theorem hasSieveExponent_one_of_band
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c) :
    HasSieveExponent F c Q 1 := by
  exact hasSieveExponent_one_of_core_transfer F hF c Q

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.QuadraticHeckeExponentOne
section






open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Sieve

theorem hasSieveExponent_one
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c) :
    HasSieveExponent F c Q 1 :=
  hasSieveExponent_one_of_band F hF c Q

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.FiniteSupportQuadraticForms
section






namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

private lemma support_guarded_subset (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (N : ℝ) {M : Type*} [Zero M] (g : Ideal (𝓞 F) → M) :
    Function.support (fun b : Ideal (𝓞 F) =>
      if Squarefree b ∧ b ⊔ c = ⊤ ∧ (Ideal.absNorm b : ℝ) ≤ N then g b else 0) ⊆
      (idealAdmissibleFinset F c N : Set (Ideal (𝓞 F))) := by
  intro b hb
  rw [Function.mem_support] at hb
  by_cases hcond : Squarefree b ∧ b ⊔ c = ⊤ ∧ (Ideal.absNorm b : ℝ) ≤ N
  · exact (mem_idealAdmissibleFinset F c N b).mpr hcond
  · rw [if_neg hcond] at hb
    exact absurd rfl hb

theorem finsum_character_eq_sum (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (𝓕 : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (N : ℝ) (lam : Ideal (𝓞 F) → ℂ) (a : Ideal (𝓞 F)) :
    (∑ᶠ b : Ideal (𝓞 F), (if Squarefree b ∧ b ⊔ c = ⊤ ∧
        (Ideal.absNorm b : ℝ) ≤ N then lam b * (𝓕.χ b) a else 0)) =
      ∑ b ∈ idealAdmissibleFinset F c N, lam b * (𝓕.χ b) a := by
  rw [finsum_eq_sum_of_support_subset (fun b : Ideal (𝓞 F) => (if Squarefree b ∧ b ⊔ c = ⊤ ∧
        (Ideal.absNorm b : ℝ) ≤ N then lam b * (𝓕.χ b) a else 0))
    (support_guarded_subset F c N (fun b => lam b * (𝓕.χ b) a))]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [if_pos ((mem_idealAdmissibleFinset F c N b).mp hb)]

theorem finsum_energy_eq_sum (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (𝓕 : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (M N : ℝ) (lam : Ideal (𝓞 F) → ℂ) :
    (∑ᶠ a : Ideal (𝓞 F), (if Squarefree a ∧ a ⊔ c = ⊤ ∧
        (Ideal.absNorm a : ℝ) ≤ M then
          ‖∑ᶠ b : Ideal (𝓞 F), (if Squarefree b ∧ b ⊔ c = ⊤ ∧
              (Ideal.absNorm b : ℝ) ≤ N then lam b * (𝓕.χ b) a else 0)‖ ^ 2
        else 0)) =
      ∑ a ∈ idealAdmissibleFinset F c M,
        ‖∑ b ∈ idealAdmissibleFinset F c N, lam b * (𝓕.χ b) a‖ ^ 2 := by
  have hfun : (fun a : Ideal (𝓞 F) => (if Squarefree a ∧ a ⊔ c = ⊤ ∧
        (Ideal.absNorm a : ℝ) ≤ M then
          ‖∑ᶠ b : Ideal (𝓞 F), (if Squarefree b ∧ b ⊔ c = ⊤ ∧
              (Ideal.absNorm b : ℝ) ≤ N then lam b * (𝓕.χ b) a else 0)‖ ^ 2
        else 0)) =
      fun a : Ideal (𝓞 F) => if Squarefree a ∧ a ⊔ c = ⊤ ∧
        (Ideal.absNorm a : ℝ) ≤ M then
          ‖∑ b ∈ idealAdmissibleFinset F c N, lam b * (𝓕.χ b) a‖ ^ 2 else 0 := by
    funext a
    rw [finsum_character_eq_sum F c 𝓕 N lam a]
  rw [hfun, finsum_eq_sum_of_support_subset _ (support_guarded_subset F c M
    (fun a => ‖∑ b ∈ idealAdmissibleFinset F c N, lam b * (𝓕.χ b) a‖ ^ 2))]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [if_pos ((mem_idealAdmissibleFinset F c M a).mp ha)]

theorem finsum_coeff_norm_sq_eq_sum (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (N : ℝ) (lam : Ideal (𝓞 F) → ℂ) :
    (∑ᶠ b : Ideal (𝓞 F), (if Squarefree b ∧ b ⊔ c = ⊤ ∧
        (Ideal.absNorm b : ℝ) ≤ N then ‖lam b‖ ^ 2 else 0)) =
      ∑ b ∈ idealAdmissibleFinset F c N, ‖lam b‖ ^ 2 := by
  rw [finsum_eq_sum_of_support_subset (fun b : Ideal (𝓞 F) => (if Squarefree b ∧ b ⊔ c = ⊤ ∧
        (Ideal.absNorm b : ℝ) ≤ N then ‖lam b‖ ^ 2 else 0))
    (support_guarded_subset F c N (fun b => ‖lam b‖ ^ 2))]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [if_pos ((mem_idealAdmissibleFinset F c N b).mp hb)]

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.ShellBoundsToFiniteSumBounds
section







namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

private lemma card_boundedNormIdeals_eq_natCard (F : Type*) [Field F] [NumberField F] (X : ℝ) :
    (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F X).card =
      Nat.card {I : Ideal (𝓞 F) // (Ideal.absNorm I : ℝ) ≤ X} := by
  have hset : ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F X) : Set (Ideal (𝓞 F))) =
      {I | (Ideal.absNorm I : ℝ) ≤ X} := by
    ext I; exact DedekindZetaZeroFree.LargeSieve.mem_boundedNormIdeals
  rw [(Set.ncard_coe_finset (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F X)).symm, hset]
  exact (Nat.card_coe_set_eq ({I : Ideal (𝓞 F) | (Ideal.absNorm I : ℝ) ≤ X})).symm

private lemma exists_ideal_count_bound (F : Type*) [Field F] [NumberField F] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F X).card : ℝ) ≤ C * X := by
  classical
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp
    (NumberField.Ideal.tendsto_norm_le_div_atTop F)) 1 zero_lt_one
  have hbound : ∀ᶠ X : ℝ in Filter.atTop,
      (Nat.card {I : Ideal (𝓞 F) // (Ideal.absNorm I : ℝ) ≤ X} : ℝ) / X ≤
        (Nat.card {I : Ideal (𝓞 F) // (Ideal.absNorm I : ℝ) ≤ N₀} : ℝ) / N₀ + 2 := by
    filter_upwards [Filter.eventually_ge_atTop N₀] with X hX
    have h1 := hN₀ X hX
    have h2 := hN₀ N₀ le_rfl
    rw [Real.dist_eq] at h1 h2
    linarith [abs_lt.mp h1, abs_lt.mp h2]
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hbound
  set T' : ℝ := max T 1 with hT'
  set B : ℝ := (Nat.card {I : Ideal (𝓞 F) // (Ideal.absNorm I : ℝ) ≤ N₀} : ℝ) / N₀ + 2
    with hB
  set C : ℝ := max 1 (max B ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F T').card : ℝ)) with hC
  have hC1 : 1 ≤ C := by rw [hC]; exact le_max_left _ _
  refine ⟨C, hC1, ?_⟩
  intro X hX
  have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  by_cases hTX : T' ≤ X
  · have hcard := card_boundedNormIdeals_eq_natCard F X
    have hf : (Nat.card {I : Ideal (𝓞 F) // (Ideal.absNorm I : ℝ) ≤ X} : ℝ) ≤ B * X := by
      have hh := hT X (le_trans (le_max_left T 1) hTX)
      rw [hB] at hh ⊢
      rw [div_le_iff₀ (by linarith : (0:ℝ) < X)] at hh
      linarith [hh]
    have h2 : ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F X).card : ℝ) ≤ B * X := by
      rw [hcard]; exact hf
    refine le_trans h2 ?_
    rw [hC]
    exact mul_le_mul_of_nonneg_right
      (le_trans (le_max_left B ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F T').card : ℝ))
        (le_max_right (1:ℝ) (max B ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F T').card : ℝ))))
      (by linarith : (0:ℝ) ≤ X)
  · have hXT : X < T' := not_le.mp hTX
    have hmono : (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F X).card ≤ (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F T').card :=
      Finset.card_le_card (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals_mono F (le_of_lt hXT))
    have hle : ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F X).card : ℝ) ≤ C := by
      have h2 : ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F X).card : ℝ) ≤
          ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F T').card : ℝ) := by exact_mod_cast hmono
      rw [hC]
      exact le_trans h2 (le_trans (le_max_right B ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F T').card : ℝ))
        (le_max_right (1:ℝ) (max B ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F T').card : ℝ))))
    nlinarith [hC0, hX, hle]

theorem shell_bound_to_target_finsum
    (F : Type) [Field F] [NumberField F]
    (𝔠 : Ideal (𝓞 F)) (𝓕 : DedekindZetaZeroFree.QuadraticHeckeFamily F 𝔠)
    (hShell : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ M N : ℝ, 1 ≤ M → 1 ≤ N → ∀ lam : Ideal (𝓞 F) → ℂ,
        (∑ 𝔞 ∈ paperShell F 𝔠 M,
          ‖∑ 𝔟 ∈ paperShell F 𝔠 N, lam 𝔟 * (𝓕.χ 𝔟) 𝔞‖ ^ 2) ≤
            C * (M * N) ^ δ * (M + N) *
              ∑ 𝔟 ∈ paperShell F 𝔠 N, ‖lam 𝔟‖ ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (M N : ℝ) (lam : Ideal (𝓞 F) → ℂ), 1 ≤ M → 1 ≤ N →
        ∑ᶠ 𝔞 : Ideal (𝓞 F), (if Squarefree 𝔞 ∧ 𝔞 ⊔ 𝔠 = ⊤ ∧ (Ideal.absNorm 𝔞 : ℝ) ≤ M then
            ‖∑ᶠ 𝔟 : Ideal (𝓞 F), (if Squarefree 𝔟 ∧ 𝔟 ⊔ 𝔠 = ⊤ ∧ (Ideal.absNorm 𝔟 : ℝ) ≤ N then
              lam 𝔟 * (𝓕.χ 𝔟) 𝔞 else 0)‖ ^ 2 else 0) ≤
          D * (M * N) ^ ε * (M + N) *
            ∑ᶠ 𝔟 : Ideal (𝓞 F), (if Squarefree 𝔟 ∧ 𝔟 ⊔ 𝔠 = ⊤ ∧ (Ideal.absNorm 𝔟 : ℝ) ≤ N then
              ‖lam 𝔟‖ ^ 2 else 0) := by
  classical
  obtain ⟨A, hA1, hcount⟩ := exists_ideal_count_bound F
  intro ε hε
  obtain ⟨D, hD0, hD⟩ := global_from_shell_bounds F 𝔠 𝓕 A hA1 hcount hShell ε hε
  refine ⟨D, hD0, ?_⟩
  intro M N lam hM hN
  rw [finsum_energy_eq_sum, finsum_coeff_norm_sq_eq_sum]
  exact hD M N hM hN lam

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.GoldmakherLouvel
section







namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

theorem goldmakherLouvel :
  ∀ (F : Type) [Field F] [NumberField F], NumberField.IsTotallyComplex F →
  ∀ (𝔠 : Ideal (𝓞 F)) (𝓕 : DedekindZetaZeroFree.QuadraticHeckeFamily F 𝔠) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, ∀ (M N : ℝ) (lam : Ideal (𝓞 F) → ℂ), 1 ≤ M → 1 ≤ N →
      ∑ᶠ 𝔞 : Ideal (𝓞 F), (if Squarefree 𝔞 ∧ 𝔞 ⊔ 𝔠 = ⊤ ∧ (Ideal.absNorm 𝔞 : ℝ) ≤ M then
          ‖∑ᶠ 𝔟 : Ideal (𝓞 F), (if Squarefree 𝔟 ∧ 𝔟 ⊔ 𝔠 = ⊤ ∧ (Ideal.absNorm 𝔟 : ℝ) ≤ N then
            lam 𝔟 * (𝓕.χ 𝔟) 𝔞 else 0)‖ ^ 2 else 0) ≤
        C * (M * N) ^ ε * (M + N) *
          ∑ᶠ 𝔟 : Ideal (𝓞 F), (if Squarefree 𝔟 ∧ 𝔟 ⊔ 𝔠 = ⊤ ∧ (Ideal.absNorm 𝔟 : ℝ) ≤ N then
            ‖lam 𝔟‖ ^ 2 else 0) := by
  intro F _ _ hF 𝔠 𝓕 ε hε
  have hShell : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ M N : ℝ, 1 ≤ M → 1 ≤ N → ∀ lam : Ideal (𝓞 F) → ℂ,
        (∑ 𝔞 ∈ Sieve.paperShell F 𝔠 M,
          ‖∑ 𝔟 ∈ Sieve.paperShell F 𝔠 N, lam 𝔟 * (𝓕.χ 𝔟) 𝔞‖ ^ 2) ≤
            C * (M * N) ^ δ * (M + N) *
              ∑ 𝔟 ∈ Sieve.paperShell F 𝔠 N, ‖lam 𝔟‖ ^ 2 := by
    intro δ hδ
    obtain ⟨C, hC, hCb⟩ := Sieve.hasSieveExponent_one F hF 𝔠 𝓕 δ hδ
    refine ⟨C, hC, ?_⟩
    intro M N hM hN lam
    have hB1 : Sieve.B1 F 𝔠 𝓕 M N ≤ C * (M * N) ^ δ * (M + N) := by
      have h := hCb M N hM hN
      simpa [Real.rpow_one] using h
    have hQ := Sieve.Q1_le_B1_mul_energy 𝓕 M N lam
    have henergy : 0 ≤ Sieve.energy F 𝔠 N lam := by
      simp only [Sieve.energy]
      exact Finset.sum_nonneg fun b _ => by positivity
    calc
      (∑ 𝔞 ∈ Sieve.paperShell F 𝔠 M,
          ‖∑ 𝔟 ∈ Sieve.paperShell F 𝔠 N, lam 𝔟 * (𝓕.χ 𝔟) 𝔞‖ ^ 2)
          = Sieve.Q1 F 𝔠 𝓕 M N lam := by
            simp only [Sieve.Q1, Sieve.rowSum]
      _ ≤ Sieve.B1 F 𝔠 𝓕 M N * Sieve.energy F 𝔠 N lam := hQ
      _ ≤ (C * (M * N) ^ δ * (M + N)) * Sieve.energy F 𝔠 N lam :=
            mul_le_mul_of_nonneg_right hB1 henergy
      _ = C * (M * N) ^ δ * (M + N) * Sieve.energy F 𝔠 N lam := by ring
  obtain ⟨D, _hD, hD⟩ := Sieve.shell_bound_to_target_finsum F 𝔠 𝓕 hShell ε hε
  exact ⟨D, hD⟩

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.OrientedHeckeRows
section







namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField Classical

theorem rm_hgl_oriented
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12)
    (qS : Ideal (𝓞 F)) (𝓕 : QuadraticHeckeFamily F qS)
    (b : ℝ) (hb : 0 < b) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (X Y : ℝ) (z : Ideal (𝓞 F) →₀ ℂ),
        1 ≤ X → 1 ≤ Y →
        (∀ c ∈ z.support,
          Squarefree c ∧ c ⊔ qS = ⊤ ∧ (Ideal.absNorm c : ℝ) ≤ Y) →
        (∑ᶠ d : Ideal (𝓞 F),
          if Squarefree d ∧ d ⊔ qS = ⊤ ∧ (Ideal.absNorm d : ℝ) ≤ X then
            ‖∑ c ∈ z.support, z c * (𝓕.χ c) d‖ ^ 2
          else 0) ≤
            L * (X * Y) ^ b * (X + Y) *
              ∑ c ∈ z.support, ‖z c‖ ^ 2 := by
  classical
  obtain ⟨C, hC⟩ := DedekindZetaZeroFree.LargeSieve.goldmakherLouvel F (primitive12_totallyComplex F ζ12 hζ12) qS 𝓕 b hb
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro X Y z hX hY hz
  have hkernel (d : Ideal (𝓞 F)) :
      (∑ᶠ c : Ideal (𝓞 F),
        if Squarefree c ∧ c ⊔ qS = ⊤ ∧ (Ideal.absNorm c : ℝ) ≤ Y then
          z c * (𝓕.χ c) d else 0) = ∑ c ∈ z.support, z c * (𝓕.χ c) d := by
    rw [finsum_eq_sum_of_support_subset _ (s := z.support)]
    · apply Finset.sum_congr rfl
      intro c hc
      simp only [if_pos (hz c hc)]
    · intro c hc
      by_contra hn
      have hzero : z c = 0 := Finsupp.notMem_support_iff.mp hn
      simpa [Function.mem_support, hzero] using hc
  have hmass :
      (∑ᶠ c : Ideal (𝓞 F),
        if Squarefree c ∧ c ⊔ qS = ⊤ ∧ (Ideal.absNorm c : ℝ) ≤ Y then
          ‖z c‖ ^ 2 else 0) = ∑ c ∈ z.support, ‖z c‖ ^ 2 := by
    rw [finsum_eq_sum_of_support_subset _ (s := z.support)]
    · apply Finset.sum_congr rfl
      intro c hc
      simp only [if_pos (hz c hc)]
    · intro c hc
      by_contra hn
      have hzero : z c = 0 := Finsupp.notMem_support_iff.mp hn
      simpa [Function.mem_support, hzero] using hc
  have hbound := hC X Y z hX hY
  simp only [hkernel, hmass] at hbound
  apply hbound.trans
  have hXY : 0 ≤ X + Y := by linarith
  have hnorm : 0 ≤ ∑ c ∈ z.support, ‖z c‖ ^ 2 :=
    Finset.sum_nonneg fun c _ => sq_nonneg _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg (by positivity) _))
      hXY) hnorm

theorem rm_hgl_oriented_masked
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12)
    (qS : Ideal (𝓞 F)) (𝓕 : QuadraticHeckeFamily F qS)
    (b : ℝ) (hb : 0 < b) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (X Y : ℝ) (z : Ideal (𝓞 F) →₀ ℂ)
        (R : Ideal (𝓞 F) → Prop) (ρ : Ideal (𝓞 F) → ℂ),
        1 ≤ X → 1 ≤ Y →
        (∀ c ∈ z.support,
          Squarefree c ∧ c ⊔ qS = ⊤ ∧ (Ideal.absNorm c : ℝ) ≤ Y) →
        (∀ d, ‖ρ d‖ ≤ 1) →
        (∑ᶠ d : Ideal (𝓞 F),
          if Squarefree d ∧ d ⊔ qS = ⊤ ∧ (Ideal.absNorm d : ℝ) ≤ X ∧ R d then
            ‖ρ d * ∑ c ∈ z.support, z c * (𝓕.χ c) d‖ ^ 2
          else 0) ≤
            L * (X * Y) ^ b * (X + Y) *
              ∑ c ∈ z.support, ‖z c‖ ^ 2 := by
  classical
  obtain ⟨L, hL, hbound⟩ := rm_hgl_oriented F ζ12 hζ12 qS 𝓕 b hb
  refine ⟨L, hL, ?_⟩
  intro X Y z R ρ hX hY hz hρ
  apply le_trans _ (hbound X Y z hX hY hz)
  have hfinite : {d : Ideal (𝓞 F) | (Ideal.absNorm d : ℝ) ≤ X}.Finite := by
    obtain ⟨n, hn⟩ := exists_nat_ge X
    apply (Ideal.finite_setOfPred_absNorm_le n).subset
    intro d hd
    exact_mod_cast (hd.trans hn)
  apply finsum_le_finsum
  · apply hfinite.subset
    intro d hd
    simp only [Function.mem_support] at hd
    by_contra hn
    simp only [Set.mem_setOf_eq] at hn
    simp [hn] at hd
  · apply hfinite.subset
    intro d hd
    simp only [Function.mem_support] at hd
    by_contra hn
    simp only [Set.mem_setOf_eq] at hn
    simp [hn] at hd
  · intro d
    by_cases hd : Squarefree d ∧ d ⊔ qS = ⊤ ∧ (Ideal.absNorm d : ℝ) ≤ X ∧ R d
    · have hd' : Squarefree d ∧ d ⊔ qS = ⊤ ∧ (Ideal.absNorm d : ℝ) ≤ X :=
        ⟨hd.1, hd.2.1, hd.2.2.1⟩
      simp only [if_pos hd, if_pos hd', norm_mul]
      have hmul : ‖ρ d‖ * ‖∑ c ∈ z.support, z c * (𝓕.χ c) d‖ ≤
          ‖∑ c ∈ z.support, z c * (𝓕.χ c) d‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hρ d) (norm_nonneg _)
      exact pow_le_pow_left₀ (by positivity) hmul 2
    · simp only [if_neg hd]
      split_ifs <;> positivity

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.GlobalPhaseExtension
section








section

open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SArithmeticData.GaussCorrection
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]
set_option backward.isDefEq.respectTransparency false

private lemma two_six_coeff (A : SArithmeticData F) (σ : F →+* ℂ)
    (v : HeightOneSpectrum (𝓞 F)) (a b : (v.adicCompletion F)ˣ) :
    σ (((A.actualLocalSymbol v 2 (Or.inl rfl) a b : Fˣ) : F)) =
    σ (((A.actualLocalSymbol v 6 (Or.inr (Or.inr rfl)) a b : Fˣ) : F)) ^ 3 := by
  have he : ((A.actualLocalSymbol v 2 (Or.inl rfl) a b : Fˣ) : F) =
      ((A.actualLocalSymbol v 6 (Or.inr (Or.inr rfl)) a b : Fˣ) : F) ^ 3 := by
    apply (algebraMap F (v.adicCompletion F)).injective
    have h := congrArg Units.val (A.actualLocalSymbol_two_six v a b)
    simpa only [Units.val_pow_eq_pow_val, A.finiteRootsEquiv_apply, map_pow] using h
  rw [he, map_pow]

theorem actualWeilSStructuralLaws (A : SArithmeticData F) (σ : F →+* ℂ)
    (H : A.V → A.V → Fˣ)
    (hActual : ∀ x y : A.G, H (QuotientGroup.mk' A.sixthPowers x)
      (QuotientGroup.mk' A.sixthPowers y) = (A.H_S x y : Fˣ)) :
    A.WeilSStructuralLaws H σ A.complexWeilPhase (fun v => A.finiteWeilPhase v.val) := by
  refine ⟨A.complexWeilPhase_one, (fun v => A.finiteWeilPhase_one v.val),
    A.complexWeilPhase_mul_sq, (fun v => A.finiteWeilPhase_mul_sq v.val), ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective A.sixthPowers x
    rw [hActual, ← A.H_S6_on_representatives, A.H_S6_alternating]
    rfl
  · intro x y
    rw [hActual]
    have hloc (v : {v // v ∈ A.Sf}) :
        A.finiteWeilPhase v.val (x.2 v) * A.finiteWeilPhase v.val (y.2 v) =
        σ (((A.actualLocalSymbol v.val 6 (Or.inr (Or.inr rfl)) (x.2 v) (y.2 v) : Fˣ) : F)) ^ 3 *
          A.finiteWeilPhase v.val ((x * y).2 v) := by
      have h := A.finiteWeilIndex_mul σ v.val (x.2 v) (y.2 v)
      change A.finiteWeilPhase v.val (x.2 v) * A.finiteWeilPhase v.val (y.2 v) = _ at h
      rw [two_six_coeff] at h
      exact h
    simp only [weilSProduct, complexWeilPhase, complexGamma, div_self one_ne_zero,
      Finset.prod_const_one, one_mul]
    rw [← Finset.prod_mul_distrib]
    simp only [hloc, Finset.prod_mul_distrib]
    congr 1
    simp only [H_S, SubmonoidClass.coe_finsetProd, Units.coe_prod, map_prod, Finset.prod_pow]

theorem classCharacterExtension_infinity (A : SArithmeticData F) (B : Subgroup A.V)
    (φ : B →* ℂˣ) (D : A.ClassCharacterExtension B φ)
    (w : InfinitePlace F) (z : w.Completionˣ) :
    A.ideleInfiniteComponent D.ideleCharacter w z = 1 := by
  obtain ⟨t, ht⟩ := A.infinite_unit_isPower w 6 (Or.inr (Or.inr rfl)) z
  let y : A.G := (Pi.mulSingle w z, 1)
  have hy : QuotientGroup.mk' A.sixthPowers y = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨(Pi.mulSingle w t, 1), ?_⟩
    apply Prod.ext
    · funext u
      by_cases hu : u = w
      · subst u; simpa [y] using ht
      · simp [y, Pi.mulSingle_eq_of_ne hu]
    · simp [y]
  have h := D.local_split_value y (1, 1) (by simpa using hy)
  have h' := congrArg (fun u : ℂˣ => (u : ℂ)) h
  have he : A.ideleSInverseProduct D.ideleCharacter y = 1 := by
    apply Circle.ext
    simpa using h'
  have hx : A.ideleSInverseProduct D.ideleCharacter y =
      (A.ideleInfiniteComponent D.ideleCharacter w z)⁻¹ := by
    simp only [ideleSInverseProduct, y, map_one, inv_one, Finset.prod_const_one, mul_one]
    rw [Finset.prod_eq_single w]
    · simp
    · intro u _ huw
      simp [Pi.mulSingle_eq_of_ne huw]
    · simp
  rw [hx] at he
  exact inv_eq_one.mp he

end
end DedekindZetaZeroFree.SArithmeticData.GaussCorrection

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.FiniteGammaNormalization
section






open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SArithmeticData.GaussCorrection
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

theorem finiteQuadraticStabilizes_free (A : SArithmeticData F) :
    ∀ (v : {v // v ∈ A.Sf}) (a : (v.val.adicCompletion F)ˣ),
      A.FiniteQuadraticStabilizes v.val a :=
  fun v a => A.finiteQuadratic_stabilizes v.val a

theorem finiteGamma_one_ne_zero_free (A : SArithmeticData F) :
    ∀ v : {v // v ∈ A.Sf}, A.finiteGamma v.val 1 ≠ 0 := by
  intro v h
  have hv := A.norm_finiteGamma v.val 1
  rw [h, norm_zero] at hv
  norm_num at hv

end
end DedekindZetaZeroFree.SArithmeticData.GaussCorrection

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.DavenportHasse.PrimeGaussIdentities
section







open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SArithmeticData.GaussCorrection
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

private theorem bridge (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (χ : MulChar (DHCubic.Residue F v) (𝓞 F))
    (hχ : DHCubic.IsNormalizedSextic F A v χ) :
    ∀ x : DHCubic.Residue F v,
      A.sexticResiduePowerChar σ I 1
        ((((Ideal.quotientEquivAlgOfEq (𝓞 F) hIv.symm).toRingEquiv.trans
      (ArithGaussCRT.exteriorQuotientEquiv A I))) x) =
      σ (χ x) := by
  let e : DHCubic.Residue F v ≃+* (A.R ⧸ A.extendIdeal I) :=
    ((Ideal.quotientEquivAlgOfEq (𝓞 F) hIv.symm).toRingEquiv.trans
      (ArithGaussCRT.exteriorQuotientEquiv A I))
  letI : Nontrivial (A.R ⧸ A.extendIdeal I) := e.symm.toEquiv.nontrivial
  intro x
  change A.sexticResiduePowerChar σ I 1 (e x) = σ (χ x)
  by_cases hx : x = 0
  · rw [hx, e.map_zero, MulChar.map_zero, MulChar.map_zero]
    exact (map_zero σ).symm
  have hxu : IsUnit x := isUnit_iff_ne_zero.mpr hx
  let u : (DHCubic.Residue F v)ˣ := hxu.unit
  let eu := Units.map e.toMonoidHom u
  obtain ⟨i, hi, hci⟩ := (hχ x hx).1
  obtain ⟨j, hj, hcj, hrj⟩ := A.sexticResidueFamily_normalized.2.1 I v hIv eu
  have he_x : (eu : A.R ⧸ A.extendIdeal I) = e x := by simp [eu, u]
  have hiq : Ideal.Quotient.mk (A.extendIdeal I)
      (algebraMap (𝓞 F) A.R (A.primitive_zeta12.toInteger ^ (2 * i))) =
      (e x) ^ ((Nat.card (A.R ⧸ A.extendIdeal I) - 1) / 6) := by
    have hh := congrArg e (hχ x hx).2
    rw [hci] at hh
    have hc : Nat.card (A.R ⧸ A.extendIdeal I) = Fintype.card (DHCubic.Residue F v) := by
      rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    rw [hc]
    simpa [e, ← hIv] using hh
  have hji : j = i := by
    have hp := A.exterior_sextic_primitive I (hIv ▸ v.isPrime.ne_top)
    apply hp.pow_inj hj hi
    have hh := hrj.trans (he_x ▸ hiq.symm)
    simpa only [map_pow, pow_mul] using hh
  have hval : (A.sexticResidueFamily I eu : F) = (χ x : F) := by
    rw [hcj, hci, hji]
    rfl
  have hn : sexticExponent 1 = 1 := by decide
  rw [sexticResiduePowerChar, hn, pow_one, ← he_x, MulChar.ofUnitHom_coe]
  change σ (A.sexticResidueFamily I eu) = σ (χ x)
  exact congrArg σ hval

private theorem gaussBridge (A : SArithmeticData F) (σ : F →+* ℂ)
    (hS : A.ContainsTraceBadPlaces) (I : A.Exterior)
    (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (p : A.R) (hp : A.Generates I p)
    (χ : MulChar (DHCubic.Residue F v) (𝓞 F))
    (hχ : DHCubic.IsNormalizedSextic F A v χ) :
    let e := (Ideal.quotientEquivAlgOfEq (𝓞 F) hIv.symm).toRingEquiv.trans
      (ArithGaussCRT.exteriorQuotientEquiv A I)
    let ψ := (Circle.coeHom.compAddChar (A.residueTraceCharacter hS I p hp)).compAddMonoidHom
      e.toAddMonoidHom
    ∀ j : ℕ, j < 6 → A.idealGauss σ hS I p hp j =
      FiniteGauss.normalizedGaussPower
        (χ.ringHomComp (σ.comp (algebraMap (𝓞 F) F))) ψ j := by
  dsimp only
  let e := (Ideal.quotientEquivAlgOfEq (𝓞 F) hIv.symm).toRingEquiv.trans
      (ArithGaussCRT.exteriorQuotientEquiv A I)
  letI : Finite (A.R ⧸ A.extendIdeal I) := A.exteriorResidue_finite I
  letI : Fintype (A.R ⧸ A.extendIdeal I) := Fintype.ofFinite _
  intro j hj
  have hn : sexticExponent (j : ℤ) = j := by
    unfold sexticExponent
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg j) (by omega), Int.toNat_natCast]
  have hchar : (fun x => MulChar.ofUnitHom ((Units.map σ.toMonoidHom).comp
      (A.sexticResidueFamily I)) (e x)) =
      (χ.ringHomComp (σ.comp (algebraMap (𝓞 F) F))) := by
    funext x
    simpa only [sexticResiduePowerChar, show sexticExponent 1 = 1 from rfl,
      pow_one, MulChar.ringHomComp_apply, RingHom.comp_apply] using bridge A σ I v hIv χ hχ x
  have hpow (x : DHCubic.Residue F v) :
      A.sexticResiduePowerChar σ I j (e x) =
        (χ.ringHomComp (σ.comp (algebraMap (𝓞 F) F)) ^ j) x := by
    rw [sexticResiduePowerChar, hn]
    by_cases hx : IsUnit x
    · let u := hx.unit
      have hxu : (u : DHCubic.Residue F v) = x := hx.unit_spec
      have heu : (Units.map e.toMonoidHom u : A.R ⧸ A.extendIdeal I) = e x := by
        simp [hxu]
      rw [← heu, MulChar.pow_apply_coe, ← hxu, MulChar.pow_apply_coe]
      exact congrArg (fun z : ℂ => z ^ j) (congrFun hchar u)
    · have hex : ¬ IsUnit (e x) := fun h => hx (by simpa using h.map e.symm.toMonoidHom)
      rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hex]
  have hc : A.exteriorNorm I = (Fintype.card (DHCubic.Residue F v) : ℝ) := by
    change (Ideal.absNorm I.val : ℝ) = _
    rw [← A.exteriorResidue_card I, ← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  unfold idealGauss FiniteGauss.normalizedGaussPower FiniteGauss.gaussPower gaussSum
  rw [hc, div_eq_mul_inv, mul_comm]
  congr 1
  rw [← e.toEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  change A.sexticResiduePowerChar σ I j (e x) * _ = _
  rw [hpow]
  rfl

private theorem primeIdentities
    (A : SArithmeticData F) (hS : A.ContainsTraceBadPlaces) (σ : F →+* ℂ)
    (B : Subgroup A.V) (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F))
    (hIv : I.val = v.asIdeal) (p : A.R) (hp : A.Generates I p)
    (a : Fˣ) (ha : A.IsAllowed B a) (hap : (a : F) = (p : F)) :
    A.idealGauss σ hS I p hp 2 ^ 3 =
      -DHCubic.lambda F A (σ.comp (algebraMap (DHCubic.E0 F A) F)) I.val ∧
    A.idealGauss σ hS I p hp 1 * A.idealGauss σ hS I p hp 2 =
      star (σ (A.sexticResidue I (4 : A.R))) * A.idealGauss σ hS I p hp 3 *
        A.idealGauss σ hS I p hp 2 ^ 3 := by
  have hv : v ∉ A.Sf := by
    intro hv
    have h := (A.exterior_iff ⟨I.val, I.prop.1⟩).mp I.prop.2 v hv
    rw [hIv, sup_idem] at h
    exact v.isPrime.ne_top h
  obtain ⟨χ, hχ, _⟩ := DHCubic.existsUnique_normalizedSextic F A v hv
  let e := (Ideal.quotientEquivAlgOfEq (𝓞 F) hIv.symm).toRingEquiv.trans
      (ArithGaussCRT.exteriorQuotientEquiv A I)
  let ψ := (Circle.coeHom.compAddChar (A.residueTraceCharacter hS I p hp)).compAddMonoidHom
      e.toAddMonoidHom
  have hψ : ψ ≠ 1 := by
    intro h
    apply A.residueTraceCharacter_prime_ne_one hS B I (hIv ▸ v.isPrime) p hp a hap ha
    ext x
    have hh := congrArg (fun f : AddChar (DHCubic.Residue F v) ℂ => f (e.symm x)) h
    change Circle.coeHom ((A.residueTraceCharacter hS I p hp) (e (e.symm x))) = 1 at hh
    rw [e.apply_symm_apply] at hh
    exact hh
  have hg (j : ℕ) (hj : j < 6) : A.idealGauss σ hS I p hp j =
      FiniteGauss.normalizedGaussPower (χ.ringHomComp (σ.comp (algebraMap (𝓞 F) F))) ψ j :=
    gaussBridge A σ hS I v hIv p hp χ hχ j hj
  have hg1 := hg 1 (by decide)
  have hg2 := hg 2 (by decide)
  have hg3 := hg 3 (by decide)
  norm_num only [Nat.cast_ofNat] at hg1 hg2 hg3
  have hcub : A.idealGauss σ hS I p hp 2 ^ 3 =
      -DHCubic.lambda F A (σ.comp (algebraMap (DHCubic.E0 F A) F)) I.val := by
    rw [hg2]
    exact hIv.symm ▸ DHCubic.gammaTwo_cube_canonical F A σ v hv χ hχ ψ hψ
  refine ⟨hcub, ?_⟩
  have hQ : Fintype.card (DHCubic.Residue F v) % 12 = 1 := by
    have hcard : Fintype.card (DHCubic.Residue F v) = Ideal.absNorm v.asIdeal := by
      rw [← Nat.card_eq_fintype_card, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rw [hcard]
    exact A.exterior_norm_mod_twelve v hv
  have hdup := FiniteGauss.normalizedGaussPower_sextic_duplication
    (χ.ringHomComp (σ.comp (algebraMap (𝓞 F) F))) ψ hQ
      (DHCubic.orderOf_normalizedSextic_complex F A v hv σ χ hχ) hψ
  have hfour : (χ.ringHomComp (σ.comp (algebraMap (𝓞 F) F))) (4 : DHCubic.Residue F v) =
      σ (A.sexticResidue I (4 : A.R)) := by
    have hb := bridge A σ I v hIv χ hχ (4 : DHCubic.Residue F v)
    have he4 : e (4 : DHCubic.Residue F v) = 4 := map_ofNat e 4
    change A.sexticResiduePowerChar σ I 1 (e 4) = _ at hb
    rw [he4] at hb
    change σ (χ 4) = _
    rw [← hb]
    rw [sexticResiduePowerChar, show sexticExponent 1 = 1 from rfl, pow_one]
    change MulChar.ofUnitHom ((Units.map σ.toMonoidHom).comp (A.sexticResidueFamily I)) 4 =
      σ (MulChar.ofUnitHom (A.sexticResidueFamily I) 4)
    by_cases hu : IsUnit (4 : A.R ⧸ A.extendIdeal I)
    · let u := hu.unit
      have huu : (u : A.R ⧸ A.extendIdeal I) = 4 := hu.unit_spec
      rw [← huu, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
      rfl
    · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu, map_zero]
  rw [hg1, hg2, hg3]
  rw [hfour] at hdup
  exact hdup

theorem primeGaussIdentities
    (A : SArithmeticData F) (hS : A.ContainsTraceBadPlaces) (σ : F →+* ℂ)
    (B : Subgroup A.V) (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F))
    (hIv : I.val = v.asIdeal) (p : A.R) (hp : A.Generates I p)
    (a : Fˣ) (ha : A.IsAllowed B a) (hap : (a : F) = (p : F)) :
    A.idealGauss σ hS I p hp 2 ^ 3 =
      -DHCubic.lambda F A (σ.comp (algebraMap (DHCubic.E0 F A) F)) I.val ∧
    A.idealGauss σ hS I p hp 1 * A.idealGauss σ hS I p hp 2 =
      star (σ (A.sexticResidue I (4 : A.R))) * A.idealGauss σ hS I p hp 3 *
        A.idealGauss σ hS I p hp 2 ^ 3 :=
  primeIdentities A hS σ B I v hIv p hp a ha hap

end
end DedekindZetaZeroFree.SArithmeticData.GaussCorrection

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.CubicCorrection.ExtensionData
section







open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SArithmeticData.GaussCorrection
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

structure CorrectedWeilExtension (A : SArithmeticData F) (H : A.V → A.V → Fˣ)
    (B : Subgroup A.V) (σ : F →+* ℂ) (hS : A.ContainsTraceBadPlaces) where
  G : A.ArithmeticIdeleClasses →* Circle
  continuous : Continuous G
  finiteOrder : A.IdeleCharacterHasFiniteOrder G
  unramified : A.IdeleCharacterUnramifiedOutside G
  infinity : ∀ (w : InfinitePlace F) (z : w.Completionˣ),
    A.ideleInfiniteComponent G w z = 1
  stabilized : ∀ (v : {v // v ∈ A.Sf}) (a : (v.val.adicCompletion F)ˣ),
    A.FiniteQuadraticStabilizes v.val a
  normalizer_ne_zero : ∀ v : {v // v ∈ A.Sf}, A.finiteGamma v.val 1 ≠ 0
  structural : A.WeilSStructuralLaws H σ A.complexWeilPhase
    (fun v => A.finiteWeilPhase v.val)
  local_recipe : ∀ (y : A.G), QuotientGroup.mk' A.sixthPowers y ∈ B →
    (A.ideleSInverseProduct G y : ℂ) =
      (σ (((A.H_S (A.diagonal CubicWeilCorrection.fourS) y : Fˣ) : F)))⁻¹ *
        A.weilSCorrection A.complexWeilPhase (fun v => A.finiteWeilPhase v.val) y
  prime : ∀ (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F))
    (hIv : I.val = v.asIdeal) (p : A.R) (hp : A.Generates I p)
    (a : Fˣ) (ha : A.IsAllowed B a) (hap : (a : F) = (p : F))
    (x : NumberField.IdeleGroup (𝓞 F) F), A.RepresentsExteriorIdeal I x →
      (G (QuotientGroup.mk x) : ℂ) =
        star (σ (A.sexticResidue I (4 : A.R))) * A.idealGauss σ hS I p hp 3

end
end DedekindZetaZeroFree.SArithmeticData.GaussCorrection

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.CubicCorrection.PrimeGaussIdentities
section







open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SArithmeticData.GaussCorrection
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

theorem corrected_primeGaussLaws
    (A : SArithmeticData F) (hS : A.ContainsTraceBadPlaces) (σ : F →+* ℂ)
    (H : A.V → A.V → Fˣ) (B : Subgroup A.V)
    (hActual : ∀ x y : A.G, H (QuotientGroup.mk' A.sixthPowers x)
      (QuotientGroup.mk' A.sixthPowers y) = (A.H_S x y : Fˣ))
    (hB : A.IsSUnitIsotropicComplement H B)
    (W : CorrectedWeilExtension A H B σ hS) :
    (∀ (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F))
      (hIv : I.val = v.asIdeal) (p : A.R) (hp : A.Generates I p)
      (a : Fˣ) (ha : A.IsAllowed B a) (hap : (a : F) = (p : F)),
        A.idealGauss σ hS I p hp 2 ^ 3 =
          -DHCubic.lambda F A (σ.comp (algebraMap (DHCubic.E0 F A) F)) I.val) ∧
    (∀ (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F))
      (hIv : I.val = v.asIdeal) (p : A.R) (hp : A.Generates I p)
      (a : Fˣ) (ha : A.IsAllowed B a) (hap : (a : F) = (p : F))
      (x : NumberField.IdeleGroup (𝓞 F) F), A.RepresentsExteriorIdeal I x →
        A.idealGauss σ hS I p hp 1 * A.idealGauss σ hS I p hp 2 =
          -DHCubic.lambda F A (σ.comp (algebraMap (DHCubic.E0 F A) F)) I.val *
            (W.G (QuotientGroup.mk x) : ℂ)) := by
  constructor
  · intro I v hIv p hp a ha hap
    exact (primeGaussIdentities A hS σ B I v hIv p hp a ha hap).1
  · intro I v hIv p hp a ha hap x hx
    obtain ⟨hcub, hdup⟩ := primeGaussIdentities A hS σ B I v hIv p hp a ha hap
    rw [hdup, hcub, W.prime I v hIv p hp a ha hap x hx]
    ring

end
end DedekindZetaZeroFree.SArithmeticData.GaussCorrection

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.QuadraticGaussCorrection
section








open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SArithmeticData.GaussCorrection.CorrectedWeilSource
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

private lemma outside_prime_good (A : SArithmeticData F) (w : HeightOneSpectrum (𝓞 F))
    (hw : w ∉ A.Sf) : ¬ (ResidueTrace.rationalPrimeBelow w).val ∣ 6 := by
  intro hd
  apply hw
  apply A.above_six
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  have hz := (CharP.cast_eq_zero_iff (𝓞 F ⧸ w.asIdeal)
    (ringChar (𝓞 F ⧸ w.asIdeal)) 6).mpr hd
  simpa only [map_ofNat, Nat.cast_ofNat] using hz
private lemma outside_prime_ideal (A : SArithmeticData F) (w : HeightOneSpectrum (𝓞 F))
    (hw : w ∉ A.Sf) : ∃ J : A.Exterior, J.val = w.asIdeal := by
  refine ⟨⟨w.asIdeal, w.ne_bot, ?_⟩, rfl⟩
  apply (A.exterior_iff ⟨w.asIdeal, w.ne_bot⟩).mpr
  intro v hv
  apply w.isMaximal.coprime_of_ne v.isMaximal
  intro he
  exact hw (HeightOneSpectrum.asIdeal_injective he ▸ hv)
private lemma outside_unit_index (A : SArithmeticData F) (w : HeightOneSpectrum (𝓞 F))
    (hw : w ∉ A.Sf) (hS : A.ContainsTraceBadPlaces)
    (b : (w.adicCompletion F)ˣ) (hb : Valued.v (b : w.adicCompletion F) = 1) :
    A.finiteWeilIndex w b = 1 := by
  obtain ⟨J,hJ⟩ := outside_prime_ideal A w hw
  have hmem := (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one).mpr hb
  let u : (w.adicCompletionIntegers F)ˣ :=
    ⟨⟨b, hmem.1⟩, ⟨(b⁻¹ : (w.adicCompletion F)ˣ), hmem.2⟩,
      Subtype.ext b.val_inv, Subtype.ext b.inv_val⟩
  have hu : Units.map (w.adicCompletionIntegers F).subtype.toMonoidHom u = b := by
    apply Units.ext
    rfl
  rw [← hu]
  exact A.finiteWeilIndex_exterior_unit J w hJ (outside_prime_good A w hw) (hS w hw) u

theorem weilSCorrection_diagonal_prime (A : SArithmeticData F)
    (σ : F →+* ℂ) (hS : A.ContainsTraceBadPlaces) (B : Subgroup A.V)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (p : A.R) (hp : A.Generates I p) (a : Fˣ)
    (hap : (a : F) = (p : F)) (ha : A.IsAllowed B a) :
    A.weilSCorrection A.complexWeilPhase (fun w => A.finiteWeilPhase w.val)
      (A.diagonal a) = A.idealGauss σ hS I p hp 3 := by
  have hvS : v ∉ A.Sf := ArithmeticContext.actual_exterior_prime_outside A I v hIv
  let f : HeightOneSpectrum (𝓞 F) → Circle := fun w =>
    A.finiteWeilIndex w (Units.map (algebraMap F (w.adicCompletion F)).toMonoidHom a⁻¹)
  have hout (w : HeightOneSpectrum (𝓞 F)) (hwS : w ∉ A.Sf) (hwv : w ≠ v) : f w = 1 := by
    have hnot : ¬ I.val ≤ w.asIdeal := by
      rw [hIv]
      intro hle
      exact hwv (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle)).symm
    have hval := ArithmeticContext.actual_generator_valuation_unit A I p a hp hap w hwS hnot
    apply outside_unit_index A w hwS hS
    change Valued.v (algebraMap F (w.adicCompletion F) ((a⁻¹ : Fˣ) : F)) = 1
    rw [HeightOneSpectrum.algebraMap_adicCompletion]
    simp only [Function.comp_apply, Algebra.algebraMap_self]
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    simp only [Units.val_inv_eq_inv_val, map_inv₀, RingHom.id_apply, hval, inv_one]
  have hsupp : Function.mulSupport f ⊆ (insert v A.Sf : Finset _) := by
    intro w hw
    by_contra hnot
    have hnot' : w ≠ v ∧ w ∉ A.Sf := by
      simpa only [Finset.mem_coe, Finset.mem_insert, not_or] using hnot
    exact hw (hout w hnot'.2 hnot'.1)
  have hglob := A.normalizedWeilIndex_product a⁻¹
  have hinf (w : InfinitePlace F) : A.infiniteWeilIndex w
      (Units.map (algebraMap F w.Completion).toMonoidHom a⁻¹) = 1 := by
    apply Circle.ext
    exact A.complexWeilPhase_eq_one w _
  simp only [hinf, Finset.prod_const_one, one_mul] at hglob
  change (∏ᶠ w, f w) = 1 at hglob
  rw [finprod_eq_prod_of_mulSupport_subset f hsupp, Finset.prod_insert hvS] at hglob
  have hcorr : (∏ w ∈ A.Sf, f w)⁻¹ = f v := by
    apply inv_eq_of_mul_eq_one_right
    simpa only [mul_comm] using hglob
  have heval := A.finiteWeilIndex_exterior_inv_generator σ hS B I v hIv
    (outside_prime_good A v hvS) (hS v hvS) p hp a hap ha
  have hc : A.weilSCorrection A.complexWeilPhase (fun w => A.finiteWeilPhase w.val)
      (A.diagonal a) = ((∏ w ∈ A.Sf, f w)⁻¹ : Circle) := by
    change ((∏ w : InfinitePlace F, A.complexWeilPhase w
      ((Units.map (algebraMap F w.Completion).toMonoidHom a)⁻¹)) *
      ∏ w : A.Sf, A.finiteWeilPhase w.val
        ((Units.map (algebraMap F (w.val.adicCompletion F)).toMonoidHom a)⁻¹))⁻¹ = _
    simp only [A.complexWeilPhase_eq_one, Finset.prod_const_one, one_mul]
    rw [Circle.coe_inv]
    change _ = (Circle.coeHom (∏ w ∈ A.Sf, f w))⁻¹
    rw [map_prod, ← Finset.prod_coe_sort A.Sf (fun w => Circle.coeHom (f w))]
    simp only [f, map_inv]
    rfl
  rw [hc, hcorr]
  change (A.finiteWeilIndex v
    (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a⁻¹) : ℂ) = _
  rw [map_inv]
  exact heval.1.trans heval.2

end
end DedekindZetaZeroFree.SArithmeticData.GaussCorrection.CorrectedWeilSource

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.CubicCorrection.CharacterExtension
section









open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SArithmeticData.GaussCorrection
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

theorem correctedPhaseGluing (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) (σ : F →+* ℂ)
    (H : A.V → A.V → Fˣ) (B : Subgroup A.V)
    (hB : A.IsSUnitIsotropicComplement H B)
    (h : A.WeilSStructuralLaws H σ A.complexWeilPhase
      (fun v => A.finiteWeilPhase v.val)) :
    ∃ (φ : B →* ℂˣ) (D : A.ClassCharacterExtension B φ),
      (∀ b : B, φ b ^ 6 = 1) ∧
      (∀ (y : A.G) (hy : QuotientGroup.mk' A.sixthPowers y ∈ B),
        (A.ideleSInverseProduct D.ideleCharacter y : ℂ) =
          (σ (((A.H_S (A.diagonal CubicWeilCorrection.fourS) y : Fˣ) : F)))⁻¹ *
            A.weilSCorrection A.complexWeilPhase (fun v => A.finiteWeilPhase v.val) y) := by
  obtain ⟨φ, D, h6, hrecipe⟩ :=
    CubicWeilCorrection.phaseClassExtension A hCl σ H B hB
      A.complexWeilPhase (fun v => A.finiteWeilPhase v.val) h
  refine ⟨φ, D, h6, ?_⟩
  intro y hy
  rw [hrecipe y hy, CubicWeilCorrection.cubicS_coe]

theorem correctedWeilExtension (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) (hS : A.ContainsTraceBadPlaces)
    (σ : F →+* ℂ) (H : A.V → A.V → Fˣ) (B : Subgroup A.V)
    (hActual : ∀ x y : A.G, H (QuotientGroup.mk' A.sixthPowers x)
      (QuotientGroup.mk' A.sixthPowers y) = (A.H_S x y : Fˣ))
    (hB : A.IsSUnitIsotropicComplement H B) :
    Nonempty (CorrectedWeilExtension A H B σ hS) := by
  obtain ⟨φ, D, _h6, hrecipe⟩ := correctedPhaseGluing A hCl σ H B hB
    (actualWeilSStructuralLaws A σ H hActual)
  refine ⟨{
    G := D.ideleCharacter
    continuous := D.continuous
    finiteOrder := D.finiteOrder
    unramified := D.unramified
    infinity := classCharacterExtension_infinity A B φ D
    stabilized := finiteQuadraticStabilizes_free A
    normalizer_ne_zero := finiteGamma_one_ne_zero_free A
    structural := actualWeilSStructuralLaws A σ H hActual
    local_recipe := fun y hy => hrecipe y hy
    prime := ?_ }⟩
  intro I v hIv p hp a ha hap x hx
  have hideal := (localArithmeticLaws A D.ideleCharacter D.continuous D.unramified).1
    I x a p hx hp hap
  calc
    (D.ideleCharacter (QuotientGroup.mk x) : ℂ) =
        (A.ideleSInverseProduct D.ideleCharacter (A.diagonal a) : ℂ) :=
      congrArg (fun z : Circle => (z : ℂ)) hideal
    _ = (σ (((A.H_S (A.diagonal CubicWeilCorrection.fourS)
          (A.diagonal a) : Fˣ) : F)))⁻¹ *
        A.weilSCorrection A.complexWeilPhase (fun w => A.finiteWeilPhase w.val)
          (A.diagonal a) := hrecipe (A.diagonal a) ha
    _ = star (σ (A.sexticResidue I (4 : A.R))) * A.idealGauss σ hS I p hp 3 := by
      rw [CorrectedWeilSource.inverse_four_hilbert_eq_star_residue A σ I p hp a hap,
        CorrectedWeilSource.weilSCorrection_diagonal_prime A σ hS B I v hIv p hp a hap ha]

end
end DedekindZetaZeroFree.SArithmeticData.GaussCorrection

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.RayCharacterCorrectionFactors
section










section

open scoped NumberField Classical nonZeroDivisors
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SArithmeticData.GaussCorrection
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

private lemma count_eq (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (v : HeightOneSpectrum (𝓞 F)) :
    FractionalIdeal.count F v (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      (idealPrimeExponent v.asIdeal I : ℤ) := by
  rw [FractionalIdeal.count_coe F v hI]
  unfold idealPrimeExponent
  congr 1
  rw [Associates.factors_mk _ hI,
    Associates.count_some (Associates.irreducible_mk.mpr v.irreducible),
    ← Multiset.count_map_eq_count' _ _ Subtype.val_injective,
    Associates.map_subtype_coe_factors', UniqueFactorizationMonoid.factors_eq_normalizedFactors,
    ← Multiset.count_map_eq_count' _ _ (Associates.mk_injective (M := Ideal (𝓞 F)))]

private lemma exterior_coprime (A : SArithmeticData F) (I : A.Exterior) :
    I.val ⊔ A.modulus = ⊤ := by
  by_contra h
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal (I.val ⊔ A.modulus) h
  have hp0 : p ≠ ⊥ := by
    intro he
    apply I.property.1
    apply bot_unique
    have hh : I.val ≤ p := le_trans le_sup_left hle
    simpa only [he] using hh
  let v : HeightOneSpectrum (𝓞 F) := ⟨p, hp.isPrime, hp0⟩
  have hv : v ∈ A.Sf := A.modulus_support v (le_trans le_sup_right hle)
  have hi := (A.exterior_iff ⟨I.val, I.property.1⟩).mp I.property.2 v hv
  have : I.val ⊔ v.asIdeal ≤ p := sup_le (le_trans le_sup_left hle) le_rfl
  rw [hi] at this
  exact hp.ne_top (top_unique this)

private lemma representative_fractional (A : SArithmeticData F) (I : A.Exterior)
    (x : NumberField.IdeleGroup (𝓞 F) F) (hx : A.RepresentsExteriorIdeal I x) :
    _root_.IdeleGroup.fractionalIdeal ((_root_.IdeleGroup.equivAdeleRingUnits).symm x) =
      RayClassBridge.integralUnit F I.val I.property.1 := by
  apply _root_.FractionalIdealGroup.ext_count
  intro v
  change FractionalIdeal.count F v
    ((FractionalIdealGroup.factorization (FiniteIdeleGroup.valuationVector
      (((_root_.IdeleGroup.equivAdeleRingUnits).symm x).2))) : FractionalIdeal _ F) = _
  rw [FractionalIdealGroup.count_factorization]
  change (FiniteIdeleGroup.localOrder v (((_root_.IdeleGroup.equivAdeleRingUnits).symm x).2 v)).toAdd =
    FractionalIdeal.count F v (I.val : FractionalIdeal _ F)
  rw [count_eq I.val I.property.1 v, FiniteIdeleGroup.localOrder_apply]
  change -WithZero.log (Valued.v (x.val.2 v)) = _
  by_cases hv : v ∈ A.Sf
  · rw [hx.2.1 v hv]
    have hi := (A.exterior_iff ⟨I.val, I.property.1⟩).mp I.property.2 v hv
    have hn : ¬ v.asIdeal ∣ I.val := by
      intro hh
      have ht := sup_le (Ideal.dvd_iff_le.mp hh) le_rfl
      rw [hi] at ht
      exact v.isMaximal.ne_top (top_unique ht)
    have hz : (Associates.mk v.asIdeal).count (Associates.mk I.val).factors = 0 := by
      simpa only [ne_eq, not_not] using (mt (Associates.count_ne_zero_iff_dvd I.property.1 v.irreducible).mp hn)
    have hh := FractionalIdeal.count_coe F v I.property.1
    rw [hz] at hh
    rw [← count_eq I.val I.property.1 v, hh]
    simp
  · rw [hx.2.2 v hv]
    change -WithZero.log (WithZero.exp (-(idealPrimeExponent v.asIdeal I.val : ℤ))) = _
    rw [WithZero.log_exp, neg_neg]

private lemma representative_primeTo (A : SArithmeticData F) (I : A.Exterior)
    (x : NumberField.IdeleGroup (𝓞 F) F) (hx : A.RepresentsExteriorIdeal I x) :
    (_root_.IdeleGroup.equivAdeleRingUnits).symm x ∈ RayClass.idelePrimeToModulusSubgroup
      (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal F
        (RayClassBridge.narrowIdealModulus F A.modulus A.modulus_ne_zero)) := by
  constructor
  · have h1 : ((_root_.IdeleGroup.equivAdeleRingUnits).symm x).1 = 1 := by
      apply Units.ext
      funext w
      exact hx.1 w
    rw [h1]
    exact one_mem _
  · intro v hv
    have hv' : v ∈ A.Sf := by
      apply A.modulus_support
      have hs := RayClassBridge.narrowIdealModulus_support F A.modulus A.modulus_ne_zero
      exact (Set.ext_iff.mp hs v).mp hv
    have h1 : ((_root_.IdeleGroup.equivAdeleRingUnits).symm x).2 v = 1 := by
      apply Units.ext
      exact hx.2.1 v hv'
    rw [h1]
    exact one_mem _

private lemma representative_evaluation (A : SArithmeticData F) (η : RayClassCharacter F A.modulus)
    (x : NumberField.IdeleGroup (𝓞 F) F) (I : A.Exterior)
    (hx : A.RepresentsExteriorIdeal I x) :
    (RayClassBridge.ideleClassCharacter F
      (primitive12_totallyComplex F A.zeta12 A.primitive_zeta12)
      A.modulus A.modulus_ne_zero η
      (QuotientGroup.mk ((_root_.IdeleGroup.equivAdeleRingUnits).symm x)) : ℂ) = η I.val := by
  let m := RayClassBridge.narrowIdealModulus F A.modulus A.modulus_ne_zero
  let m' := ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal F m
  let a : RayClass.idelePrimeToModulusSubgroup m' :=
    ⟨(_root_.IdeleGroup.equivAdeleRingUnits).symm x, representative_primeTo A I x hx⟩
  have hc := exterior_coprime A I
  have hm : RayClass.primeToIdealMap m' a =
      RayClassBridge.integralPrimeTo F A.modulus A.modulus_ne_zero I.val I.property.1 hc := by
    apply Subtype.ext
    exact representative_fractional A I x hx
  have he : ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginal F m
      (RayClassBridge.integralRayClass F A.modulus A.modulus_ne_zero I.val I.property.1 hc) =
      RayClass.idealRayProjection m' a := by
    rw [RayClass.idealRayProjection, MonoidHom.comp_apply, hm]
    rfl
  have hh : (ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele F m).symm
      (QuotientGroup.mk' m'.congruenceSubgroup (QuotientGroup.mk' (_root_.IdeleGroup.principalSubgroup F) a.val)) =
      RayClassBridge.integralRayClass F A.modulus A.modulus_ne_zero I.val I.property.1 hc := by
    apply (ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele F m).injective
    rw [MulEquiv.apply_symm_apply]
    apply (RayClass.rayClassGroupEquivIdealRayClassGroup m').injective
    rw [GlobalClassFieldTheory.GlobalClassFields.rayClassGroupEquivIdealRayClassGroup_mk_primeTo]
    change _ = (RayClass.rayClassGroupEquivIdealRayClassGroup m')
      ((RayClass.rayClassGroupEquivIdealRayClassGroup m').symm
        (ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginal F m _))
    rw [MulEquiv.apply_symm_apply]
    exact he.symm
  change (RayClassBridge.rayCharacter F (primitive12_totallyComplex F A.zeta12 A.primitive_zeta12) A.modulus A.modulus_ne_zero η
    ((ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele F m).symm
      (QuotientGroup.mk' m'.congruenceSubgroup (QuotientGroup.mk' (_root_.IdeleGroup.principalSubgroup F) a.val))) : ℂ) = _
  rw [hh]
  exact RayClassBridge.rayCharacter_integral F _ A.modulus A.modulus_ne_zero η I.val I.property.1 hc

private lemma infinite_comparison (w : InfinitePlace F) (z : w.Completionˣ) :
    _root_.IdeleGroup.ideleClassGroupEquivMathlib F (_root_.IdeleGroup.infinitePlaceIdeleClass w z) =
      NumberField.IdeleClassGroup.ofCompletion (𝓞 F) F w z := by
  change QuotientGroup.mk (_root_.IdeleGroup.equivAdeleRingUnits (_root_.IdeleGroup.infinitePlaceIdele w z)) =
    QuotientGroup.mk (NumberField.IdeleGroup.ofCompletion (𝓞 F) F w z)
  congr 1
  apply Units.ext
  apply Prod.ext
  · funext v
    change ((_root_.IdeleGroup.infiniteComponent v (_root_.IdeleGroup.infinitePlaceIdele w z)) : v.Completion) =
      (Pi.mulSingle w (z : w.Completion)) v
    by_cases hv : v = w
    · subst v
      rw [_root_.IdeleGroup.infinitePlaceIdele_infiniteComponent_same, Pi.mulSingle_eq_same]
    · rw [_root_.IdeleGroup.infinitePlaceIdele_infiniteComponent_of_ne w v z hv,
        Pi.mulSingle_eq_of_ne hv]
      rfl
  · rfl

theorem rayExtension (A : SArithmeticData F)
    (η : RayClassCharacter F A.modulus) :
    ∃ η_id : A.ArithmeticIdeleClasses →* Circle,
      Continuous η_id ∧ A.IdeleCharacterHasFiniteOrder η_id ∧
      A.IdeleCharacterUnramifiedOutside η_id ∧
      (∀ (I : A.Exterior) (x : NumberField.IdeleGroup (𝓞 F) F),
        A.RepresentsExteriorIdeal I x →
          (η_id (QuotientGroup.mk x) : ℂ) = η I.val) ∧
      (∀ (w : InfinitePlace F) (z : w.Completionˣ),
        A.ideleInfiniteComponent η_id w z = 1) := by
  let hc := primitive12_totallyComplex F A.zeta12 A.primitive_zeta12
  let e := (_root_.IdeleGroup.ideleClassGroupContinuousMulEquivMathlib F).symm
  let χ := (RayClassBridge.ideleClassCharacter F hc A.modulus A.modulus_ne_zero η).comp e.toMonoidHom
  have hn : ∀ x, ‖(χ x : ℂ)‖ = 1 := fun x =>
    RayClassBridge.ideleClassCharacter_norm F hc A.modulus A.modulus_ne_zero η (e x)
  let Φ : A.ArithmeticIdeleClasses →* Circle :=
    { toFun := fun x => ⟨χ x, by change (χ x : ℂ) ∈ Metric.sphere 0 1; simpa using hn x⟩
      map_one' := by apply Subtype.ext; exact congrArg (fun u : ℂˣ => (u : ℂ)) χ.map_one
      map_mul' := by intro x y; apply Subtype.ext; exact congrArg (fun u : ℂˣ => (u : ℂ)) (χ.map_mul x y) }
  have hcΦ : Continuous Φ := by
    have hχ : Continuous χ := (RayClassBridge.ideleClassCharacter_continuous F hc A.modulus A.modulus_ne_zero η).comp e.continuous
    exact (Units.continuous_val.comp hχ).subtype_mk _
  refine ⟨Φ, hcΦ, ?_, ?_, ?_, ?_⟩
  · refine ⟨Nat.card (ClassFieldTheory.RayClassGroup (RayClassBridge.narrowIdealModulus F A.modulus A.modulus_ne_zero)),
      RayClassBridge.ideleClassCharacter_exponent_pos F A.modulus A.modulus_ne_zero, ?_⟩
    intro x
    apply Subtype.ext
    exact congrArg (fun u : ℂˣ => (u : ℂ)) (RayClassBridge.ideleClassCharacter_pow_card F hc A.modulus A.modulus_ne_zero η (e x))
  · intro v hv u hu
    apply Subtype.ext
    change (RayClassBridge.ideleClassCharacter F hc A.modulus A.modulus_ne_zero η
      (e (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u)) : ℂ) = 1
    have he : e (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) = _root_.IdeleGroup.finitePlaceIdeleClass v u := by
      apply (_root_.IdeleGroup.ideleClassGroupEquivMathlib F).injective
      change (_root_.IdeleGroup.ideleClassGroupEquivMathlib F) ((_root_.IdeleGroup.ideleClassGroupEquivMathlib F).symm _) = _
      rw [MulEquiv.apply_symm_apply, _root_.IdeleGroup.ideleClassGroupEquivMathlib_finitePlaceIdeleClass]
    rw [he]
    have hm : ¬ A.modulus ≤ v.asIdeal := fun hm => hv (A.modulus_support v hm)
    have hu' : u ∈ (v.adicCompletionIntegers F).units :=
      HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr hu
    exact congrArg (fun u : ℂˣ => (u : ℂ))
      (RayClassBridge.ideleClassCharacter_finitePlaceIdeleClass_unit_of_not_dvd F hc A.modulus A.modulus_ne_zero η v hm u hu')
  · intro I x hx
    exact representative_evaluation A η x I hx
  · intro w z
    apply Subtype.ext
    change (RayClassBridge.ideleClassCharacter F hc A.modulus A.modulus_ne_zero η
      (e (NumberField.IdeleClassGroup.ofCompletion (𝓞 F) F w z)) : ℂ) = 1
    have he : e (NumberField.IdeleClassGroup.ofCompletion (𝓞 F) F w z) = _root_.IdeleGroup.infinitePlaceIdeleClass w z := by
      apply (_root_.IdeleGroup.ideleClassGroupEquivMathlib F).injective
      change (_root_.IdeleGroup.ideleClassGroupEquivMathlib F) ((_root_.IdeleGroup.ideleClassGroupEquivMathlib F).symm _) = _
      rw [MulEquiv.apply_symm_apply, infinite_comparison]
    rw [he]
    exact congrArg (fun u : ℂˣ => (u : ℂ))
      (RayClassBridge.ideleClassCharacter_infinitePlaceIdeleClass F hc A.modulus A.modulus_ne_zero η w z)

end
end DedekindZetaZeroFree.SArithmeticData.GaussCorrection

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.SArithmeticData

noncomputable section
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]

def correctionTheta (A : SArithmeticData F)
    (Λ G η_id : A.ArithmeticIdeleClasses →* Circle) :
    A.ArithmeticIdeleClasses →* Circle :=
  Λ⁻¹ * G⁻¹ * η_id

def correctionLS (A : SArithmeticData F)
    (Λ G η_id : A.ArithmeticIdeleClasses →* Circle) (y : A.G) : Circle :=
  A.ideleSInverseProduct (A.correctionTheta Λ G η_id) y

structure GaussCorrectionOutput (A : SArithmeticData F)
    (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus)
    (hS : A.ContainsTraceBadPlaces) where

  H : A.V → A.V → Fˣ
  H_actual : ∀ x y : A.G,
    H (QuotientGroup.mk' A.sixthPowers x)
        (QuotientGroup.mk' A.sixthPowers y) = (A.H_S x y : Fˣ)
  B : Subgroup A.V
  B_complement : A.IsSUnitIsotropicComplement H B
  Λ : A.ArithmeticIdeleClasses →* Circle
  G : A.ArithmeticIdeleClasses →* Circle
  η_id : A.ArithmeticIdeleClasses →* Circle
  Λ_continuous : Continuous Λ
  G_continuous : Continuous G
  eta_continuous : Continuous η_id
  G_finiteOrder : A.IdeleCharacterHasFiniteOrder G
  eta_finiteOrder : A.IdeleCharacterHasFiniteOrder η_id
  Λ_unramified : A.IdeleCharacterUnramifiedOutside Λ
  G_unramified : A.IdeleCharacterUnramifiedOutside G
  eta_unramified : A.IdeleCharacterUnramifiedOutside η_id

  Λ_ideal : ∀ (I : A.Exterior) (x : NumberField.IdeleGroup (𝓞 F) F),
    A.RepresentsExteriorIdeal I x →
      (Λ (QuotientGroup.mk x) : ℂ) =
        DHCubic.lambda F A (σ.comp (algebraMap (DHCubic.E0 F A) F)) I.val

  eta_ideal : ∀ (I : A.Exterior) (x : NumberField.IdeleGroup (𝓞 F) F),
    A.RepresentsExteriorIdeal I x → (η_id (QuotientGroup.mk x) : ℂ) = η I.val

  G_prime : ∀ (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F))
    (hIv : I.val = v.asIdeal) (p : A.R) (hp : A.Generates I p)
    (a : Fˣ) (ha : A.IsAllowed B a) (hap : (a : F) = (p : F))
    (x : NumberField.IdeleGroup (𝓞 F) F), A.RepresentsExteriorIdeal I x →
      (G (QuotientGroup.mk x) : ℂ) =
        star (σ (A.sexticResidue I (4 : A.R))) * A.idealGauss σ hS I p hp 3

  Λ_infinity : ∀ (w : InfinitePlace F) (z : w.Completionˣ),
    (A.ideleInfiniteComponent Λ w z : ℂ) =
      (DHCubic.infinityComponent (DHCubic.E0 F A) F
        (σ.comp (algebraMap (DHCubic.E0 F A) F)) w
        (InfinitePlace.Completion.extensionEmbedding w (z : w.Completion)))⁻¹
  G_infinity : ∀ (w : InfinitePlace F) (z : w.Completionˣ),
    A.ideleInfiniteComponent G w z = 1
  eta_infinity : ∀ (w : InfinitePlace F) (z : w.Completionˣ),
    A.ideleInfiniteComponent η_id w z = 1

  gammaTwo_cube : ∀ (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F))
    (hIv : I.val = v.asIdeal) (p : A.R) (hp : A.Generates I p)
    (a : Fˣ) (ha : A.IsAllowed B a) (hap : (a : F) = (p : F)),
      A.idealGauss σ hS I p hp 2 ^ 3 =
        -DHCubic.lambda F A (σ.comp (algebraMap (DHCubic.E0 F A) F)) I.val

  gammaOne_gammaTwo : ∀ (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F))
    (hIv : I.val = v.asIdeal) (p : A.R) (hp : A.Generates I p)
    (a : Fˣ) (ha : A.IsAllowed B a) (hap : (a : F) = (p : F))
    (x : NumberField.IdeleGroup (𝓞 F) F), A.RepresentsExteriorIdeal I x →
      A.idealGauss σ hS I p hp 1 * A.idealGauss σ hS I p hp 2 =
        -DHCubic.lambda F A (σ.comp (algebraMap (DHCubic.E0 F A) F)) I.val *
          (G (QuotientGroup.mk x) : ℂ)

  theta_ideal_local : ∀ (I : A.Exterior) (x : NumberField.IdeleGroup (𝓞 F) F)
    (a : Fˣ) (r : A.R), A.RepresentsExteriorIdeal I x →
      A.Generates I r → (a : F) = (r : F) →
      A.correctionTheta Λ G η_id (QuotientGroup.mk x) =
        A.ideleSInverseProduct (A.correctionTheta Λ G η_id) (A.diagonal a)
  theta_unit : ∀ ε : A.U,
    A.ideleSInverseProduct (A.correctionTheta Λ G η_id) (A.diagonal ε.val) = 1
  theta_continuous : Continuous (A.correctionTheta Λ G η_id)
  theta_unramified : A.IdeleCharacterUnramifiedOutside (A.correctionTheta Λ G η_id)

  finite_locallyConstant : ∀ v : {v // v ∈ A.Sf},
    ∀ z : (v.val.adicCompletion F)ˣ,
      ∃ U : Set (v.val.adicCompletion F)ˣ, IsOpen U ∧ z ∈ U ∧
        ∀ t ∈ U,
          A.ideleFiniteComponent (A.correctionTheta Λ G η_id) v.val t =
            A.ideleFiniteComponent (A.correctionTheta Λ G η_id) v.val z

  infinity_angular : ∀ w : InfinitePlace F,
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      ∀ z : w.Completionˣ,
        (((A.ideleInfiniteComponent (A.correctionTheta Λ G η_id) w z)⁻¹ : Circle) : ℂ) =
          DHCubic.angular (InfinitePlace.Completion.extensionEmbedding w (z : w.Completion)) ^ n ∧
        (A.ideleInfiniteComponent (A.correctionTheta Λ G η_id) w z : ℂ) =
          DHCubic.angular (InfinitePlace.Completion.extensionEmbedding w (z : w.Completion)) ^ (-n)
  infinity_no_radial : ∀ (w : InfinitePlace F) (z u : w.Completionˣ) (r : ℝ),
    0 < r → InfinitePlace.Completion.extensionEmbedding w (u : w.Completion) = (r : ℂ) →
      A.ideleInfiniteComponent (A.correctionTheta Λ G η_id) w (z * u) =
        A.ideleInfiniteComponent (A.correctionTheta Λ G η_id) w z

theorem exists_gaussCorrectionOutput
    (A : SArithmeticData F) (hCl : Subsingleton (ClassGroup A.R))
    (hS : A.ContainsTraceBadPlaces) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) :
    Nonempty (A.GaussCorrectionOutput σ η hS) := by
  obtain ⟨H, B, hActual, hB⟩ := GaussCorrection.actualComplement A hCl
  obtain ⟨Λ, hΛcont, hΛunram, hΛideal, hΛinf⟩ :=
    GaussCorrection.eisensteinExtension A σ
  obtain ⟨η_id, hηcont, hηorder, hηunram, hηideal, hηinf⟩ :=
    GaussCorrection.rayExtension A η
  obtain ⟨W⟩ := GaussCorrection.correctedWeilExtension A hCl hS σ H B hActual hB
  obtain ⟨hcube, hdup⟩ :=
    GaussCorrection.corrected_primeGaussLaws A hS σ H B hActual hB W
  have hθcont : Continuous (A.correctionTheta Λ W.G η_id) := by
    change Continuous (Λ⁻¹ * W.G⁻¹ * η_id)
    have hGcont := W.continuous
    fun_prop
  have hθunram : A.IdeleCharacterUnramifiedOutside
      (A.correctionTheta Λ W.G η_id) := by
    intro v hv x hx
    change (A.ideleFiniteComponent Λ v x)⁻¹ *
      (A.ideleFiniteComponent W.G v x)⁻¹ *
      (A.ideleFiniteComponent η_id v x) = 1
    rw [hΛunram v hv x hx, W.unramified v hv x hx, hηunram v hv x hx]
    simp
  obtain ⟨hθideal, hθunit, hθfinite⟩ := GaussCorrection.localArithmeticLaws A
    (A.correctionTheta Λ W.G η_id) hθcont hθunram
  have hθinf (w : InfinitePlace F) (z : w.Completionˣ) :
      A.ideleInfiniteComponent (A.correctionTheta Λ W.G η_id) w z =
        (A.ideleInfiniteComponent Λ w z)⁻¹ := by
    change (A.ideleInfiniteComponent Λ w z)⁻¹ *
      (A.ideleInfiniteComponent W.G w z)⁻¹ *
      (A.ideleInfiniteComponent η_id w z) = _
    rw [W.infinity, hηinf]
    simp
  refine ⟨{
    H := H, H_actual := hActual, B := B, B_complement := hB
    Λ := Λ, G := W.G, η_id := η_id
    Λ_continuous := hΛcont, G_continuous := W.continuous, eta_continuous := hηcont
    G_finiteOrder := W.finiteOrder, eta_finiteOrder := hηorder
    Λ_unramified := hΛunram, G_unramified := W.unramified, eta_unramified := hηunram
    Λ_ideal := hΛideal, eta_ideal := hηideal, G_prime := W.prime
    Λ_infinity := hΛinf, G_infinity := W.infinity, eta_infinity := hηinf
    gammaTwo_cube := hcube, gammaOne_gammaTwo := hdup
    theta_ideal_local := hθideal, theta_unit := hθunit
    theta_continuous := hθcont, theta_unramified := hθunram
    finite_locallyConstant := hθfinite
    infinity_angular := ?_, infinity_no_radial := ?_ }⟩
  · intro w
    obtain ⟨_, m, hm, hang⟩ := DHCubic.infinity_angular (DHCubic.E0 F A) F A
      (σ.comp (algebraMap (DHCubic.E0 F A) F)) w
    refine ⟨-m, ?_, ?_⟩
    · rcases hm with rfl | rfl <;> simp
    · intro z
      have hz : InfinitePlace.Completion.extensionEmbedding w (z : w.Completion) ≠ 0 :=
        (map_ne_zero (InfinitePlace.Completion.extensionEmbedding w)).mpr (Units.ne_zero z)
      rw [hθinf]
      simp only [inv_inv, Circle.coe_inv]
      rw [hΛinf, hang _ hz, zpow_neg, neg_neg]
      simp
  · intro w z u r hr hu
    rw [hθinf, hθinf]
    apply congrArg Inv.inv
    apply Subtype.ext
    change (A.ideleInfiniteComponent Λ w (z * u) : ℂ) =
      (A.ideleInfiniteComponent Λ w z : ℂ)
    rw [hΛinf, hΛinf]
    simp only [Units.val_mul, map_mul, hu]
    rw [mul_comm, DHCubic.infinity_no_radial _ _ _ _ _ r hr]

theorem GaussCorrectionOutput.prime_theta
    {A : SArithmeticData F} {σ : F →+* ℂ}
    {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}
    (D : A.GaussCorrectionOutput σ η hS)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (p : A.R) (hp : A.Generates I p) (a : Fˣ)
    (ha : A.IsAllowed D.B a) (hap : (a : F) = (p : F))
    (x : NumberField.IdeleGroup (𝓞 F) F) (hx : A.RepresentsExteriorIdeal I x) :
    A.idealGauss σ hS I p hp 1 * A.idealGauss σ hS I p hp 2 *
        (A.correctionTheta D.Λ D.G D.η_id (QuotientGroup.mk x) : ℂ) =
      -η I.val := by
  rw [D.gammaOne_gammaTwo I v hIv p hp a ha hap x hx,
    ← D.Λ_ideal I x hx]
  have hcancel :
      (D.Λ (QuotientGroup.mk x) : ℂ) * (D.G (QuotientGroup.mk x) : ℂ) *
        (A.correctionTheta D.Λ D.G D.η_id (QuotientGroup.mk x) : ℂ) =
      (D.η_id (QuotientGroup.mk x) : ℂ) := by
    simp only [correctionTheta, MonoidHom.mul_apply, MonoidHom.inv_apply,
      Circle.coe_mul, Circle.coe_inv]
    have hΛ := Circle.coe_ne_zero (D.Λ (QuotientGroup.mk x))
    have hG := Circle.coe_ne_zero (D.G (QuotientGroup.mk x))
    field_simp
  calc
    _ = -((D.Λ (QuotientGroup.mk x) : ℂ) * (D.G (QuotientGroup.mk x) : ℂ) *
        (A.correctionTheta D.Λ D.G D.η_id (QuotientGroup.mk x) : ℂ)) := by ring
    _ = -η I.val := by rw [hcancel, D.eta_ideal I x hx]

namespace CorrectionAssembly

theorem correctionTheta_continuous (A : SArithmeticData F)
    (Λ G η_id : A.ArithmeticIdeleClasses →* Circle)
    (hΛ : Continuous Λ) (hG : Continuous G) (hη : Continuous η_id) :
    Continuous (A.correctionTheta Λ G η_id) := by
  change Continuous (Λ⁻¹ * G⁻¹ * η_id)
  fun_prop

theorem correctionTheta_unramified (A : SArithmeticData F)
    (Λ G η_id : A.ArithmeticIdeleClasses →* Circle)
    (hΛ : A.IdeleCharacterUnramifiedOutside Λ)
    (hG : A.IdeleCharacterUnramifiedOutside G)
    (hη : A.IdeleCharacterUnramifiedOutside η_id) :
    A.IdeleCharacterUnramifiedOutside (A.correctionTheta Λ G η_id) := by
  intro v hv x hx
  change (A.ideleFiniteComponent Λ v x)⁻¹ *
    (A.ideleFiniteComponent G v x)⁻¹ *
    (A.ideleFiniteComponent η_id v x) = 1
  rw [hΛ v hv x hx, hG v hv x hx, hη v hv x hx]
  simp

theorem correctionTheta_infinity (A : SArithmeticData F)
    (Λ G η_id : A.ArithmeticIdeleClasses →* Circle)
    (hG : ∀ (w : InfinitePlace F) (z : w.Completionˣ),
      A.ideleInfiniteComponent G w z = 1)
    (hη : ∀ (w : InfinitePlace F) (z : w.Completionˣ),
      A.ideleInfiniteComponent η_id w z = 1)
    (w : InfinitePlace F) (z : w.Completionˣ) :
    A.ideleInfiniteComponent (A.correctionTheta Λ G η_id) w z =
      (A.ideleInfiniteComponent Λ w z)⁻¹ := by
  change (A.ideleInfiniteComponent Λ w z)⁻¹ *
    (A.ideleInfiniteComponent G w z)⁻¹ *
    (A.ideleInfiniteComponent η_id w z) = _
  rw [hG, hη]
  simp

theorem correctionTheta_infinity_angular (A : SArithmeticData F)
    (σ : F →+* ℂ) (Λ G η_id : A.ArithmeticIdeleClasses →* Circle)
    (hΛ : ∀ (w : InfinitePlace F) (z : w.Completionˣ),
      (A.ideleInfiniteComponent Λ w z : ℂ) =
        (DHCubic.infinityComponent (DHCubic.E0 F A) F
          (σ.comp (algebraMap (DHCubic.E0 F A) F)) w
          (InfinitePlace.Completion.extensionEmbedding w (z : w.Completion)))⁻¹)
    (hG : ∀ (w : InfinitePlace F) (z : w.Completionˣ),
      A.ideleInfiniteComponent G w z = 1)
    (hη : ∀ (w : InfinitePlace F) (z : w.Completionˣ),
      A.ideleInfiniteComponent η_id w z = 1)
    (w : InfinitePlace F) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧ ∀ z : w.Completionˣ,
      (((A.ideleInfiniteComponent (A.correctionTheta Λ G η_id) w z)⁻¹ : Circle) : ℂ) =
        DHCubic.angular (InfinitePlace.Completion.extensionEmbedding w (z : w.Completion)) ^ n ∧
      (A.ideleInfiniteComponent (A.correctionTheta Λ G η_id) w z : ℂ) =
        DHCubic.angular (InfinitePlace.Completion.extensionEmbedding w (z : w.Completion)) ^ (-n) := by
  obtain ⟨_, m, hm, hang⟩ := DHCubic.infinity_angular (DHCubic.E0 F A) F A
    (σ.comp (algebraMap (DHCubic.E0 F A) F)) w
  refine ⟨-m, ?_, ?_⟩
  · rcases hm with rfl | rfl <;> simp
  · intro z
    have hz : InfinitePlace.Completion.extensionEmbedding w (z : w.Completion) ≠ 0 :=
      (map_ne_zero (InfinitePlace.Completion.extensionEmbedding w)).mpr (Units.ne_zero z)
    rw [correctionTheta_infinity A Λ G η_id hG hη]
    simp only [inv_inv, Circle.coe_inv]
    rw [hΛ, hang _ hz, zpow_neg, neg_neg]
    simp

theorem correctionTheta_infinity_no_radial (A : SArithmeticData F)
    (σ : F →+* ℂ) (Λ G η_id : A.ArithmeticIdeleClasses →* Circle)
    (hΛ : ∀ (w : InfinitePlace F) (z : w.Completionˣ),
      (A.ideleInfiniteComponent Λ w z : ℂ) =
        (DHCubic.infinityComponent (DHCubic.E0 F A) F
          (σ.comp (algebraMap (DHCubic.E0 F A) F)) w
          (InfinitePlace.Completion.extensionEmbedding w (z : w.Completion)))⁻¹)
    (hG : ∀ (w : InfinitePlace F) (z : w.Completionˣ),
      A.ideleInfiniteComponent G w z = 1)
    (hη : ∀ (w : InfinitePlace F) (z : w.Completionˣ),
      A.ideleInfiniteComponent η_id w z = 1)
    (w : InfinitePlace F) (z u : w.Completionˣ) (r : ℝ) (hr : 0 < r)
    (hu : InfinitePlace.Completion.extensionEmbedding w (u : w.Completion) = (r : ℂ)) :
    A.ideleInfiniteComponent (A.correctionTheta Λ G η_id) w (z * u) =
      A.ideleInfiniteComponent (A.correctionTheta Λ G η_id) w z := by
  rw [correctionTheta_infinity A Λ G η_id hG hη,
    correctionTheta_infinity A Λ G η_id hG hη]
  apply congrArg Inv.inv
  apply Subtype.ext
  change (A.ideleInfiniteComponent Λ w (z * u) : ℂ) =
    (A.ideleInfiniteComponent Λ w z : ℂ)
  rw [hΛ, hΛ]
  simp only [Units.val_mul, map_mul, hu]
  rw [mul_comm, DHCubic.infinity_no_radial _ _ _ _ _ r hr]

end CorrectionAssembly

end
end DedekindZetaZeroFree.SArithmeticData

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.PrincipalizingRayCharacterContext
section









open scoped NumberField Classical nonZeroDivisors
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

noncomputable section
set_option autoImplicit false

namespace SArithmeticData

variable {F : Type} [Field F] [NumberField F]

def unitQuotientClass (A : SArithmeticData F) : A.UnitQuotient →* A.V :=
  QuotientGroup.lift A.unitSixthPowers (A.sClass.comp A.U.subtype) (by
    intro u hu
    obtain ⟨t, rfl⟩ := hu
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨A.diagonal t.val, by simp [sClass]⟩)

structure GeneralArithmeticContext (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces) where
  principal : IsPrincipalIdealRing A.R
  classGroup_trivial : Subsingleton (ClassGroup A.R)
  fractional_principal : ∀ I : FractionalIdeal A.R⁰ F, IsUnit I →
    ∃ x : Fˣ, I = FractionalIdeal.spanSingleton A.R⁰ (x : F)
  unit_injective : Function.Injective A.unitQuotientClass
  unit_image : A.unitQuotientClass.range = A.E
  correction : A.GaussCorrectionOutput σ η hS
  units_lagrangian : A.IsSelfOrthogonal correction.H A.E
  primary_two : A.PrimaryLagrangianComplementSpec correction.H correction.B 2
  primary_three : A.PrimaryLagrangianComplementSpec correction.H correction.B 3

  reciprocity : A.SexticReciprocitySpec correction.B correction.H

  allowed_integral : ∀ I : A.Exterior, ∃ (r : A.R) (a : Fˣ),
    A.Generates I r ∧ (a : F) = (r : F) ∧ A.IsAllowed correction.B a

  allowed_unique : ∀ (I : FractionalIdeal A.R⁰ F) (a b : Fˣ),
    A.IsAllowedGenerator correction.B I a →
    A.IsAllowedGenerator correction.B I b → a / b ∈ A.sUnitSixthPowers
  normOne_compact : CompactSpace (A.G1 ⧸ A.Gamma1)

  prime_target : ∀ (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F))
    (hIv : I.val = v.asIdeal) (p : A.R) (hp : A.Generates I p)
    (a : Fˣ) (ha : A.IsAllowed correction.B a) (hap : (a : F) = (p : F))
    (x : NumberField.IdeleGroup (𝓞 F) F), A.RepresentsExteriorIdeal I x →
      A.idealGauss σ hS I p hp 1 * A.idealGauss σ hS I p hp 2 *
        (A.correctionTheta correction.Λ correction.G correction.η_id
          (QuotientGroup.mk x) : ℂ) = -η I.val

theorem unitQuotientClass_injective (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) :
    Function.Injective A.unitQuotientClass := by
  apply (injective_iff_map_eq_one A.unitQuotientClass).mpr
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H u =>
    have hpow : A.diagonal u.val ∈ A.sixthPowers :=
      (QuotientGroup.eq_one_iff _).mp hq
    obtain ⟨g, hg⟩ := hpow
    have hlocal :
        (∀ w, ∃ b, b ^ 6 = (A.diagonal u.val).1 w) ∧
        (∀ v, ∃ b, b ^ 6 = (A.diagonal u.val).2 v) := by
      constructor
      · intro w
        exact ⟨g.1 w, congrArg (fun x : A.G => x.1 w) hg⟩
      · intro v
        exact ⟨g.2 v, congrArg (fun x : A.G => x.2 v) hg⟩
    obtain ⟨b, hb⟩ := A.local_power_injection F hCl 6 (by simp) u hlocal
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨b, hb⟩

theorem unitQuotientClass_range (A : SArithmeticData F) :
    A.unitQuotientClass.range = A.E := by
  ext v
  constructor
  · rintro ⟨q, rfl⟩
    induction q using QuotientGroup.induction_on with
    | H u =>
      exact ⟨A.diagonal u.val, ⟨u.val, u.property, rfl⟩, rfl⟩
  · rintro ⟨g, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨QuotientGroup.mk' A.unitSixthPowers ⟨u, hu⟩, rfl⟩

theorem classGroup_subsingleton_of_principalization (A : SArithmeticData F)
    (hfrac : ∀ I : FractionalIdeal A.R⁰ F, IsUnit I →
      ∃ x : Fˣ, I = FractionalIdeal.spanSingleton A.R⁰ (x : F)) :
    Subsingleton (ClassGroup A.R) := by
  have hall : ∀ C : ClassGroup A.R, C = 1 := by
    intro C
    refine ClassGroup.induction F (fun I => ?_) C
    apply ClassGroup.mk_eq_one_iff.mpr
    obtain ⟨x, hx⟩ := hfrac I I.isUnit
    exact (FractionalIdeal.isPrincipal_iff _).mpr ⟨x, hx⟩
  exact ⟨fun C D => (hall C).trans (hall D).symm⟩

theorem principalIdealRing_of_classGroup_subsingleton (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) :
    IsPrincipalIdealRing A.R := by
  letI := hCl
  constructor
  intro J
  by_cases hJ : J = ⊥
  · subst J; exact bot_isPrincipal
  let E : A.Exterior := A.exteriorIdealEquiv.symm ⟨J, hJ⟩
  have hext : A.extendIdeal E = J := by
    rw [← A.exteriorIdealEquiv_apply]
    simp [E]
  have hO : IsUnit (E.val : FractionalIdeal (𝓞 F)⁰ F) :=
    isUnit_iff_ne_zero.mpr (FractionalIdeal.coeIdeal_ne_zero.mpr E.property.1)
  have hunit : IsUnit (J : FractionalIdeal A.R⁰ F) := by
    rw [← hext]
    change IsUnit ((Ideal.map (algebraMap (𝓞 F) A.R) E.val : Ideal A.R) :
      FractionalIdeal A.R⁰ F)
    rw [← FractionalIdeal.extendedHom_coeIdeal_eq_map (K := F) F A.R E.val]
    exact hO.map (FractionalIdeal.extendedHom F A.R)
  exact ClassGroup.isPrincipal_of_isUnit_coeIdeal (K := F) J hunit

end SArithmeticData

theorem exists_principalizing_sArithmeticData_with_trace_bad_set
    (F : Type) [Field F] [NumberField F]
    (S₀ T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ T → ResidueTrace.IsSelfDual v)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥)
    (zeta12 : F) (hzeta12 : IsPrimitiveRoot zeta12 12) :
    ∃ A : SArithmeticData F,
      A.S₀ = S₀ ∧ A.modulus = 𝔪 ∧ A.zeta12 = zeta12 ∧
      A.ContainsTraceBadPlaces ∧
      (∀ I : FractionalIdeal A.R⁰ F, IsUnit I →
        ∃ x : Fˣ, I = FractionalIdeal.spanSingleton A.R⁰ (x : F)) := by
  obtain ⟨A, hbad, hmod, hζ, hfrac⟩ :=
    exists_principalizing_sArithmeticData F (S₀ ∪ T) 𝔪 h𝔪 zeta12 hzeta12
  let A' : SArithmeticData F := { A with
    S₀ := S₀
    bad_subset := by
      intro v hv
      exact A.bad_subset (hbad ▸ Finset.mem_union_left T hv) }
  refine ⟨A', rfl, hmod, hζ, ?_, hfrac⟩
  intro v hv
  apply hT v
  intro hvT
  apply hv
  exact A.bad_subset (hbad ▸ Finset.mem_union_right S₀ hvT)

theorem exists_generalArithmeticContext
    (F : Type) [Field F] [NumberField F]
    (S₀ : Finset (HeightOneSpectrum (𝓞 F)))
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥)
    (zeta12 : F) (hzeta12 : IsPrimitiveRoot zeta12 12)
    (σ : F →+* ℂ) (η : RayClassCharacter F 𝔪) :
    ∃ (A : SArithmeticData F), A.S₀ = S₀ ∧ A.zeta12 = zeta12 ∧
      ∃ (hmod : A.modulus = 𝔪) (hS : A.ContainsTraceBadPlaces),
        Nonempty (A.GeneralArithmeticContext σ (hmod.symm ▸ η) hS) := by
  obtain ⟨T, hT⟩ := ArithmeticContext.exists_trace_exclusion_set F
  obtain ⟨A, hbad, hmod, hζ, hS, hfrac⟩ :=
    exists_principalizing_sArithmeticData_with_trace_bad_set
      F S₀ T hT 𝔪 h𝔪 zeta12 hzeta12
  have hCl := A.classGroup_subsingleton_of_principalization hfrac
  obtain ⟨D⟩ := SArithmeticData.exists_gaussCorrectionOutput
     A hCl hS σ (hmod.symm ▸ η)
  obtain ⟨hE, htwo, hthree⟩ :=
    ArithmeticContext.actual_hilbert_lagrangian_properties
      A hCl D.H D.B D.H_actual D.B_complement
  refine ⟨A, hbad, hζ, hmod, hS, ⟨{
    principal := A.principalIdealRing_of_classGroup_subsingleton hCl
    classGroup_trivial := hCl
    fractional_principal := hfrac
    unit_injective := A.unitQuotientClass_injective hCl
    unit_image := A.unitQuotientClass_range
    correction := D
    units_lagrangian := hE
    primary_two := htwo
    primary_three := hthree
    reciprocity := ArithmeticContext.actual_hilbert_sextic_reciprocity
      A D.H D.B D.H_actual D.B_complement
    allowed_integral := fun I =>
      A.exists_allowed_integral_generator hCl D.H D.B D.B_complement I
    allowed_unique := fun I a b ha hb =>
      A.allowed_generator_unique_mod_sixth hCl D.H D.B D.B_complement I a b ha hb
    normOne_compact := ArithmeticContext.normOne_sixth_unit_quotient_compact A
    prime_target := fun I v hIv p hp a ha hap x hx =>
      D.prime_theta I v hIv p hp a ha hap x hx }⟩⟩

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.FiniteOrderLocalRegularity
section






open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SArithmeticData.CorrectionTopology
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]

variable {F : Type} [Field F] [NumberField F]

lemma infinite_embedding_continuous (w : InfinitePlace F) :
    Continuous (NumberField.IdeleClassGroup.ofCompletion (𝓞 F) F w) := by
  apply continuous_quot_mk.comp
  apply Continuous.units_map
  change Continuous (fun z : w.Completion =>
    (NumberField.InfiniteAdeleRing.ofCompletion w z, (1 : FiniteAdeleRing (𝓞 F) F)))
  apply Continuous.prodMk _ continuous_const
  change Continuous (fun z : w.Completion => Pi.mulSingle w z)
  fun_prop

lemma finite_embedding_continuous (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 F) F v) := by
  apply continuous_quot_mk.comp
  apply Continuous.units_map
  change Continuous (fun z : v.adicCompletion F =>
    ((1 : InfiniteAdeleRing F), FiniteAdeleRing.ofAdicCompletion F v z))
  apply Continuous.prodMk continuous_const
  let a := fun w : HeightOneSpectrum (𝓞 F) => (w.adicCompletionIntegers F : Set (w.adicCompletion F))
  let f : v.adicCompletion F → RestrictedProduct (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletion F)
      a (Filter.principal {v}ᶜ) := fun z => ⟨Pi.mulSingle v z, by
        rw [Filter.eventually_principal]
        intro w hw
        rw [Pi.mulSingle_eq_of_ne (by simpa using hw)]
        exact one_mem _⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr (by
    change Continuous (fun z : v.adicCompletion F => Pi.mulSingle v z)
    fun_prop)
  have hi : Filter.cofinite ≤ Filter.principal ({v}ᶜ : Set (HeightOneSpectrum (𝓞 F))) := by
    simp
  exact (RestrictedProduct.continuous_inclusion hi).comp hf

end
end DedekindZetaZeroFree.SArithmeticData.CorrectionTopology

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.LocalSeriesDefinitions
section








open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section
namespace DedekindZetaZeroFree.LocalFiniteSums
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

abbrev ExteriorPrime (A : SArithmeticData F) :=
  {p : HeightOneSpectrum (𝓞 F) // p.asIdeal ⊔ A.cS = ⊤}

def primeIdeal (p : ExteriorPrime A) : A.Exterior :=
  ⟨p.val.asIdeal, p.val.ne_bot, p.property⟩

abbrev LocalField (p : ExteriorPrime A) := p.val.adicCompletion F
abbrev LocalIntegers (p : ExteriorPrime A) := p.val.adicCompletionIntegers F

def generator (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) : A.R :=
  Classical.choose (C.allowed_integral (primeIdeal p))

private theorem generator_spec (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) :
    ∃ a : Fˣ, A.Generates (primeIdeal p) (generator C p) ∧
      (a : F) = (generator C p : F) ∧ A.IsAllowed C.correction.B a :=
  Classical.choose_spec (C.allowed_integral (primeIdeal p))

theorem generator_generates (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) : A.Generates (primeIdeal p) (generator C p) :=
  (generator_spec C p).choose_spec.1

theorem generator_allowed (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) :
    A.IsAllowed C.correction.B (Units.mk0 (generator C p : F)
      (by exact_mod_cast (generator_generates C p).1)) := by
  obtain ⟨a, _, ha, hallowed⟩ := generator_spec C p
  convert hallowed using 1
  apply Units.ext
  exact ha.symm

def uniformizer (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) : LocalField p :=
  algebraMap F (LocalField p) (generator C p : F)

def Q (p : ExteriorPrime A) : ℝ := A.exteriorNorm (primeIdeal p)

def powerIdeal (p : ExteriorPrime A) (n : ℕ) : A.Exterior :=
  ExteriorIdealEuler.pow (primeIdeal p) n

 theorem generator_power_generates (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) :
    A.Generates (powerIdeal p n) (generator C p ^ n) := by
  refine ⟨pow_ne_zero _ (generator_generates C p).1, ?_⟩
  rw [← Ideal.span_singleton_pow, (generator_generates C p).2]
  exact (Ideal.map_pow _ _ _).symm

abbrev Residue (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) :=
  FiniteTransform.Residue A.R.toSubring (generator C p ^ n)

instance residueFinite (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) : Finite (Residue C p n) := by
  change Finite (A.R ⧸ Ideal.span {generator C p ^ n})
  rw [(generator_power_generates C p n).2]
  exact A.exteriorResidue_finite (powerIdeal p n)

instance residueFintype (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) : Fintype (Residue C p n) := Fintype.ofFinite _

def residueMap (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) : A.R →+* Residue C p n :=
  FiniteTransform.residueMap A.R.toSubring (generator C p ^ n)

def lifts (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) : FiniteTransform.ResidueLifts
      A.R.toSubring (generator C p ^ n) :=
  FiniteTransform.canonicalLifts A.R.toSubring (generator C p ^ n)

def chi (p : ExteriorPrime A) : MulChar (A.R ⧸ A.extendIdeal (primeIdeal p)) ℂ :=
  A.sexticResiduePowerChar σ (primeIdeal p) 1

def reduction (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (hn : n ≠ 0) :
    Residue C p n →+* (A.R ⧸ A.extendIdeal (primeIdeal p)) :=
  Ideal.Quotient.factor (by
    rw [← (generator_generates C p).2]
    apply Ideal.span_le.mpr
    rintro x (rfl : x = generator C p ^ n)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact Ideal.mem_span_singleton'.mpr ⟨generator C p ^ r, by rw [pow_succ]⟩)

def maskedPower (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (a : ℤ) (x : Residue C p n) : ℂ :=
  if hn : n = 0 then 1 else
    if IsUnit x then
      A.sexticResiduePowerChar σ (primeIdeal p) a (reduction C p n hn x)
    else 0

def negativeTrace (p : ExteriorPrime A) : AddChar (LocalField p) Circle :=
  -(ResidueTrace.localTraceCharacter p.val)

def quotientTrace (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) : AddChar (Residue C p n) Circle := by
  let ψ := A.residueTraceCharacter hS (powerIdeal p n) (generator C p ^ n)
    (generator_power_generates C p n)
  rw [← (generator_power_generates C p n).2] at ψ
  exact ψ

def psi (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (x : Residue C p n) : ℂ :=
  (quotientTrace C p n x : ℂ)

def Ctk (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t k J : ℕ) : ℂ :=
  ∑ d : Residue C p k,
    if residueMap C p k (generator C p ^ J) =
        residueMap C p k (generator C p ^ t) * d then
      maskedPower C p k k d *
        ∑ v : Residue C p t, maskedPower C p t t v *
          psi C p (k + t) (residueMap C p (k + t)
            ((generator C p ^ J - generator C p ^ t * (lifts C p k).val d) *
              (lifts C p t).val v))
    else 0

def T (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (a : ℤ) (y : Residue C p 1) : ℂ :=
  ∑ x : Residue C p 1, maskedPower C p 1 a x * psi C p 1 (y * x)

def tau (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (a : ℤ) : ℂ := T C p a 1

def gammaTwo (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) : ℂ :=
  A.idealGauss σ hS (primeIdeal p) (generator C p) (generator_generates C p) 2

def vartheta (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) : ℂ :=
  (A.correctionLS C.correction.Λ C.correction.G C.correction.η_id
    (A.diagonal (Units.mk0 (generator C p : F)
      (by exact_mod_cast (generator_generates C p).1))) : ℂ)

def qPower (p : ExteriorPrime A) (s : ℂ) : ℂ :=
  Complex.exp (s * (Real.log (Q p) : ℂ))

def seriesTerm (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (j : Fin 6) (θ : {θ : ℂ // ‖θ‖ = 1})
    (e : Fin 2) (l k m : ℕ) (ξ w z : ℂ) : ℂ :=
  gammaTwo C p ^ e.val * vartheta C p ^ (e.val + 3 * l) *
    θ.val ^ ((k : ℤ) - (e.val : ℤ) - 3 * (l : ℤ)) *
    Ctk C p (e.val + 3 * l) k (j.val + 6 * m) *
    qPower p (-(e.val : ℂ) * (1 / 2 + ξ) - (l : ℂ) * (1 + 3 * ξ) -
      (k : ℂ) * w - 6 * (m : ℂ) * z)

def f (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (j : Fin 6) (θ : {θ : ℂ // ‖θ‖ = 1})
    (ξ w z : ℂ) : ℂ :=
  ∑' i : Fin 2 × ℕ × ℕ × ℕ,
    seriesTerm C p j θ i.1 i.2.1 i.2.2.1 i.2.2.2 ξ w z

end DedekindZetaZeroFree.LocalFiniteSums

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.UnitOrbitNormSummability
section








open scoped NumberField Classical nonZeroDivisors

noncomputable section
set_option maxHeartbeats 800000

namespace DedekindZetaZeroFree.ProbeOrbitNormSum

variable {F : Type} [Field F] [NumberField F]

abbrev Nonzero (A : SArithmeticData F) := {h : A.R // h ≠ 0}

abbrev Gamma (A : SArithmeticData F) := A.unitSixthPowers

instance gammaMulAction (A : SArithmeticData F) : MulAction (Gamma A) (Nonzero A) where
  smul γ h := ⟨(A.unitEquiv γ.val : A.R) * h.val,
    mul_ne_zero (Units.ne_zero _) h.property⟩
  one_smul h := by
    apply Subtype.ext
    change (A.unitEquiv (1 : A.U) : A.R) * h.val = h.val
    simp
  mul_smul γ δ h := by
    apply Subtype.ext
    change (A.unitEquiv (γ.val * δ.val) : A.R) * h.val =
      (A.unitEquiv γ.val : A.R) * ((A.unitEquiv δ.val : A.R) * h.val)
    simp [mul_assoc]

abbrev Orbit (A : SArithmeticData F) :=
  Quotient (MulAction.orbitRel (Gamma A) (Nonzero A))

def orbitMk (A : SArithmeticData F) (h : Nonzero A) : Orbit A :=
  Quotient.mk _ h

def principalExterior (A : SArithmeticData F) (h : Nonzero A) : A.Exterior :=
  A.exteriorIdealEquiv.symm
    ⟨Ideal.span {h.val}, Ideal.span_singleton_eq_bot.not.mpr h.property⟩

theorem principalExterior_generates (A : SArithmeticData F) (h : Nonzero A) :
    A.Generates (principalExterior A h) h.val := by
  refine ⟨h.property, ?_⟩
  rw [← A.exteriorIdealEquiv_apply]
  simp [principalExterior]

theorem principalExterior_orbitRel (A : SArithmeticData F) (h k : Nonzero A)
    (hhk : MulAction.orbitRel (Gamma A) (Nonzero A) h k) :
    principalExterior A h = principalExterior A k := by
  obtain ⟨γ, rfl⟩ := (MulAction.orbitRel_apply).mp hhk
  apply A.exteriorIdealEquiv.injective
  apply Subtype.ext
  simp only [principalExterior, Equiv.apply_symm_apply]
  change Ideal.span {(A.unitEquiv γ.val : A.R) * k.val} = Ideal.span {k.val}
  exact Ideal.span_singleton_mul_left_unit (Units.isUnit _) _

def orbitIdeal (A : SArithmeticData F) : Orbit A → A.Exterior :=
  Quotient.lift (principalExterior A) (principalExterior_orbitRel A)

theorem orbitIdeal_mk (A : SArithmeticData F) (h : Nonzero A) :
    orbitIdeal A (orbitMk A h) = principalExterior A h := rfl

def orbitNorm (A : SArithmeticData F) (o : Orbit A) : ℝ :=
  A.exteriorNorm (orbitIdeal A o)

theorem orbitNorm_eq_snorm (A : SArithmeticData F) (h : Nonzero A)
    (a : Fˣ) (ha : (a : F) = (h.val : F)) :
    orbitNorm A (orbitMk A h) = A.norm (A.diagonal a) := by
  exact (A.generator_norm _ _ (principalExterior_generates A h) a ha).symm

theorem orbitNorm_pos (A : SArithmeticData F) (o : Orbit A) :
    0 < orbitNorm A o := by
  exact A.exteriorNorm_pos _

abbrev IdealFiber (A : SArithmeticData F) (I : A.Exterior) :=
  {o : Orbit A // orbitIdeal A o = I}

theorem unitQuotient_finite (A : SArithmeticData F) : Finite A.UnitQuotient := by
  letI := SArithmeticData.sunitSixthPowerQuotient_finite F A
  exact Finite.of_equiv (PowerQuotient A.Rˣ 6)
    (LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv A.U A.Rˣ 6 A.unitEquiv).symm.toEquiv

theorem orbitIdeal_surjective (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) : Function.Surjective (orbitIdeal A) := by
  letI := hCl
  intro I
  have hunit : IsUnit (A.extendIdeal I : FractionalIdeal A.R⁰ F) := by
    have hO : IsUnit (I.val : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) :=
      isUnit_iff_ne_zero.mpr (FractionalIdeal.coeIdeal_ne_zero.mpr I.property.1)
    change IsUnit ((Ideal.map (algebraMap (NumberField.RingOfIntegers F) A.R) I.val : Ideal A.R) :
      FractionalIdeal A.R⁰ F)
    rw [← FractionalIdeal.extendedHom_coeIdeal_eq_map (K := F) F A.R I.val]
    exact hO.map (FractionalIdeal.extendedHom F A.R)
  letI := ClassGroup.isPrincipal_of_isUnit_coeIdeal (A.extendIdeal I) hunit
  let r := Submodule.IsPrincipal.generator (A.extendIdeal I)
  have hr : Ideal.span {r} = A.extendIdeal I := Ideal.span_singleton_generator _
  have hr0 : r ≠ 0 := by
    intro hz
    exact A.extendIdeal_ne_zero I (by simpa [hz] using hr.symm)
  refine ⟨orbitMk A ⟨r, hr0⟩, ?_⟩
  apply A.exteriorIdealEquiv.injective
  apply Subtype.ext
  simpa [orbitIdeal_mk, principalExterior, A.exteriorIdealEquiv_apply] using hr

 def unitTranslate (A : SArithmeticData F) (h : Nonzero A) (u : A.U) : Nonzero A :=
  ⟨(A.unitEquiv u : A.R) * h.val, mul_ne_zero (Units.ne_zero _) h.property⟩

 theorem translateIdeal (A : SArithmeticData F) (h : Nonzero A) (u : A.U) :
    principalExterior A (unitTranslate A h u) = principalExterior A h := by
  apply A.exteriorIdealEquiv.injective
  apply Subtype.ext
  simp only [principalExterior, Equiv.apply_symm_apply]
  exact Ideal.span_singleton_mul_left_unit (Units.isUnit _) _

 theorem translate_eq_iff (A : SArithmeticData F) (h : Nonzero A) (u v : A.U) :
    orbitMk A (unitTranslate A h u) = orbitMk A (unitTranslate A h v) ↔
      QuotientGroup.mk' A.unitSixthPowers u = QuotientGroup.mk' A.unitSixthPowers v := by
  unfold orbitMk
  rw [Quotient.eq, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, Quotient.eq,
    QuotientGroup.leftRel_apply, MulAction.orbitRel_apply]
  constructor
  · rintro ⟨γ, hγ⟩
    have huv : u = γ.val * v := by
      apply A.unitEquiv.injective
      apply Units.ext
      apply mul_right_cancel₀ h.property
      change (A.unitEquiv u : A.R) * h.val = _
      have hh := (congrArg Subtype.val hγ).symm
      change (A.unitEquiv u : A.R) * h.val = (A.unitEquiv γ.val : A.R) * ((A.unitEquiv v : A.R) * h.val) at hh
      simpa [map_mul, mul_assoc] using hh
    rw [huv]
    simpa [mul_comm, mul_left_comm, mul_assoc] using A.unitSixthPowers.inv_mem γ.property
  · intro huv
    have hγ : u * v⁻¹ ∈ A.unitSixthPowers := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using A.unitSixthPowers.inv_mem huv
    refine ⟨⟨u * v⁻¹, hγ⟩, ?_⟩
    apply Subtype.ext
    change (A.unitEquiv (u * v⁻¹) : A.R) * ((A.unitEquiv v : A.R) * h.val) = _
    simp [map_mul, mul_assoc, unitTranslate]

 theorem sameIdeal_translate (A : SArithmeticData F) (h k : Nonzero A)
    (hk : principalExterior A k = principalExterior A h) :
    ∃ u : A.U, unitTranslate A h u = k := by
  have hspan : Ideal.span {h.val} = Ideal.span {k.val} := by
    have he := congrArg (fun I => (A.exteriorIdealEquiv I).val) hk.symm
    simpa [principalExterior] using he
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  refine ⟨A.unitEquiv.symm u, ?_⟩
  apply Subtype.ext
  simpa [unitTranslate, mul_comm] using hu

 def fiberEquiv (A : SArithmeticData F) (h : Nonzero A) :
    A.UnitQuotient ≃ IdealFiber A (principalExterior A h) := by
  let f : A.UnitQuotient → IdealFiber A (principalExterior A h) :=
    Quotient.lift (fun u => ⟨orbitMk A (unitTranslate A h u), translateIdeal A h u⟩)
      (by
        intro u v huv
        apply Subtype.ext
        exact (translate_eq_iff A h u v).mpr (Quotient.sound huv))
  apply Equiv.ofBijective f
  constructor
  · intro u v
    induction u using Quotient.inductionOn with | h u =>
      induction v using Quotient.inductionOn with | h v =>
        intro he
        exact (translate_eq_iff A h u v).mp (congrArg Subtype.val he)
  · rintro ⟨o, ho⟩
    induction o using Quotient.inductionOn with | h k =>
      obtain ⟨u, hu⟩ := sameIdeal_translate A h k ho
      refine ⟨QuotientGroup.mk' A.unitSixthPowers u, ?_⟩
      apply Subtype.ext
      change orbitMk A (unitTranslate A h u) = orbitMk A k
      rw [hu]

theorem idealFiber_equiv_unitQuotient (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) (I : A.Exterior) :
    Nonempty (IdealFiber A I ≃ A.UnitQuotient) := by
  obtain ⟨o, ho⟩ := orbitIdeal_surjective A hCl I
  induction o using Quotient.inductionOn with | h h =>
    subst I
    exact ⟨(fiberEquiv A h).symm⟩

theorem idealFiber_finite (A : SArithmeticData F) (I : A.Exterior) :
    Finite (IdealFiber A I) := by
  letI := unitQuotient_finite A
  by_cases he : Nonempty (IdealFiber A I)
  · obtain ⟨o, ho⟩ := he.some
    induction o using Quotient.inductionOn with | h h =>
      subst I
      exact Finite.of_equiv A.UnitQuotient (fiberEquiv A h)
  · letI : IsEmpty (IdealFiber A I) := not_nonempty_iff.mp he
    infer_instance

theorem idealFiber_card (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) (I : A.Exterior) :
    Nat.card (IdealFiber A I) = Nat.card A.UnitQuotient := by
  exact Nat.card_congr (idealFiber_equiv_unitQuotient A hCl I).some

theorem indices_countable (A : SArithmeticData F) :
    Countable (Nonzero A) ∧ Countable A.U ∧ Countable (Gamma A) ∧
      Countable A.UnitQuotient ∧ Countable (Orbit A) ∧ Countable A.Exterior ∧
      Countable (Orbit A × Gamma A) ∧ ∀ I : A.Exterior, Countable (IdealFiber A I) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable A.R := inferInstance
  letI : Countable (NonzeroIdeal F) := by
    apply Set.countable_univ_iff.mp
    have hc := Set.countable_iUnion (fun n : ℕ => (normBoundedIdeals_finite F n).countable)
    apply hc.mono
    intro I _
    exact Set.mem_iUnion.mpr ⟨Ideal.absNorm I.val, show idealNorm I.val ≤ (Ideal.absNorm I.val : ℝ) from le_rfl⟩
  letI : Countable A.Exterior := by
    let e : A.Exterior → NonzeroIdeal F := fun I => ⟨I.val, I.property.1⟩
    have he : Function.Injective e := by
      intro I J h
      apply Subtype.ext
      exact congrArg (fun x : NonzeroIdeal F => x.val) h
    exact @Function.Injective.countable A.Exterior (NonzeroIdeal F) inferInstance e he
  letI : Countable Fˣ := Units.val_injective.countable
  letI : Countable A.U := inferInstance
  letI : Countable (Nonzero A) := inferInstance
  letI : Countable (Gamma A) := inferInstance
  letI : Countable A.UnitQuotient := (unitQuotient_finite A).to_countable
  letI : Countable (Orbit A) := inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun _ => inferInstance⟩

def IsRepresentativeSection (A : SArithmeticData F) (ρ : Orbit A → Nonzero A) : Prop :=
  Function.RightInverse ρ (orbitMk A)

def sectionMultiply (A : SArithmeticData F) (ρ : Orbit A → Nonzero A)
    (p : Orbit A × Gamma A) : Nonzero A :=
  p.2 • ρ p.1

theorem gamma_action_free (A : SArithmeticData F) (h : Nonzero A)
    (γ δ : Gamma A) (heq : γ • h = δ • h) : γ = δ := by
  apply Subtype.ext
  apply A.unitEquiv.injective
  apply Units.ext
  exact mul_right_cancel₀ h.property (congrArg Subtype.val heq)

theorem sectionMultiply_bijective (A : SArithmeticData F) (ρ : Orbit A → Nonzero A)
    (hρ : IsRepresentativeSection A ρ) : Function.Bijective (sectionMultiply A ρ) := by
  constructor
  · rintro ⟨o, γ⟩ ⟨p, δ⟩ heq
    have hop : o = p := by
      have hγ : orbitMk A (γ • ρ o) = orbitMk A (ρ o) :=
        Quotient.sound (MulAction.orbitRel_apply.mpr ⟨γ, rfl⟩)
      have hδ : orbitMk A (δ • ρ p) = orbitMk A (ρ p) :=
        Quotient.sound (MulAction.orbitRel_apply.mpr ⟨δ, rfl⟩)
      rw [hρ o] at hγ
      rw [hρ p] at hδ
      exact hγ.symm.trans ((congrArg (orbitMk A) heq).trans hδ)
    subst p
    exact Prod.ext rfl (gamma_action_free A (ρ o) γ δ heq)
  · intro h
    have hh : orbitMk A h = orbitMk A (ρ (orbitMk A h)) := (hρ _).symm
    obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hh)
    exact ⟨(orbitMk A h, γ), hγ⟩

def normPowerSum (A : SArithmeticData F) (σ : ℝ) : ℝ :=
  ∑' o : Orbit A, (orbitNorm A o) ^ (-σ)

private theorem exterior_summable (A : SArithmeticData F) (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun I : A.Exterior => A.exteriorNorm I ^ (-σ)) := by
  let e : A.Exterior → NonzeroIdeal F := fun I => ⟨I.val, I.property.1⟩
  have he : Function.Injective e := by
    intro I J h
    apply Subtype.ext
    exact congrArg (fun x : NonzeroIdeal F => x.val) h
  have hs := (ideal_norm_rpow_summable F σ hσ).comp_injective he
  exact hs

private theorem fiber_card_le (A : SArithmeticData F) (I : A.Exterior) :
    Nat.card (IdealFiber A I) ≤ Nat.card A.UnitQuotient := by
  by_cases he : Nonempty (IdealFiber A I)
  · obtain ⟨o, ho⟩ := he.some
    induction o using Quotient.inductionOn with | h h =>
      subst I
      exact (Nat.card_congr (fiberEquiv A h)).ge
  · letI : IsEmpty (IdealFiber A I) := not_nonempty_iff.mp he
    simp

private theorem fiberSum (A : SArithmeticData F) (σ : ℝ) (I : A.Exterior) :
    (∑' o : IdealFiber A I, orbitNorm A o.val ^ (-σ)) =
      (Nat.card (IdealFiber A I) : ℝ) * A.exteriorNorm I ^ (-σ) := by
  letI := idealFiber_finite A I
  letI := Fintype.ofFinite (IdealFiber A I)
  have he (o : IdealFiber A I) : orbitNorm A o.val = A.exteriorNorm I := by
    unfold orbitNorm
    rw [o.property]
  simp_rw [he]
  rw [tsum_fintype]
  simp [Nat.card_eq_fintype_card, nsmul_eq_mul]

theorem orbit_norm_rpow_summable (A : SArithmeticData F) (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun o : Orbit A => (orbitNorm A o) ^ (-σ)) := by
  let f : (Σ I : A.Exterior, IdealFiber A I) → ℝ :=
    fun p => orbitNorm A p.2.val ^ (-σ)
  have hf : Summable f := by
    apply (summable_sigma_of_nonneg (fun p => Real.rpow_nonneg (orbitNorm_pos A _).le _)).mpr
    constructor
    · intro I
      letI := idealFiber_finite A I
      exact summable_of_hasFiniteSupport (Set.toFinite _)
    · simp only [f, fiberSum]
      apply Summable.of_nonneg_of_le (f := fun I : A.Exterior =>
        (Nat.card A.UnitQuotient : ℝ) * A.exteriorNorm I ^ (-σ))
        (fun I => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (A.exteriorNorm_pos I).le _))
        (fun I => mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_card_le A I)
          (Real.rpow_nonneg (A.exteriorNorm_pos I).le _))
      exact (exterior_summable A σ hσ).mul_left (Nat.card A.UnitQuotient : ℝ)
  exact (Equiv.sigmaFiberEquiv (orbitIdeal A)).summable_iff.mp hf

end DedekindZetaZeroFree.ProbeOrbitNormSum

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.PrimeNormSummability
section







namespace DedekindZetaZeroFree

open NumberField IsDedekindDomain

theorem summable_exterior_prime_norm_rpow
    (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (a : ℝ) (ha : 1 < a) :
    Summable (fun p : {p : HeightOneSpectrum (RingOfIntegers F) // p ∉ S} =>
      (Ideal.absNorm p.val.asIdeal : ℝ) ^ (-a)) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let K : Type := Shrink.{0} F
  let e : F ≃+* K := (Shrink.ringEquiv.{0} F).symm
  letI : NumberField K := NumberField.of_ringEquiv F K e
  let eO : RingOfIntegers F ≃+* RingOfIntegers K := RingOfIntegers.mapRingEquiv e
  let f : {p : HeightOneSpectrum (RingOfIntegers F) // p ∉ S} →
      NonzeroIdeal K := fun p =>
    ⟨Ideal.map eO.toRingHom p.val.asIdeal,
      (Ideal.map_eq_bot_iff_of_injective eO.injective).not.mpr p.val.ne_bot⟩
  have hmap : Function.Injective (Ideal.map eO.toRingHom) := by
    intro I J h
    apply (Ideal.comap_injective_of_surjective eO.symm eO.symm.surjective)
    rw [← Ideal.map_comap_of_equiv eO, ← Ideal.map_comap_of_equiv eO]
    simpa only [← RingEquiv.toRingHom_eq_coe] using h
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply HeightOneSpectrum.asIdeal_injective
    exact hmap (congrArg Subtype.val h)
  have hn (p : {p : HeightOneSpectrum (RingOfIntegers F) // p ∉ S}) :
      Ideal.absNorm (f p).val = Ideal.absNorm p.val.asIdeal := by
    simp only [Ideal.absNorm_apply, Submodule.cardQuot]
    exact (Nat.card_congr (Ideal.quotientEquiv p.val.asIdeal (f p).val eO rfl).toEquiv).symm
  have h := (ideal_norm_rpow_summable K a ha).comp_injective hf
  convert h using 1
  funext p
  simp only [Function.comp_def, idealNorm, hn]
  rfl

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.SIntegerTraceSummation
section









noncomputable section
open scoped Classical SchwartzMap
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.ProbeFourierPoissonFoundation

variable (F : Type) [Field F] [NumberField F]

local instance completionMeasurable (v : HeightOneSpectrum (RingOfIntegers F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance completionBorel (v : HeightOneSpectrum (RingOfIntegers F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

abbrev finiteCharacter (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :=
  fun v : S => localFiniteCharacter F v.val

abbrev finiteHaar (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :=
  fun v : S => localNormalizedHaar F v.val

abbrev productHaar (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :=
  PoissonS.productMeasure F S (finiteHaar F S)

abbrev phase (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :=
  PoissonS.tracePhase F S (finiteCharacter F S)

abbrev fourier (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :=
  PoissonS.fourierIntegral F S (finiteCharacter F S) (finiteHaar F S)

private theorem norm_le_one_iff (v : HeightOneSpectrum (RingOfIntegers F))
    (x : v.adicCompletion F) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := by
  rw [FinitePlace.norm_def]
  change (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v) (Valued.v x) : ℝ) ≤ 1 ↔ _
  rw [← NNReal.coe_one, NNReal.coe_le_coe]
  apply WithZeroMulInt.toNNReal_le_one_iff
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

private theorem localNormalization_finiteHaar
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :
    PoissonS.LocalNormalization F S (finiteHaar F S) := by
  intro v
  have hset : {x : v.val.adicCompletion F | ‖x‖ ≤ 1} =
      (v.val.adicCompletionIntegers F : Set (v.val.adicCompletion F)) := by
    ext x
    rw [Set.mem_setOf_eq, norm_le_one_iff F v.val x]
    exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers (K := F)
      (v := v.val)).symm
  rw [hset, localNormalizedHaar_integerRing]
  congr 1
  rw [PoissonS.integerVolume,
    FiniteOscillatoryStabilization.globalDifferentExponent_eq_localDifferentExponent F v.val,
    zpow_natCast, localHalfDifferentFactor_eq_inv_sqrt F v.val, localDifferentNorm,
    Nat.cast_pow, one_div]

private theorem productHaar_isAddHaarMeasure
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :
    (productHaar F S).IsAddHaarMeasure := by
  haveI : (PoissonArch.traceMeasure F).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul volume
      (ne_of_gt (ENNReal.ofReal_pos.mpr (PoissonArch.haarScalar_pos F))) ENNReal.ofReal_ne_top
  haveI : SigmaFinite (PoissonArch.traceMeasure F) := inferInstance
  haveI : SigmaFinite (Measure.pi (finiteHaar F S)) := inferInstance
  unfold productHaar PoissonS.productMeasure
  exact Measure.prod.instIsAddHaarMeasure _ _

theorem phase_eq_traceCharacter
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (x y : PoissonS.Space F S) :
    phase F S x y =
      (sLocalTraceCharacter F S
        ((PoissonS.localProductToSpace F S).symm x *
          (PoissonS.localProductToSpace F S).symm y) : ℂ) := by
  have harch (u v : InfiniteAdeleRing F) :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (PoissonArch.tracePairing F (PoissonArch.infiniteAdeleToSpace F u)
          (PoissonArch.infiniteAdeleToSpace F v) : ℂ)) =
        ∏ w : InfinitePlace F, (archTraceCharacter w (u w * v w) : ℂ) := by
    have htrace : PoissonArch.tracePairing F (PoissonArch.infiniteAdeleToSpace F u)
        (PoissonArch.infiniteAdeleToSpace F v) =
        ∑ w : InfinitePlace F, archTrace w (u w * v w) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun w : InfinitePlace F => w.IsReal)]
      unfold PoissonArch.tracePairing
      rw [PoissonArch.infiniteAdeleToSpace_coordinates,
        PoissonArch.infiniteAdeleToSpace_coordinates]
      dsimp only
      congr 1
      · apply Finset.sum_congr rfl
        intro w hw
        rw [archTrace_of_isReal w.val w.property, map_mul]
        rfl
      · rw [Finset.mul_sum]
        apply Fintype.sum_equiv
          (Equiv.subtypeEquivRight fun w : InfinitePlace F =>
            InfinitePlace.not_isReal_iff_isComplex).symm
        intro w
        change 2 * _ = archTrace w.val (u w.val * v w.val)
        rw [archTrace_of_isComplex w.val w.property, map_mul]
        rfl
    rw [htrace, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro w hw
    change _ = (Circle.exp (2 * Real.pi * archTrace w (u w * v w)) : ℂ)
    rw [Circle.coe_exp]
    push_cast
    ring_nf
  let u := (PoissonS.localProductToSpace F S).symm x
  let v := (PoissonS.localProductToSpace F S).symm y
  have hx : PoissonArch.infiniteAdeleToSpace F u.1 = x.1 :=
    congrArg Prod.fst ((PoissonS.localProductToSpace F S).apply_symm_apply x)
  have hy : PoissonArch.infiniteAdeleToSpace F v.1 = y.1 :=
    congrArg Prod.fst ((PoissonS.localProductToSpace F S).apply_symm_apply y)
  have hx2 : u.2 = x.2 := rfl
  have hy2 : v.2 = y.2 := rfl
  rw [sLocalTraceCharacter_apply]
  simp only [Circle.coe_mul, map_prod, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  unfold phase PoissonS.tracePhase
  rw [← hx, ← hy, harch]
  change _ = Circle.coeHom (∏ w : InfinitePlace F, archTraceCharacter w (u.1 w * v.1 w)) *
    Circle.coeHom (∏ w : S, localFiniteCharacter F w.val (u.2 w * v.2 w))
  rw [map_prod, map_prod]
  rfl

theorem productHaar_normalization
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :
    (productHaar F S).IsAddHaarMeasure ∧
    PoissonS.LocalNormalization F S (finiteHaar F S) ∧
    (∀ (f : PoissonS.Space F S → ℂ) (y : PoissonS.Space F S),
      fourier F S f y =
        ∫ x, f x * (sLocalTraceCharacter F S
          (-((PoissonS.localProductToSpace F S).symm x *
            (PoissonS.localProductToSpace F S).symm y)) : ℂ) ∂productHaar F S) := by
  refine ⟨productHaar_isAddHaarMeasure F S, localNormalization_finiteHaar F S, ?_⟩
  intro f y
  unfold fourier PoissonS.fourierIntegral
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← neg_mul, ← map_neg (PoissonS.localProductToSpace F S).symm,
    ← phase_eq_traceCharacter F S (-x) y]
  unfold phase PoissonS.tracePhase
  simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply,
    PoissonArch.tracePairing_eq_inner, inner_neg_left, Complex.ofReal_neg]
  rw [← mul_assoc]
  congr 2
  congr 1
  ring

end DedekindZetaZeroFree.ProbeFourierPoissonFoundation

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.PrincipalDivisibilityByValuation
section






open scoped NumberField Classical WithZero
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.LocalFiniteSumCompatibility
open LocalFiniteSums
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

theorem globalDenominator_mem_iff (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (x : A.R) :
    x ∈ Ideal.span {generator C p ^ n} ↔
      p.val.valuation F (x : F) ≤ WithZero.exp (-(n : ℤ)) := by
  have hg : (generator C p : F) ≠ 0 := fun h =>
    (generator_generates C p).1 (Subtype.ext h)
  have hv (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
      v.valuation F (generator C p : F) =
        WithZero.exp (-(if v = p.val then 1 else 0 : ℕ) : ℤ) := by
    have h := SIntegerLocalization.generator_valuation A.Sf (primeIdeal p).val
      (primeIdeal p).property.1 (generator C p) (generator_generates C p).1
      (generator_generates C p).2 v hv
    have hf : UniqueFactorizationMonoid.normalizedFactors p.val.asIdeal = {p.val.asIdeal} := by
      simpa using p.val.irreducible.normalizedFactors_pow 1
    simpa [idealPrimeExponent, primeIdeal, hf, Multiset.count_singleton,
      HeightOneSpectrum.ext_iff] using h
  have hp : p.val ∉ A.Sf := by
    intro hp
    have h := (A.exterior_iff ⟨p.val.asIdeal, p.val.ne_bot⟩).mp p.property p.val hp
    rw [sup_idem] at h
    exact p.val.isPrime.ne_top h
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
    have he := congrArg (fun z : A.R => (z : F)) hy
    change (x : F) = (generator C p : F) ^ n * (y : F) at he
    rw [he, map_mul, map_pow, hv p.val hp]
    simp only [if_pos rfl, Nat.cast_one, ← WithZero.exp_nsmul, neg_one_mul]
    exact (mul_le_mul_of_nonneg_left (y.property p.val hp) zero_le).trans (by simp)
  · intro hx
    let y : A.R := ⟨(x : F) / (generator C p : F) ^ n, by
      intro v hvS
      rw [map_div₀, map_pow, hv v hvS]
      by_cases h : v = p.val
      · subst v
        simp only [↓reduceIte, Nat.cast_one, ← WithZero.exp_nsmul, nsmul_eq_mul,
          mul_neg, mul_one]
        exact (div_le_one₀ WithZero.exp_pos).mpr hx
      · simpa [h] using x.property v hvS⟩
    apply Ideal.mem_span_singleton.mpr
    refine ⟨y, ?_⟩
    apply Subtype.ext
    change (x : F) = (generator C p : F) ^ n * ((x : F) / (generator C p : F) ^ n)
    field_simp
end DedekindZetaZeroFree.LocalFiniteSumCompatibility

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.Approximation.IntegralCompletion
section






open scoped NumberField Classical Valued WithZero
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.LocalFiniteSumCompatibility
variable {F : Type} [Field F] [NumberField F]

private theorem valuation_algebraMap (p : HeightOneSpectrum (𝓞 F)) (b : F) :
    Valued.v (algebraMap F (p.adicCompletion F) b) = p.valuation F b := by
  rw [HeightOneSpectrum.algebraMap_adicCompletion]
  simp only [Function.comp_apply, Algebra.algebraMap_self]
  exact p.valuedAdicCompletion_eq_valuation' b

theorem completion_integer_approximation (p : HeightOneSpectrum (𝓞 F))
    (z : p.adicCompletionIntegers F) (n : ℕ) :
    ∃ a : 𝓞 F, Valued.v (algebraMap F (p.adicCompletion F) (a : F) - z) ≤
      WithZero.exp (-(n : ℤ)) := by
  obtain ⟨π, hπ⟩ := p.valuation_exists_uniformizer F
  let r : p.adicCompletion F := algebraMap F _ π ^ n
  have hr : Valued.v r = WithZero.exp (-(n : ℤ)) := by
    change Valued.v (algebraMap F (p.adicCompletion F) π ^ n) = _
    rw [map_pow, valuation_algebraMap, hπ]
    simp [← WithZero.exp_nsmul, nsmul_eq_mul]
  have hrz : r ≠ 0 := by
    intro h
    have h' := hr
    rw [h, map_zero] at h'
    exact WithZero.exp_ne_zero h'.symm
  have hbound : WithZero.exp (-(n : ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  let U : Set (p.adicCompletion F) :=
    {y | (y - (z : p.adicCompletion F)) / r ∈
      (Valued.v : Valuation (p.adicCompletion F) (WithZero (Multiplicative ℤ))).valuationSubring}
  have hU : IsOpen U :=
    (Valued.isOpen_valuationSubring (p.adicCompletion F)).preimage
      ((continuous_id.sub continuous_const).div_const r)
  obtain ⟨b, hb⟩ := (p.denseRange_algebraMap F).exists_mem_open hU
    ⟨z, by simp [U]⟩
  have hbz : Valued.v (algebraMap F (p.adicCompletion F) b - z) ≤ WithZero.exp (-(n : ℤ)) := by
    change Valued.v ((algebraMap F (p.adicCompletion F) b - z) / r) ≤ 1 at hb
    rw [map_div₀, hr] at hb
    exact (div_le_one₀ WithZero.exp_pos).mp hb
  have hbint : p.valuation F b ≤ 1 := by
    rw [← valuation_algebraMap p b]
    have he : algebraMap F (p.adicCompletion F) b =
        (algebraMap F (p.adicCompletion F) b - z) + z := by simp
    rw [he]
    exact (ValuationClass.map_add_le_max _ _ _).trans
      (max_le (hbz.trans hbound) z.property)
  obtain ⟨a, ha⟩ := p.exists_valuation_sub_lt_of_integer hbint
    (Units.mk0 (WithZero.exp (-(n : ℤ))) WithZero.exp_ne_zero)
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap F (p.adicCompletion F) (a : F) -
      algebraMap F (p.adicCompletion F) b) ≤ WithZero.exp (-(n : ℤ)) := by
    rw [← map_sub, valuation_algebraMap]
    exact ha.le
  have he : algebraMap F (p.adicCompletion F) (a : F) - z =
      (algebraMap F (p.adicCompletion F) (a : F) - algebraMap F (p.adicCompletion F) b) +
      (algebraMap F (p.adicCompletion F) b - z) := by ring
  rw [he]
  exact (ValuationClass.map_add_le_max _ _ _).trans (max_le ha' hbz)
end DedekindZetaZeroFree.LocalFiniteSumCompatibility

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.ResiduePhases.PhaseDifference
section






noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.CRTRawLocalPhaseAlgebra
open LocalFiniteSums
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

theorem uniformizer_ne_zero (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) : uniformizer C p ≠ 0 := by
  change algebraMap F (LocalField p) (generator C p : F) ≠ 0
  apply (map_ne_zero (algebraMap F (LocalField p))).2
  exact_mod_cast (generator_generates C p).1

theorem phase_difference {K : Type*} [Field K]
    (π S U H d d' v v' r q b : K) (t k J : ℕ)
    (hπ : π ≠ 0) (hS : S ≠ 0) (hU : U ≠ 0)
    (hd : d - d' = π ^ k * r) (hv : v - v' = π ^ t * q)
    (hc : H * π ^ J - U * π ^ t * d = π ^ k * b) :
    ((H * π ^ J - U * π ^ t * d) * v) / (S * U * π ^ (k + t)) -
      ((H * π ^ J - U * π ^ t * d') * v') / (S * U * π ^ (k + t)) =
      (S⁻¹ * U⁻¹) * b * q - S⁻¹ * r * v' := by
  have hd' : d' = d - π ^ k * r := by linear_combination -hd
  have hv' : v = v' + π ^ t * q := by linear_combination hv
  rw [hd', hv', pow_add]
  field_simp [hπ, hS, hU]
  linear_combination π ^ t * q * hc

end DedekindZetaZeroFree.CRTRawLocalPhaseAlgebra

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.TraceCharacters.SIntegerConductor
section






noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.CompatiblePrimeRawLocal
open LocalFiniteSums
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private theorem exterior_notMem (p : ExteriorPrime A) : p.val ∉ A.Sf := by
  intro hp
  have h := (A.exterior_iff ⟨p.val.asIdeal, p.val.ne_bot⟩).mp p.property p.val hp
  rw [sup_idem] at h
  exact p.val.isPrime.ne_top h

theorem sInteger_local_integral_source (p : ExteriorPrime A) (x : A.R) :
    algebraMap F (LocalField p) (x : F) ∈ p.val.adicCompletionIntegers F := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers,
    HeightOneSpectrum.algebraMap_adicCompletion]
  simp only [Function.comp_apply, Algebra.algebraMap_self]
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact Set.integer_valuation_le_one _ _ x (exterior_notMem p)

theorem negativeTrace_integer_source (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (x : LocalIntegers p) :
    negativeTrace p (x : LocalField p) = 1 := by
  have hx := (hS p.val (exterior_notMem p) (x : LocalField p)).2 x.property
  have htrace : ResidueTrace.localTraceCharacter p.val (x : LocalField p) = 1 := by
    simpa using hx (1 : LocalIntegers p)
  simp only [negativeTrace, AddChar.neg_apply', htrace, inv_one]

end DedekindZetaZeroFree.CompatiblePrimeRawLocal

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.ResiduePhases.Definitions
section







open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section
namespace DedekindZetaZeroFree.CRTRawLocalModel
open LocalFiniteSums
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

def Congruent (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (x y : LocalField p) : Prop :=
  ∃ r : LocalIntegers p, x - y = uniformizer C p ^ n * (r : LocalField p)

def canonicalLocalRepresentative (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (x : Residue C p n) : LocalField p :=
  algebraMap F (LocalField p) ((lifts C p n).val x : F)

def numeratorCongruence (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t k J : ℕ) (a h : (LocalIntegers p)ˣ)
    (d : LocalField p) : Prop :=
  Congruent C p k ((h.val : LocalField p) * uniformizer C p ^ J)
    ((a.val : LocalField p) * uniformizer C p ^ t * d)

def rawPhase (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t k J : ℕ) (s a h : (LocalIntegers p)ˣ)
    (d v : LocalField p) : ℂ :=
  (negativeTrace p
    ((((h.val : LocalField p) * uniformizer C p ^ J -
      (a.val : LocalField p) * uniformizer C p ^ t * d) * v) /
      ((s.val : LocalField p) * (a.val : LocalField p) *
        uniformizer C p ^ (k + t))) : ℂ)

end DedekindZetaZeroFree.CRTRawLocalModel

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.Residues.GlobalCongruence
section






noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.CompatiblePrimeRawLocal.CongruenceBridgeRace
open LocalFiniteSums CRTRawLocalModel
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

theorem completion_divisibility_iff (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (k : ℕ) (x : A.R) :
    (∃ r : LocalIntegers p,
      algebraMap F (LocalField p) (x : F) = uniformizer C p ^ k * (r : LocalField p)) ↔
    ∃ z : A.R, x = generator C p ^ k * z := by
  let i := A.exteriorIntegerMap (primeIdeal p) p.val rfl
  let e := A.exteriorLocalResidueEquiv (primeIdeal p) p.val rfl
  let res := IsLocalRing.residue (LocalIntegers p)
  have hres (y : A.R) : res (i y) = 0 ↔ y ∈ Ideal.span {generator C p} := by
    rw [(generator_generates C p).2]
    have he := A.exteriorLocalResidueEquiv_apply (primeIdeal p) p.val rfl y
    change e (Ideal.Quotient.mk _ y) = res (i y) at he
    rw [← he, ← map_zero e, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hπ : res (i (generator C p)) = 0 :=
    (hres _).2 (Ideal.subset_span (Set.mem_singleton _))
  have core (n : ℕ) (y : A.R) :
      (∃ r : LocalIntegers p, i y = i (generator C p) ^ n * r) ↔
      ∃ z : A.R, y = generator C p ^ n * z := by
    induction n generalizing y with
    | zero =>
      simp only [pow_zero, one_mul]
      exact ⟨fun _ => ⟨y, rfl⟩, fun _ => ⟨i y, rfl⟩⟩
    | succ n ih =>
      constructor
      · rintro ⟨r, hr⟩
        have hy : res (i y) = 0 := by
          rw [hr, map_mul, map_pow, hπ, zero_pow (Nat.succ_ne_zero n), zero_mul]
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp ((hres y).1 hy)
        have hz' : i z = i (generator C p) ^ n * r := by
          have hiπ : i (generator C p) ≠ 0 := by
            intro hh
            have hh' := congrArg (fun u : LocalIntegers p => (u : LocalField p)) hh
            have hg : (generator C p : F) = 0 := by
              apply (algebraMap F (LocalField p)).injective
              simpa [i, SArithmeticData.exteriorIntegerMap] using hh'
            exact (generator_generates C p).1 (Subtype.ext hg)
          apply mul_left_cancel₀ hiπ
          calc
            i (generator C p) * i z = i y := by rw [← map_mul, mul_comm, hz]
            _ = i (generator C p) * (i (generator C p) ^ n * r) := by
              rw [hr, pow_succ']; ring
        obtain ⟨w, hw⟩ := (ih z).1 ⟨r, hz'⟩
        refine ⟨w, ?_⟩
        rw [← hz, hw, pow_succ']
        ring
      · rintro ⟨z, rfl⟩
        exact ⟨i z, by rw [map_mul, map_pow]⟩
  convert core k x using 1
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, Subtype.ext hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, congrArg (fun u : LocalIntegers p => (u : LocalField p)) hr⟩

theorem congruent_iff_residue (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (k : ℕ) (x y : A.R) :
    Congruent C p k (algebraMap F (LocalField p) (x : F))
      (algebraMap F (LocalField p) (y : F)) ↔
    residueMap C p k x = residueMap C p k y := by
  have hh := completion_divisibility_iff C p k (x - y)
  rw [show (algebraMap F (LocalField p)) ((x - y : A.R) : F) =
      algebraMap F (LocalField p) (x : F) - algebraMap F (LocalField p) (y : F) by
        simp] at hh
  rw [CRTRawLocalModel.Congruent, hh]
  change _ ↔ Ideal.Quotient.mk _ x = Ideal.Quotient.mk _ y
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [hz, mul_comm]⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [← hz, mul_comm]⟩

end DedekindZetaZeroFree.CompatiblePrimeRawLocal.CongruenceBridgeRace

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.ResiduePhases.RepresentativeIndependence
section






open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section
namespace DedekindZetaZeroFree.CRTRawLocalModel
open LocalFiniteSums
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

theorem congruent_symm (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) {x y : LocalField p}
    (h : Congruent C p n x y) : Congruent C p n y x := by
  obtain ⟨r, hr⟩ := h
  refine ⟨-r, ?_⟩
  change y - x = uniformizer C p ^ n * -(r : LocalField p)
  linear_combination -hr

theorem congruent_trans (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) {x y z : LocalField p}
    (h : Congruent C p n x y) (h' : Congruent C p n y z) :
    Congruent C p n x z := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨q, hq⟩ := h'
  refine ⟨r + q, ?_⟩
  change x - z = uniformizer C p ^ n * ((r : LocalField p) + q)
  linear_combination hr + hq

theorem numeratorCongruence_independent (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t k J : ℕ) (a h : (LocalIntegers p)ˣ)
    {d d' : LocalField p} (hd : Congruent C p k d d') :
    numeratorCongruence C p t k J a h d ↔
      numeratorCongruence C p t k J a h d' := by
  obtain ⟨r, hr⟩ := hd
  let π : LocalIntegers p := ⟨uniformizer C p, CompatiblePrimeRawLocal.sInteger_local_integral_source p (generator C p)⟩
  have hh : Congruent C p k ((a.val : LocalField p) * uniformizer C p ^ t * d)
      ((a.val : LocalField p) * uniformizer C p ^ t * d') := by
    refine ⟨a.val * π ^ t * r, ?_⟩
    change _ = uniformizer C p ^ k * ((a.val : LocalField p) * uniformizer C p ^ t * r)
    linear_combination (a.val : LocalField p) * uniformizer C p ^ t * hr
  exact ⟨fun hc => congruent_trans C p k hc hh,
    fun hc => congruent_trans C p k hc (congruent_symm C p k hh)⟩

theorem rawPhase_representatives_independent
    (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (t k J : ℕ) (s a h : (LocalIntegers p)ˣ)
    (d d' v v' : LocalIntegers p)
    (hd : Congruent C p k (d : LocalField p) (d' : LocalField p))
    (hv : Congruent C p t (v : LocalField p) (v' : LocalField p))
    (hc : numeratorCongruence C p t k J a h (d : LocalField p)) :
    rawPhase C p t k J s a h (d : LocalField p) (v : LocalField p) =
      rawPhase C p t k J s a h (d' : LocalField p) (v' : LocalField p) := by
  obtain ⟨r, hr⟩ := hd
  obtain ⟨q, hq⟩ := hv
  obtain ⟨b, hb⟩ := hc
  let z : LocalIntegers p := (↑s⁻¹ * ↑a⁻¹) * b * q - ↑s⁻¹ * r * v'
  have hs : (s.val : LocalField p) ≠ 0 := by
    exact (s.isUnit.map (LocalIntegers p).subtype).ne_zero
  have ha : (a.val : LocalField p) ≠ 0 := by
    exact (a.isUnit.map (LocalIntegers p).subtype).ne_zero
  have hz := CRTRawLocalPhaseAlgebra.phase_difference
    (uniformizer C p) (s.val : LocalField p) (a.val : LocalField p)
    (h.val : LocalField p) (d : LocalField p) (d' : LocalField p)
    (v : LocalField p) (v' : LocalField p) (r : LocalField p)
    (q : LocalField p) (b : LocalField p) t k J
    (CRTRawLocalPhaseAlgebra.uniformizer_ne_zero C p) hs ha hr hq hb
  have hsi : ((↑s⁻¹ : LocalIntegers p) : LocalField p) = (s.val : LocalField p)⁻¹ := by
    exact (map_units_inv (LocalIntegers p).subtype s)
  have hai : ((↑a⁻¹ : LocalIntegers p) : LocalField p) = (a.val : LocalField p)⁻¹ := by
    exact map_units_inv (LocalIntegers p).subtype a
  have hz' : negativeTrace p
      (((h.val : LocalField p) * uniformizer C p ^ J -
        (a.val : LocalField p) * uniformizer C p ^ t * d) * v /
        ((s.val : LocalField p) * (a.val : LocalField p) * uniformizer C p ^ (k + t)) -
       ((h.val : LocalField p) * uniformizer C p ^ J -
        (a.val : LocalField p) * uniformizer C p ^ t * d') * v' /
        ((s.val : LocalField p) * (a.val : LocalField p) * uniformizer C p ^ (k + t))) = 1 := by
    rw [hz]
    convert CompatiblePrimeRawLocal.negativeTrace_integer_source C p z using 1
    change negativeTrace p _ = negativeTrace p
      ((LocalIntegers p).subtype (↑s⁻¹ * ↑a⁻¹ * b * q - ↑s⁻¹ * r * v'))
    simp only [map_sub, map_mul, ValuationSubring.coe_subtype, hsi, hai]
  rw [AddChar.map_sub_eq_div, div_eq_one] at hz'
  exact congrArg (fun x : Circle => (x : ℂ)) hz'

end DedekindZetaZeroFree.CRTRawLocalModel

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.ValuationRings.PrincipalIdeals
section






open scoped NumberField Classical Valued
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.LocalFiniteSumCompatibility

theorem valuationInteger_mem_span_iff {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    (r x : v.valuationSubring) (hr : (r : K) ≠ 0) :
    x ∈ Ideal.span {r} ↔ v (x : K) ≤ v (r : K) := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
    have he := congrArg (fun z : v.valuationSubring => (z : K)) hy
    change (x : K) = (r : K) * (y : K) at he
    rw [he, map_mul]
    exact (mul_le_mul_of_nonneg_left y.property zero_le).trans (by simp)
  · intro hx
    let y : v.valuationSubring := ⟨(x : K) / (r : K), by
      change v ((x : K) / (r : K)) ≤ 1
      rw [map_div₀]
      exact (div_le_one₀ ((v.pos_iff).mpr hr)).mpr hx⟩
    apply Ideal.mem_span_singleton.mpr
    refine ⟨y, ?_⟩
    apply Subtype.ext
    change (x : K) = (r : K) * ((x : K) / (r : K))
    field_simp
end DedekindZetaZeroFree.LocalFiniteSumCompatibility

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.Residues.GlobalQuotientEquivalence
section








open scoped NumberField Classical Valued
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.LocalFiniteSumCompatibility
open LocalFiniteSums
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

theorem integerMap_mem (p : ExteriorPrime A) (x : A.R) :
    algebraMap F (LocalField p) (x : F) ∈ p.val.adicCompletionIntegers F := by
  have hp : p.val ∉ A.Sf := by
    intro hp
    have h := (A.exterior_iff ⟨p.val.asIdeal, p.val.ne_bot⟩).mp p.property p.val hp
    rw [sup_idem] at h
    exact p.val.isPrime.ne_top h
  rw [HeightOneSpectrum.mem_adicCompletionIntegers,
    HeightOneSpectrum.algebraMap_adicCompletion]
  simp only [Function.comp_apply, Algebra.algebraMap_self]
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact Set.integer_valuation_le_one _ _ x hp

def integerMap (p : ExteriorPrime A) : A.R →+* LocalIntegers p where
  toFun x := ⟨algebraMap F (LocalField p) (x : F), integerMap_mem p x⟩
  map_one' := by apply Subtype.ext; simp
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp
  map_mul' x y := by apply Subtype.ext; simp

def localUniformizer (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) : LocalIntegers p := integerMap p (generator C p)

abbrev LocalResidue (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) :=
  FiniteTransform.Residue (p.val.adicCompletionIntegers F).toSubring (localUniformizer C p ^ n)

theorem denominator_le_comap (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) :
    Ideal.span {generator C p ^ n} ≤
      (Ideal.span {localUniformizer C p ^ n}).comap (integerMap p) := by
  apply Ideal.span_le.mpr
  rintro x (rfl : x = generator C p ^ n)
  change integerMap p (generator C p ^ n) ∈ Ideal.span {localUniformizer C p ^ n}
  rw [map_pow]
  exact Ideal.subset_span (Set.mem_singleton _)

def quotientMap (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) : Residue C p n →+* LocalResidue C p n :=
  Ideal.quotientMap (Ideal.span {localUniformizer C p ^ n}) (integerMap p)
    (denominator_le_comap C p n)

theorem uniformizer_valuation (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) :
    (Valued.v : Valuation (LocalField p) (WithZero (Multiplicative ℤ)))
      (uniformizer C p) = WithZero.exp (-1 : ℤ) := by
  have hp : p.val ∉ A.Sf := by
    intro hp
    have h := (A.exterior_iff ⟨p.val.asIdeal, p.val.ne_bot⟩).mp p.property p.val hp
    rw [sup_idem] at h
    exact p.val.isPrime.ne_top h
  rw [uniformizer, HeightOneSpectrum.algebraMap_adicCompletion]
  simp only [Function.comp_apply, Algebra.algebraMap_self]
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  have h := SIntegerLocalization.generator_valuation A.Sf (primeIdeal p).val
    (primeIdeal p).property.1 (generator C p) (generator_generates C p).1
    (generator_generates C p).2 p.val hp
  have hf : UniqueFactorizationMonoid.normalizedFactors p.val.asIdeal = {p.val.asIdeal} := by
    simpa using p.val.irreducible.normalizedFactors_pow 1
  simpa [idealPrimeExponent, primeIdeal, hf] using h

theorem quotientMap_bijective (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) : Function.Bijective (quotientMap C p n) := by
  have hval : Valued.v ((localUniformizer C p ^ n : LocalIntegers p) : LocalField p) =
      WithZero.exp (-(n : ℤ)) := by
    change Valued.v (uniformizer C p ^ n) = _
    rw [map_pow, uniformizer_valuation]
    simp [← WithZero.exp_nsmul, nsmul_eq_mul]
  have hnz : ((localUniformizer C p ^ n : LocalIntegers p) : LocalField p) ≠ 0 := by
    intro h
    rw [h, map_zero] at hval
    exact WithZero.exp_ne_zero hval.symm
  have local_mem (x : LocalIntegers p) :
      x ∈ Ideal.span {localUniformizer C p ^ n} ↔
      Valued.v (x : LocalField p) ≤ WithZero.exp (-(n : ℤ)) := by
    exact (valuationInteger_mem_span_iff (Valued.v) _ _ hnz).trans
      (by rw [hval])
  constructor
  · apply (RingHom.injective_iff_ker_eq_bot _).mpr
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hm : integerMap p r ∈ Ideal.span {localUniformizer C p ^ n} := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact hx
    have hv := (local_mem (integerMap p r)).mp hm
    change Valued.v (algebraMap F (LocalField p) (r : F)) ≤ _ at hv
    rw [HeightOneSpectrum.algebraMap_adicCompletion] at hv
    simp only [Function.comp_apply, Algebra.algebraMap_self] at hv
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hv
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((globalDenominator_mem_iff C p n r).mpr hv)
  · intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, ha⟩ := completion_integer_approximation p.val z n
    refine ⟨residueMap C p n (algebraMap (𝓞 F) A.R a), ?_⟩
    apply Ideal.Quotient.eq.mpr
    apply (local_mem _).mpr
    exact ha

def residueEquiv (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) : Residue C p n ≃+* LocalResidue C p n :=
  RingEquiv.ofBijective (quotientMap C p n) (quotientMap_bijective C p n)

theorem residueEquiv_mk (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (x : A.R) :
    residueEquiv C p n (residueMap C p n x) =
      FiniteTransform.residueMap (p.val.adicCompletionIntegers F).toSubring
        (localUniformizer C p ^ n) (integerMap p x) := by
  change quotientMap C p n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (integerMap p x)
  simp only [quotientMap, Ideal.quotientMap_mk]
  rfl

end DedekindZetaZeroFree.LocalFiniteSumCompatibility

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.TraceCharacters.GlobalCompatibility
section






open scoped NumberField Classical
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.LocalFiniteSumCompatibility
open LocalFiniteSums
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private theorem cast_character_mk {R : Type} [CommRing R]
    (I J : Ideal R) (h : I = J) (f : AddChar (R ⧸ I) Circle) (x : R) :
    (cast (congrArg (fun L : Ideal R => AddChar (R ⧸ L) Circle) h) f)
      (Ideal.Quotient.mk J x) = f (Ideal.Quotient.mk I x) := by
  cases h
  rfl

private theorem power_generates (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) :
    A.Generates (powerIdeal p n) (generator C p ^ n) := by
  refine ⟨pow_ne_zero _ (generator_generates C p).1, ?_⟩
  rw [← Ideal.span_singleton_pow, (generator_generates C p).2]
  exact (Ideal.map_pow _ _ _).symm

theorem fieldTrace_eq_negative_localTrace
    (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (n : ℕ) (x : A.R) :
    A.fieldTraceCharacter ((x : F) / (generator C p : F) ^ n) =
      negativeTrace p (algebraMap F (LocalField p) (x : F) / uniformizer C p ^ n) := by
  have hv : p.val ∉ A.Sf := by
    intro hv
    have h := (A.exterior_iff ⟨p.val.asIdeal, p.val.ne_bot⟩).mp p.property p.val hv
    rw [sup_idem] at h
    exact p.val.isPrime.ne_top h
  have hout (w : HeightOneSpectrum (𝓞 F)) (hw : w ∉ A.Sf) (hwp : w ≠ p.val) :
      ResidueTrace.localTraceCharacter w
        (algebraMap F (w.adicCompletion F) ((x : F) / (generator C p : F) ^ n)) = 1 := by
    have hnle : ¬ p.val.asIdeal ≤ w.asIdeal := by
      intro h
      have heq := (p.val.isPrime.isMaximal p.val.ne_bot).eq_of_le (w.isPrime.ne_top) h
      exact hwp (HeightOneSpectrum.ext heq.symm)
    obtain ⟨t, ht, htw⟩ := SetLike.not_le_iff_exists.mp hnle
    have htR : algebraMap (𝓞 F) A.R t ∈ Ideal.span {generator C p} := by
      rw [(generator_generates C p).2]
      exact Ideal.mem_map_of_mem _ ht
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp htR
    have hmul : (t : F) = (y : F) * (generator C p : F) := by
      exact (congrArg (fun z : A.R => (z : F)) hy).symm
    have htval := (w.valuation_eq_one_iff_notMem (K := F)).2 htw
    have hyp := Set.integer_valuation_le_one _ F y hw
    have hpp := Set.integer_valuation_le_one _ F (generator C p) hw
    have hle : 1 ≤ w.valuation F (generator C p : F) := by
      rw [← htval]
      change w.valuation F (t : F) ≤ _
      rw [hmul, map_mul]
      exact mul_le_of_le_one_left' hyp
    have hpval := le_antisymm hpp hle
    have hr : algebraMap F (w.adicCompletion F) ((x : F) / (generator C p : F) ^ n) ∈
        w.adicCompletionIntegers F := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers,
        HeightOneSpectrum.algebraMap_adicCompletion]
      simp only [Function.comp_apply, Algebra.algebraMap_self]
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      change w.valuation F ((x : F) / (generator C p : F) ^ n) ≤ 1
      rw [map_div₀, map_pow, hpval, one_pow, div_one]
      exact Set.integer_valuation_le_one _ _ x hw
    have h := (hS w hw _).2 hr
    simpa using h (1 : w.adicCompletionIntegers F)
  let f := fun w : HeightOneSpectrum (𝓞 F) => ResidueTrace.localTraceCharacter w
    (algebraMap F (w.adicCompletion F) ((x : F) / (generator C p : F) ^ n))
  have hprod : (∏ᶠ w, f w) = f p.val * ∏ w ∈ A.Sf, f w := by
    rw [finprod_eq_prod_of_mulSupport_subset f (s := insert p.val A.Sf)]
    · exact Finset.prod_insert hv
    · intro w hw
      by_contra hn
      have hw' : w ∉ A.Sf := fun h => hn (Finset.mem_insert_of_mem h)
      have hwp : w ≠ p.val := by
        intro h
        subst w
        exact hn (Finset.mem_insert_self p.val A.Sf)
      exact hw (hout w hw' hwp)
  have hglobal := ResidueTrace.diagonal_product_formula ((x : F) / (generator C p : F) ^ n)
  rw [hprod] at hglobal
  simp only [negativeTrace, AddChar.neg_apply', uniformizer, ← map_pow, ← map_div₀]
  have heq := Finset.prod_coe_sort A.Sf f
  change (∏ w : InfinitePlace F, archTraceCharacter w
    (algebraMap F w.Completion ((x : F) / (generator C p : F) ^ n))) * (∏ w : A.Sf, f w.1) = (f p.val)⁻¹
  rw [heq]
  apply (eq_inv_iff_mul_eq_one).2
  convert hglobal using 1 <;> ac_rfl

theorem quotientTrace_mk (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (x : A.R) :
    quotientTrace C p n (residueMap C p n x) =
      negativeTrace p (algebraMap F (LocalField p) (x : F) / uniformizer C p ^ n) := by
  rw [← fieldTrace_eq_negative_localTrace C p n x]
  unfold quotientTrace
  dsimp
  change (cast (congrArg (fun L : Ideal A.R => AddChar (A.R ⧸ L) Circle)
    (power_generates C p n).2.symm)
    (A.residueTraceCharacter hS (powerIdeal p n) (generator C p ^ n)
      (power_generates C p n))) (Ideal.Quotient.mk _ x) = _
  rw [cast_character_mk]
  · rw [A.residueTraceCharacter_apply]
    rfl
  · exact (power_generates C p n).2.symm

theorem quotientTrace_primitive (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (x : Residue C p n) (hx : x ≠ 0) :
    ∃ y : Residue C p n, quotientTrace C p n (x * y) ≠ 1 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hxI : x ∉ A.extendIdeal (powerIdeal p n) := by
    rw [← (power_generates C p n).2]
    intro hxmem
    exact hx (Ideal.Quotient.eq_zero_iff_mem.mpr hxmem)
  obtain ⟨y, hy⟩ := ResidueTraceFactorProductFormula.principalResidue_separation
    ResidueTrace.baseEmbedding
    (fun v => (ResidueTrace.baseEmbedding_spec v).1)
    (fun v => (ResidueTrace.baseEmbedding_spec v).2)
    A hS (powerIdeal p n) (generator C p ^ n) (power_generates C p n) x hxI
  refine ⟨residueMap C p n y, ?_⟩
  change quotientTrace C p n (residueMap C p n x * residueMap C p n y) ≠ 1
  rw [← map_mul, quotientTrace_mk, ← fieldTrace_eq_negative_localTrace]
  exact hy

end DedekindZetaZeroFree.LocalFiniteSumCompatibility

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.ResiduePhases.GlobalQuotientCompatibility
section







noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.CompatiblePrimeRawLocal
open LocalFiniteSums CRTRawLocalModel
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

theorem psi_residueMap_eq_negativeTrace (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (x : A.R) :
    psi C p n (residueMap C p n x) =
      (negativeTrace p (algebraMap F (LocalField p) (x : F) / uniformizer C p ^ n) : ℂ) := by

  rw [psi]
  exact congrArg (fun z : Circle => (z : ℂ))
    (LocalFiniteSumCompatibility.quotientTrace_mk C p n x)

theorem canonicalNumeratorCongruence_iff (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t k J : ℕ) (d : Residue C p k) :
    numeratorCongruence C p t k J 1 1 (canonicalLocalRepresentative C p k d) ↔
      residueMap C p k (generator C p ^ J) =
        residueMap C p k (generator C p ^ t) * d := by
  have hh := CongruenceBridgeRace.congruent_iff_residue C p k
    (generator C p ^ J) (generator C p ^ t * (lifts C p k).val d)
  have hd : residueMap C p k ((lifts C p k).val d) = d :=
    (lifts C p k).property d
  simpa [numeratorCongruence, canonicalLocalRepresentative, uniformizer, hd] using hh

end DedekindZetaZeroFree.CompatiblePrimeRawLocal

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.LocalQuotientSums
section







open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section
namespace DedekindZetaZeroFree.CompatiblePrimeRawLocal
open LocalFiniteSums
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

def Congruent (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (x y : LocalField p) : Prop :=
  ∃ r : LocalIntegers p, x - y = uniformizer C p ^ n * (r : LocalField p)

def numeratorCongruence (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t k J : ℕ) (a h : (LocalIntegers p)ˣ)
    (d : LocalField p) : Prop :=
  Congruent C p k ((h.val : LocalField p) * uniformizer C p ^ J)
    ((a.val : LocalField p) * uniformizer C p ^ t * d)

def rawPhase (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t k J : ℕ) (s a h : (LocalIntegers p)ˣ)
    (d v : LocalField p) : ℂ :=
  (negativeTrace p
    ((((h.val : LocalField p) * uniformizer C p ^ J -
      (a.val : LocalField p) * uniformizer C p ^ t * d) * v) /
      ((s.val : LocalField p) * (a.val : LocalField p) *
        uniformizer C p ^ (k + t))) : ℂ)

theorem sInteger_local_integral (p : ExteriorPrime A) (x : A.R) :
    algebraMap F (LocalField p) (x : F) ∈ p.val.adicCompletionIntegers F := by
  exact sInteger_local_integral_source p x

theorem negativeTrace_integer (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (x : LocalIntegers p) :
    negativeTrace p (x : LocalField p) = 1 := by
  exact negativeTrace_integer_source C p x

def canonicalLocalRepresentative (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (x : Residue C p n) : LocalField p :=
  algebraMap F (LocalField p) ((lifts C p n).val x : F)

structure LocalLifts (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) where
  val : Residue C p n → LocalField p
  integral : ∀ x, val x ∈ p.val.adicCompletionIntegers F
  congruent : ∀ x, Congruent C p n (val x) (canonicalLocalRepresentative C p n x)

def canonicalLocalLifts (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) : LocalLifts C p n where
  val := canonicalLocalRepresentative C p n
  integral x := sInteger_local_integral p ((lifts C p n).val x)
  congruent x := ⟨0, by simp⟩

theorem rawPhase_representatives_independent
    (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (t k J : ℕ) (s a h : (LocalIntegers p)ˣ)
    (d d' v v' : LocalIntegers p)
    (hd : Congruent C p k (d : LocalField p) (d' : LocalField p))
    (hv : Congruent C p t (v : LocalField p) (v' : LocalField p))
    (hc : numeratorCongruence C p t k J a h (d : LocalField p)) :
    rawPhase C p t k J s a h (d : LocalField p) (v : LocalField p) =
      rawPhase C p t k J s a h (d' : LocalField p) (v' : LocalField p) := by
  exact CRTRawLocalModel.rawPhase_representatives_independent C p t k J s a h
    d d' v v' hd hv hc

def RWithLifts (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t k J : ℕ) (s a h : (LocalIntegers p)ˣ)
    (D : LocalLifts C p k) (V : LocalLifts C p t) : ℂ :=
  ∑ d : Residue C p k,
    if numeratorCongruence C p t k J a h (D.val d) then
      maskedPower C p k k d *
        ∑ v : Residue C p t, maskedPower C p t t v *
          rawPhase C p t k J s a h (D.val d) (V.val v)
    else 0

def R (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t k J : ℕ) (s a h : (LocalIntegers p)ˣ) : ℂ :=
  RWithLifts C p t k J s a h (canonicalLocalLifts C p k)
    (canonicalLocalLifts C p t)

theorem RWithLifts_independent (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t k J : ℕ) (s a h : (LocalIntegers p)ˣ)
    (D D' : LocalLifts C p k) (V V' : LocalLifts C p t) :
    RWithLifts C p t k J s a h D V = RWithLifts C p t k J s a h D' V' := by
  unfold RWithLifts
  apply Finset.sum_congr rfl
  intro d _
  have hd := CRTRawLocalModel.congruent_trans C p k (D.congruent d)
    (CRTRawLocalModel.congruent_symm C p k (D'.congruent d))
  have hc : numeratorCongruence C p t k J a h (D.val d) ↔
      numeratorCongruence C p t k J a h (D'.val d) :=
    CRTRawLocalModel.numeratorCongruence_independent C p t k J a h hd
  by_cases hcon : numeratorCongruence C p t k J a h (D.val d)
  · rw [if_pos hcon, if_pos (hc.mp hcon)]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    exact rawPhase_representatives_independent C p t k J s a h
      ⟨D.val d, D.integral d⟩ ⟨D'.val d, D'.integral d⟩
      ⟨V.val v, V.integral v⟩ ⟨V'.val v, V'.integral v⟩ hd
      (CRTRawLocalModel.congruent_trans C p t (V.congruent v)
        (CRTRawLocalModel.congruent_symm C p t (V'.congruent v))) hcon
  · rw [if_neg hcon, if_neg (fun h' => hcon (hc.mpr h'))]

theorem R_one_eq_Ctk (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t k J : ℕ) :
    R C p t k J 1 1 1 = Ctk C p t k J := by
  unfold R RWithLifts Ctk
  apply Finset.sum_congr rfl
  intro d _
  change (if numeratorCongruence C p t k J 1 1 (canonicalLocalRepresentative C p k d)
    then _ else _) = _
  have hbridge : numeratorCongruence C p t k J 1 1 (canonicalLocalRepresentative C p k d) ↔
      residueMap C p k (generator C p ^ J) =
        residueMap C p k (generator C p ^ t) * d :=
    canonicalNumeratorCongruence_iff C p t k J d
  rw [propext hbridge]
  split_ifs
  · congr 1
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    rw [psi_residueMap_eq_negativeTrace]
    simp only [canonicalLocalLifts, canonicalLocalRepresentative, rawPhase,
      Units.val_one, map_one, one_mul, mul_one, uniformizer, map_mul, map_sub, map_pow]
    change _ = (negativeTrace p
      (algebraMap F (LocalField p) (A.R.subtype
        ((generator C p ^ J - generator C p ^ t * (lifts C p k).val d) *
          (lifts C p t).val v)) /
        algebraMap F (LocalField p) (generator C p : F) ^ (k + t)) : ℂ)
    simp only [map_mul, map_sub, map_pow, OneMemClass.coe_one, one_mul]
    change _ = (negativeTrace p
      ((algebraMap F (LocalField p) ((generator C p : F) ^ J -
        (generator C p : F) ^ t * ((lifts C p k).val d : F)) *
        algebraMap F (LocalField p) ((lifts C p t).val v : F)) /
        algebraMap F (LocalField p) (generator C p : F) ^ (k + t)) : ℂ)
    simp only [map_sub, map_mul, map_pow]
  · rfl

end DedekindZetaZeroFree.CompatiblePrimeRawLocal

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.Residues.UnitReduction
section






open scoped NumberField Classical
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.LocalFiniteSumCompatibility
open LocalFiniteSums
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

theorem reduction_isUnit (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (hn : n ≠ 0) (x : Residue C p n) :
    IsUnit (reduction C p n hn x) ↔ IsUnit x := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  change IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) r) ↔
    IsUnit (Ideal.Quotient.mk (Ideal.span {generator C p ^ n}) r)
  rw [← Ideal.span_singleton_pow, (generator_generates C p).2]
  exact (Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk _ hn).symm

theorem exterior_notMem (p : ExteriorPrime A) : p.val ∉ A.Sf := by
  intro hp
  have h := (A.exterior_iff ⟨p.val.asIdeal, p.val.ne_bot⟩).mp p.property p.val hp
  rw [sup_idem] at h
  exact p.val.isPrime.ne_top h
end DedekindZetaZeroFree.LocalFiniteSumCompatibility

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.Sextic.CharacterOrder
section






open scoped NumberField Classical
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.LocalFiniteSumCompatibility
open LocalFiniteSums
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}

 instance primeMaximal (p : ExteriorPrime A) :
    (A.extendIdeal (primeIdeal p)).IsMaximal := by
  letI : (primeIdeal p).val.IsMaximal := p.val.isMaximal
  letI := Ideal.Quotient.field (primeIdeal p).val
  exact Ideal.Quotient.maximal_of_isField _
    ((ArithGaussCRT.exteriorQuotientEquiv A (primeIdeal p)).symm.toMulEquiv.isField
      (Field.toIsField _))
 instance primeField (p : ExteriorPrime A) :
    Field (A.R ⧸ A.extendIdeal (primeIdeal p)) := Ideal.Quotient.field _
 instance primeFinite (p : ExteriorPrime A) :
    Finite (A.R ⧸ A.extendIdeal (primeIdeal p)) := A.exteriorResidue_finite _

theorem intrinsic_chi_order (p : ExteriorPrime A) : orderOf (chi (σ := σ) p) = 6 := by
  have hchi (u : (A.R ⧸ A.extendIdeal (primeIdeal p))ˣ) :
      chi (σ := σ) p u = σ (A.sexticResidueFamily (primeIdeal p) u : F) := by
    simp [chi, SArithmeticData.sexticResiduePowerChar, SArithmeticData.sexticExponent,
      MulChar.ofUnitHom_coe]
  have h6 : chi (σ := σ) p ^ 6 = 1 := by
    apply MulChar.ext
    intro u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, hchi, ← map_pow]
    have h := congrArg Units.val (A.sexticResidueFamily_normalized.1 (primeIdeal p) u)
    exact (congrArg σ h).trans (map_one σ)
  have hd : 6 ∣ Nat.card (A.R ⧸ A.extendIdeal (primeIdeal p)) - 1 := by
    rw [A.exteriorResidue_card]
    have hm := A.exterior_norm_mod_twelve p.val (exterior_notMem p)
    change 6 ∣ Ideal.absNorm p.val.asIdeal - 1
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard
    (α := (A.R ⧸ A.extendIdeal (primeIdeal p))ˣ)
  have hgc : orderOf g = Nat.card (A.R ⧸ A.extendIdeal (primeIdeal p)) - 1 := by
    rw [hg, Nat.card_units]
  have hk : orderOf (g ^ ((Nat.card (A.R ⧸ A.extendIdeal (primeIdeal p)) - 1) / 6)) = 6 := by
    rw [← hgc]
    apply orderOf_pow_orderOf_div
    · rw [hgc]
      have hn := Finite.one_lt_card (α := A.R ⧸ A.extendIdeal (primeIdeal p))
      omega
    · rwa [hgc]
  have hdiv : 6 ∣ orderOf (chi (σ := σ) p) := by
    obtain ⟨j, hj, he, hr⟩ := A.sexticResidueFamily_normalized.2.1
      (primeIdeal p) p.val rfl g
    have hv : (A.sexticResidueFamily (primeIdeal p) g : F) ^
        orderOf (chi (σ := σ) p) = 1 := by
      apply σ.injective
      rw [map_pow, map_one, ← hchi, ← MulChar.pow_apply_coe]
      rw [pow_orderOf_eq_one, MulChar.one_apply_coe]
    rw [he] at hv
    have hz : (A.primitive_zeta12.toInteger ^ (2 * j)) ^
        orderOf (chi (σ := σ) p) = (1 : 𝓞 F) := by
      apply RingOfIntegers.ext
      change (((A.primitive_zeta12.toInteger : 𝓞 F) : F) ^ (2 * j)) ^
        orderOf (chi (σ := σ) p) = 1
      exact (congrArg (fun z : F => (z ^ (2 * j)) ^ orderOf (chi (σ := σ) p))
        A.primitive_zeta12.coe_toInteger).trans hv
    have hrpow := congrArg (fun z : A.R ⧸ A.extendIdeal (primeIdeal p) =>
        z ^ orderOf (chi (σ := σ) p)) hr
    rw [← map_pow, ← map_pow, hz, map_one, map_one] at hrpow
    have hp : (g ^ ((Nat.card (A.R ⧸ A.extendIdeal (primeIdeal p)) - 1) / 6)) ^
        orderOf (chi (σ := σ) p) = 1 := by
      apply Units.ext
      exact hrpow.symm
    rw [← hk]
    exact orderOf_dvd_of_pow_eq_one hp
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h6) hdiv
end DedekindZetaZeroFree.LocalFiniteSumCompatibility

end

end
