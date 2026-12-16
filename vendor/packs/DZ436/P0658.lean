-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0501
public import DZ436.P0422
public import DZ436.P0655
public import DZ436.P0645
public import DZ436.P0228
public import DZ436.P0653
public import DZ436.P0429
public import DZ436.P0455
public import DZ436.P0460
public import DZ436.P0442
public import DZ436.P0296
public import DZ436.P0515
public import DZ436.P0419
public import DZ436.P0292
public import DZ436.P0503
public import DZ436.P0523
public import DZ436.P0416
public import DZ436.P0430
public import DedekindZetaZeroFree.LFunctions.Hecke.PrimeArtinValues
public import DZ436.P0327
public import DedekindZetaZeroFree.Arithmetic.Galois.CharacterFixedFieldDescent

@[expose] public section

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.IdealMoebiusInverse
section







open scoped NumberField

namespace DedekindZetaZeroFree.Detector

noncomputable def idealMoebius (F : Type) [Field F] [NumberField F]
    (d : Ideal (𝓞 F)) : ℤ :=
  UniqueFactorizationMonoid.moebius d

noncomputable def truncatedIdealMoebius (F : Type) [Field F] [NumberField F]
    (U : ℝ) (n : Ideal (𝓞 F)) : ℝ := by
  classical
  exact ∑ᶠ d : Ideal (𝓞 F),
    if d ≠ ⊥ ∧ d ∣ n ∧ (Ideal.absNorm d : ℝ) ≤ U ^ (2 : ℕ) then
      (idealMoebius F d : ℝ) else 0

noncomputable def truncatedIdealInverse (F : Type) [Field F] [NumberField F]
    {m : Ideal (𝓞 F)} (ω : RayClassCharacter F m) (U : ℝ) (s : ℂ) : ℂ :=
  ∑ᶠ d : Ideal (𝓞 F),
    if d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ U ^ (2 : ℕ) then
      (idealMoebius F d : ℂ) * ω d * (Ideal.absNorm d : ℂ) ^ (-s) else 0

noncomputable def idealLSeries (F : Type) [Field F] [NumberField F]
    {m : Ideal (𝓞 F)} (ω : RayClassCharacter F m) (s : ℂ) : ℂ :=
  ∑' n : Ideal (𝓞 F),
    if n ≠ ⊥ then ω n * (Ideal.absNorm n : ℂ) ^ (-s) else 0

theorem truncatedIdealMoebius_top (F : Type) [Field F] [NumberField F]
    (U : ℝ) (hU : 2 ≤ U) : truncatedIdealMoebius F U ⊤ = 1 := by
  classical
  unfold truncatedIdealMoebius
  rw [finsum_eq_single _ ⊤]
  · have h : (1 : ℝ) ≤ U ^ 2 := by nlinarith
    have htop : (⊤ : Ideal (𝓞 F)) ≠ ⊥ := top_ne_bot
    simp only [ne_eq, htop, not_false_eq_true, dvd_refl, Ideal.absNorm_top,
      Nat.cast_one, h, and_self, if_true]
    norm_cast
    simpa only [idealMoebius, Ideal.one_eq_top] using
      UniqueFactorizationMonoid.moebius_one (α := Ideal (𝓞 F))
  · intro d hd
    have hnot : ¬d ∣ (⊤ : Ideal (𝓞 F)) := by
      simpa [Ideal.dvd_iff_le] using hd
    simp [hnot]

open UniqueFactorizationMonoid

private theorem squarefree_prod_subset (F : Type) [Field F] [NumberField F]
    (n : Ideal (𝓞 F)) (hn : n ≠ ⊥) (t : Finset (Ideal (𝓞 F)))
    (ht : t ⊆ (normalizedFactors n).toFinset) :
    (∏ p ∈ t, p) ≠ ⊥ ∧ (∏ p ∈ t, p) ∣ n ∧ Squarefree (∏ p ∈ t, p) ∧
      idealMoebius F (∏ p ∈ t, p) = (-1) ^ t.card := by
  have hp : ∀ p ∈ t, Prime p := by
    intro p hp
    exact prime_of_normalized_factor p (Multiset.mem_toFinset.mp (ht hp))
  have hprod : (∏ p ∈ t, p) ≠ (0 : Ideal (𝓞 F)) :=
    Finset.prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  have hfactor : normalizedFactors (∏ p ∈ t, p) = t.val := by
    simpa only [Finset.prod_eq_multiset_prod, Multiset.map_id'] using normalizedFactors_prod_of_prime hp
  have hsq : Squarefree (∏ p ∈ t, p) := by
    rw [squarefree_iff_nodup_normalizedFactors hprod, hfactor]
    exact t.nodup
  refine ⟨hprod, ?_, hsq, ?_⟩
  · rw [dvd_iff_normalizedFactors_le_normalizedFactors hprod hn, hfactor]
    apply (Multiset.le_iff_subset t.nodup).mpr
    intro p hp
    exact Multiset.mem_toFinset.mp (ht hp)
  · rw [idealMoebius, hsq.moebius_eq, factors_eq_normalizedFactors, hfactor]
    rfl
private theorem mobius_sum_zero (F : Type) [Field F] [NumberField F]
    (n : Ideal (𝓞 F)) (hn : n ≠ ⊥) (hnt : n ≠ ⊤) :
    (∑ d ∈ (ideal_divisors_finite F n hn).toFinset, (idealMoebius F d : ℝ)) = 0 := by
  classical
  let D := (ideal_divisors_finite F n hn).toFinset
  let P := (normalizedFactors n).toFinset
  have hD (d : Ideal (𝓞 F)) : d ∈ D ↔ d ≠ ⊥ ∧ d ∣ n := Set.Finite.mem_toFinset _
  have hsum : (∑ d ∈ D, (idealMoebius F d : ℝ)) =
      ∑ d ∈ D.filter Squarefree, (idealMoebius F d : ℝ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hd'
    have : ¬ Squarefree d := by simpa [hd] using hd'
    simp [idealMoebius, UniqueFactorizationMonoid.moebius_of_not_squarefree this]
  rw [hsum]
  have hbij : (∑ d ∈ D.filter Squarefree, (idealMoebius F d : ℝ)) =
      ∑ t ∈ P.powerset, (-1 : ℝ) ^ t.card := by
    symm
    apply Finset.sum_bij (fun t _ => ∏ p ∈ t, p)
    · intro t ht
      have h := squarefree_prod_subset F n hn t (Finset.mem_powerset.mp ht)
      exact Finset.mem_filter.mpr ⟨(hD _).mpr ⟨h.1, h.2.1⟩, h.2.2.1⟩
    · intro t ht u hu heq
      have htf : normalizedFactors (∏ p ∈ t, p) = t.val := by
        simpa only [Finset.prod_eq_multiset_prod, Multiset.map_id'] using
          normalizedFactors_prod_of_prime (fun p hp => prime_of_normalized_factor p
            (Multiset.mem_toFinset.mp (Finset.mem_powerset.mp ht hp)))
      have huf : normalizedFactors (∏ p ∈ u, p) = u.val := by
        simpa only [Finset.prod_eq_multiset_prod, Multiset.map_id'] using
          normalizedFactors_prod_of_prime (fun p hp => prime_of_normalized_factor p
            (Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hu hp)))
      exact Finset.val_injective (htf.symm.trans ((congrArg normalizedFactors heq).trans huf))
    · intro d hd
      obtain ⟨hdD, hsq⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd0, hdn⟩ := (hD d).mp hdD
      refine ⟨(normalizedFactors d).toFinset, ?_, ?_⟩
      · apply Finset.mem_powerset.mpr
        intro p hp
        apply Multiset.mem_toFinset.mpr
        exact Multiset.mem_of_le ((dvd_iff_normalizedFactors_le_normalizedFactors hd0 hn).mp hdn)
          (Multiset.mem_toFinset.mp hp)
      · simpa only [Finset.prod_eq_multiset_prod, Multiset.map_id', Multiset.toFinset_val,
          Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hd0).mp hsq)] using
          associated_iff_eq.mp (prod_normalizedFactors hd0)
    · intro t ht
      rw [(squarefree_prod_subset F n hn t (Finset.mem_powerset.mp ht)).2.2.2]
      simp
  rw [hbij]
  have hP : P.Nonempty := by
    by_contra h
    have hnf : normalizedFactors n = 0 := by
      simpa only [P, Finset.not_nonempty_iff_eq_empty, Multiset.toFinset_eq_empty] using h
    have hunit := (normalizedFactors_eq_zero_iff hn).mp hnf
    exact hnt (Ideal.isUnit_iff.mp hunit)
  have := Finset.prod_add_one (R := ℝ) (f := fun _ : Ideal (𝓞 F) => -1) P
  simpa [Finset.prod_const, zero_pow hP.card_ne_zero] using this.symm

theorem truncatedIdealMoebius_eq_zero (F : Type) [Field F] [NumberField F]
    (U : ℝ) (hU : 2 ≤ U) (n : Ideal (𝓞 F))
    (hn : n ≠ ⊥) (hNorm : 1 < (Ideal.absNorm n : ℝ))
    (hCutoff : (Ideal.absNorm n : ℝ) ≤ U ^ (2 : ℕ)) :
    truncatedIdealMoebius F U n = 0 := by
  classical
  have hnt : n ≠ ⊤ := by
    intro h
    simp [h] at hNorm
  let D := (ideal_divisors_finite F n hn).toFinset
  have hD (d : Ideal (𝓞 F)) : d ∈ D ↔ d ≠ ⊥ ∧ d ∣ n := Set.Finite.mem_toFinset _
  have hcut (d : Ideal (𝓞 F)) (hd : d ∈ D) : (Ideal.absNorm d : ℝ) ≤ U ^ 2 := by
    have hdiv := (hD d).mp hd
    have hle : Ideal.absNorm d ≤ Ideal.absNorm n :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hn))
        (map_dvd Ideal.absNorm hdiv.2)
    exact (Nat.cast_le.mpr hle).trans hCutoff
  unfold truncatedIdealMoebius
  rw [finsum_eq_sum_of_support_subset _ (s := D)]
  · have heq : (∑ d ∈ D, if d ≠ ⊥ ∧ d ∣ n ∧ (Ideal.absNorm d : ℝ) ≤ U ^ 2 then
      (idealMoebius F d : ℝ) else 0) = ∑ d ∈ D, (idealMoebius F d : ℝ) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact if_pos ⟨((hD d).mp hd).1, ((hD d).mp hd).2, hcut d hd⟩
    rw [heq]
    exact mobius_sum_zero F n hn hnt
  · intro d hd
    apply (hD d).mpr
    by_contra hd'
    simp only [Function.mem_support] at hd
    exact hd (if_neg (fun h => hd' ⟨h.1, h.2.1⟩))

theorem truncatedIdealMoebius_abs_le (F : Type) [Field F] [NumberField F]
    (U : ℝ) (hU : 2 ≤ U) (n : Ideal (𝓞 F)) (hn : n ≠ ⊥) :
    |truncatedIdealMoebius F U n| ≤ (idealDivisorCount F n : ℝ) := by
  classical
  let D := (ideal_divisors_finite F n hn).toFinset
  have hD (d : Ideal (𝓞 F)) : d ∈ D ↔ d ≠ ⊥ ∧ d ∣ n :=
    Set.Finite.mem_toFinset _
  have hsupport : Function.support (fun d : Ideal (𝓞 F) =>
      if d ≠ ⊥ ∧ d ∣ n ∧ (Ideal.absNorm d : ℝ) ≤ U ^ 2 then
        (idealMoebius F d : ℝ) else 0) ⊆ D := by
    intro d hd
    apply (hD d).mpr
    by_contra hd'
    simp only [Function.mem_support] at hd
    exact hd (if_neg (fun h => hd' ⟨h.1, h.2.1⟩))
  unfold truncatedIdealMoebius
  rw [finsum_eq_sum_of_support_subset _ hsupport]
  calc
    _ ≤ ∑ d ∈ D, |if d ≠ ⊥ ∧ d ∣ n ∧ (Ideal.absNorm d : ℝ) ≤ U ^ 2 then
      (idealMoebius F d : ℝ) else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ D, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      split_ifs
      · unfold idealMoebius UniqueFactorizationMonoid.moebius
        split_ifs <;> simp [Int.cast_pow, abs_pow]
      · simp
    _ = (idealDivisorCount F n : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      exact (Set.ncard_eq_toFinset_card _ (ideal_divisors_finite F n hn)).symm

theorem idealLSeries_summable (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ω : RayClassCharacter F m)
    (hω : ω.IsPrimitive) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : Ideal (𝓞 F) =>
      if n ≠ ⊥ then ω n * (Ideal.absNorm n : ℂ) ^ (-s) else 0) := by
  classical
  have h := (heckeDirichlet_right_edge F s.re hs m hm ω s le_rfl).1
  exact h.congr fun n => by
    by_cases hn : n ≠ ⊥
    · simp [hn]
    · have hz : ω n = 0 := (ω.eq_zero_iff' n).mpr (Or.inl (not_ne_iff.mp hn))
      simp [hn, hz]

theorem idealLSeries_mul_truncatedInverse (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ω : RayClassCharacter F m)
    (hω : ω.IsPrimitive) (U : ℝ) (hU : 2 ≤ U) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : Ideal (𝓞 F) =>
      if n ≠ ⊥ then (truncatedIdealMoebius F U n : ℂ) *
        ω n * (Ideal.absNorm n : ℂ) ^ (-s) else 0) ∧
    HasSum (fun n : Ideal (𝓞 F) =>
      if n ≠ ⊥ then (truncatedIdealMoebius F U n : ℂ) *
        ω n * (Ideal.absNorm n : ℂ) ^ (-s) else 0)
      (idealLSeries F ω s * truncatedIdealInverse F ω U s) := by
  classical
  let K := (ideals_bounded_norm_finite F (U ^ 2)).toFinset
  have hK (d : Ideal (𝓞 F)) : d ∈ K ↔ d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ U ^ 2 :=
    Set.Finite.mem_toFinset _
  let W : Ideal (𝓞 F) → ℂ := fun n => ω n * (Ideal.absNorm n : ℂ) ^ (-s)
  have hzero : W ⊥ = 0 := by
    have hz : ω ⊥ = 0 := (ω.eq_zero_iff' ⊥).mpr (Or.inl rfl)
    simp [W, hz]
  have hmul (a b : Ideal (𝓞 F)) : W (a * b) = W a * W b := by
    dsimp [W]
    rw [ω.map_mul', map_mul Ideal.absNorm, Nat.cast_mul]
    have hp : ((Ideal.absNorm a : ℂ) * (Ideal.absNorm b : ℂ)) ^ (-s) =
        (Ideal.absNorm a : ℂ) ^ (-s) * (Ideal.absNorm b : ℂ) ^ (-s) := by
      exact_mod_cast Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg (Ideal.absNorm a) : (0 : ℝ) ≤ Ideal.absNorm a)
        (Nat.cast_nonneg (Ideal.absNorm b) : (0 : ℝ) ≤ Ideal.absNorm b) (-s)
    rw [hp]
    ring
  have hW : HasSum W (idealLSeries F ω s) := by
    have heq : (fun n : Ideal (𝓞 F) => if n ≠ ⊥ then W n else 0) = W := by
      funext n
      by_cases hn : n = ⊥ <;> simp [hn, hzero]
    change HasSum W (∑' n, if n ≠ ⊥ then W n else 0)
    rw [heq]
    exact ((idealLSeries_summable F m hm ω hω s hs).congr
      (fun n => congrFun heq n)).hasSum
  let T : Ideal (𝓞 F) → Ideal (𝓞 F) → ℂ := fun d n =>
    if n ≠ ⊥ ∧ d ∣ n then (idealMoebius F d : ℂ) * W n else 0
  have hT (d : Ideal (𝓞 F)) (hd : d ∈ K) :
      HasSum (T d) (idealLSeries F ω s * ((idealMoebius F d : ℂ) * W d)) := by
    have hd0 := ((hK d).mp hd).1
    have hinj : Function.Injective (fun n : Ideal (𝓞 F) => n * d) :=
      mul_left_injective₀ hd0
    apply (hinj.hasSum_iff ?_).mp
    · have heq : T d ∘ (fun n : Ideal (𝓞 F) => n * d) =
          fun n => W n * ((idealMoebius F d : ℂ) * W d) := by
        funext n
        dsimp [T, Function.comp_def]
        by_cases hn : n = ⊥
        · simp [hn, hzero]
        · rw [if_pos ⟨mul_ne_zero hn hd0, dvd_mul_left d n⟩, hmul]
          ring
      rw [heq]
      exact hW.mul_right _
    · intro n hn
      have hnd : ¬d ∣ n := by
        rintro ⟨a, ha⟩
        apply hn
        exact ⟨a, by simpa [mul_comm] using ha.symm⟩
      simp [T, hnd]
  have hsum := hasSum_sum hT
  have hcoef (n : Ideal (𝓞 F)) : (∑ d ∈ K, T d n) =
      if n ≠ ⊥ then (truncatedIdealMoebius F U n : ℂ) * W n else 0 := by
    by_cases hn : n ≠ ⊥
    · rw [if_pos hn]
      have ha : truncatedIdealMoebius F U n = ∑ d ∈ K,
          if d ∣ n then (idealMoebius F d : ℝ) else 0 := by
        unfold truncatedIdealMoebius
        rw [finsum_eq_sum_of_support_subset _ (s := K)]
        · apply Finset.sum_congr rfl
          intro d hd
          simp [((hK d).mp hd).1, ((hK d).mp hd).2]
        · intro d hd
          apply (hK d).mpr
          by_contra h
          exact hd (if_neg (fun hh => h ⟨hh.1, hh.2.2⟩))
      rw [ha, Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hdn : d ∣ n <;> simp [T, hn, hdn]
    · simp [T, hn]
  have hvalue : (∑ d ∈ K, idealLSeries F ω s * ((idealMoebius F d : ℂ) * W d)) =
      idealLSeries F ω s * truncatedIdealInverse F ω U s := by
    have hi : truncatedIdealInverse F ω U s =
        ∑ d ∈ K, (idealMoebius F d : ℂ) * W d := by
      unfold truncatedIdealInverse
      rw [finsum_eq_sum_of_support_subset _ (s := K)]
      · apply Finset.sum_congr rfl
        intro d hd
        rw [if_pos ((hK d).mp hd)]
        dsimp [W]
        ring
      · intro d hd
        apply (hK d).mpr
        by_contra h
        exact hd (if_neg h)
    rw [hi, Finset.mul_sum]
  rw [hvalue] at hsum
  have heq : (fun n => ∑ d ∈ K, T d n) =
      (fun n => if n ≠ ⊥ then (truncatedIdealMoebius F U n : ℂ) * W n else 0) :=
    funext hcoef
  rw [heq] at hsum
  simpa only [W, mul_assoc] using And.intro hsum.summable hsum

theorem truncatedIdealMoebius_tail_uniform (F : Type) [Field F] [NumberField F] :
    ∀ δ : ℝ, 0 < δ → ∃ X₀ : ℝ, 2 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ β : ℝ, (0.996 : ℝ) ≤ β →
        |idealDampedTail F (truncatedIdealMoebius F) X β| < δ := by
  exact ideal_damped_tail_uniform F (truncatedIdealMoebius F)
    (fun X hX n hn => truncatedIdealMoebius_abs_le F X hX n hn)

end DedekindZetaZeroFree.Detector

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.DetectorMellinIdentity
section














namespace DedekindZetaZeroFree

noncomputable section
open MeasureTheory
open scoped NumberField Classical

namespace Detector

noncomputable def canonicalRayHeckeL
    (F : Type) [Field F] [NumberField F]
    (htc : NumberField.IsTotallyComplex F) (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (ω : RayClassCharacter F m) (hω : ω.IsPrimitive) : ℂ → ℂ :=
  if hp : ω.IsPrincipal then
    (principalRayHeckeData F htc m hm ω hω hp).L
  else
    (nonprincipalRayHeckeData F htc m hm ω hω hp).L

noncomputable def smoothedDetectorSummand
    (F : Type) [Field F] [NumberField F]
    {m : Ideal (𝓞 F)} (ω : RayClassCharacter F m) (U : ℝ) (s : ℂ)
    (n : Ideal (𝓞 F)) : ℂ :=
  if n ≠ ⊥ then
    (truncatedIdealMoebius F U n : ℂ) * ω n * (Ideal.absNorm n : ℂ) ^ (-s) *
      (Real.exp (-(Ideal.absNorm n : ℝ) / U ^ (10 : ℕ)) : ℂ)
  else 0

noncomputable def smoothedDetector
    (F : Type) [Field F] [NumberField F]
    {m : Ideal (𝓞 F)} (ω : RayClassCharacter F m) (U : ℝ) (s : ℂ) : ℂ :=
  ∑' n : Ideal (𝓞 F), smoothedDetectorSummand F ω U s n

noncomputable def initialMellinIntegrand
    (F : Type) [Field F] [NumberField F]
    (htc : NumberField.IsTotallyComplex F) (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (ω : RayClassCharacter F m) (hω : ω.IsPrimitive)
    (U : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  let z : ℂ := 2 + Complex.I * (t : ℂ)
  Complex.Gamma z * ((U ^ (10 : ℕ) : ℝ) : ℂ) ^ z *
    canonicalRayHeckeL F htc m hm ω hω (s + z) *
    truncatedIdealInverse F ω U (s + z)

end Detector

private theorem mellin_ideals_countable (F : Type) [Field F] [NumberField F] :
    Countable (Ideal (𝓞 F)) := by
  apply Set.countable_univ_iff.mp
  have h : (⋃ N : ℕ, {n : Ideal (𝓞 F) | Ideal.absNorm n ≤ N}).Countable :=
    Set.countable_iUnion fun N => (Ideal.finite_setOfPred_absNorm_le N).countable
  have he : (⋃ N : ℕ, {n : Ideal (𝓞 F) | Ideal.absNorm n ≤ N}) = Set.univ := by
    ext n
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ⟨Ideal.absNorm n, le_rfl⟩
  rwa [he] at h

private theorem mellin_canonical_series
    (F : Type) [Field F] [NumberField F]
    (htc : NumberField.IsTotallyComplex F) (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (ω : RayClassCharacter F m) (hω : ω.IsPrimitive) (w : ℂ) (hw : 1 < w.re) :
    Detector.canonicalRayHeckeL F htc m hm ω hω w = Detector.idealLSeries F ω w := by
  classical
  have hz : ω ⊥ = 0 := (ω.eq_zero_iff' ⊥).mpr (Or.inl rfl)
  have he : (fun n : Ideal (𝓞 F) => if n ≠ ⊥ then ω n * (Ideal.absNorm n : ℂ) ^ (-w) else 0) =
      (fun n : Ideal (𝓞 F) => ω n * (Ideal.absNorm n : ℂ) ^ (-w)) := by
    funext n
    by_cases hn : n = ⊥ <;> simp [hn, hz]
  unfold Detector.canonicalRayHeckeL Detector.idealLSeries
  rw [he]
  split_ifs with hp
  · exact ((principalRayHeckeData F htc m hm ω hω hp).series w hw).tsum_eq.symm
  · exact ((nonprincipalRayHeckeData F htc m hm ω hω hp).series w hw).tsum_eq.symm

private theorem mellin_power (q X : ℝ) (hq : 0 < q) (hX : 0 < X) (s z : ℂ) :
    (q : ℂ) ^ (-s) * ((q / X : ℝ) : ℂ) ^ (-z) =
      (X : ℂ) ^ z * (q : ℂ) ^ (-(s + z)) := by
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hq.le hX.le,
    Complex.cpow_neg (X : ℂ), div_inv_eq_mul,
    neg_add, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq.ne')]
  ring

 def mellin_coefficient
    (F : Type) [Field F] [NumberField F] {m : Ideal (𝓞 F)}
    (ω : RayClassCharacter F m) (U : ℝ) (w : ℂ) (n : Ideal (𝓞 F)) : ℂ :=
  if n ≠ ⊥ then (Detector.truncatedIdealMoebius F U n : ℂ) *
    ω n * (Ideal.absNorm n : ℂ) ^ (-w) else 0

 def mellin_profile
    (F : Type) [Field F] [NumberField F] {m : Ideal (𝓞 F)}
    (ω : RayClassCharacter F m) (U : ℝ) (s : ℂ) (n : Ideal (𝓞 F)) (t : ℝ) : ℂ :=
  let z : ℂ := 2 + Complex.I * (t : ℂ)
  Complex.Gamma z * ((U ^ (10 : ℕ) : ℝ) : ℂ) ^ z *
    mellin_coefficient F ω U (s + z) n

private theorem mellin_profile_norm
    (F : Type) [Field F] [NumberField F] {m : Ideal (𝓞 F)}
    (ω : RayClassCharacter F m) (U : ℝ) (hU : 2 ≤ U) (s : ℂ)
    (n : Ideal (𝓞 F)) (t : ℝ) :
    ‖mellin_profile F ω U s n t‖ =
      ‖Complex.Gamma (2 + Complex.I * (t : ℂ))‖ * U ^ (20 : ℕ) *
        ‖mellin_coefficient F ω U (s + 2) n‖ := by
  have hX : 0 < U ^ (10 : ℕ) := by positivity
  dsimp only [mellin_profile, mellin_coefficient]
  by_cases hn : n ≠ ⊥
  · have hq : (0 : ℝ) < Ideal.absNorm n := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hn)
    simp only [ite_true, if_pos hn, norm_mul]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX,
      show (2 + Complex.I * (t : ℂ)).re = 2 by simp,
      Real.rpow_two, ← pow_mul]
    norm_num only [Nat.reduceMul]
    have he : ‖(Ideal.absNorm n : ℂ) ^ (-(s + (2 + Complex.I * (t : ℂ))))‖ =
        ‖(Ideal.absNorm n : ℂ) ^ (-(s + 2))‖ := by
      simp only [← Complex.ofReal_natCast]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.norm_cpow_eq_rpow_re_of_pos hq]
      simp
    simp only [if_pos hn, norm_mul, he]
  · simp [hn]

private theorem mellin_profile_integrable
    (F : Type) [Field F] [NumberField F] {m : Ideal (𝓞 F)}
    (ω : RayClassCharacter F m) (U : ℝ) (hU : 2 ≤ U) (s : ℂ)
    (n : Ideal (𝓞 F)) : Integrable (mellin_profile F ω U s n) := by
  classical
  by_cases hn : n ≠ ⊥
  · have hq : (0 : ℝ) < Ideal.absNorm n := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hn)
    have hX : 0 < U ^ (10 : ℕ) := by positivity
    have hi := (detector_sz_exp_inversion_integrable
      ((Ideal.absNorm n : ℝ) / U ^ (10 : ℕ)) (div_pos hq hX)).const_mul
      ((Detector.truncatedIdealMoebius F U n : ℂ) * ω n * (Ideal.absNorm n : ℂ) ^ (-s))
    apply hi.congr
    filter_upwards [] with t
    dsimp only [mellin_profile, mellin_coefficient]
    rw [if_pos hn, mul_comm (t : ℂ) Complex.I]
    have hp := mellin_power (Ideal.absNorm n) (U ^ (10 : ℕ)) hq hX s
      (2 + Complex.I * (t : ℂ))
    linear_combination ((Detector.truncatedIdealMoebius F U n : ℂ) * ω n *
      Complex.Gamma (2 + Complex.I * (t : ℂ))) * hp
  · have he : mellin_profile F ω U s n = 0 := by
      funext t
      simp [mellin_profile, mellin_coefficient, hn]
    rw [he]
    exact integrable_zero ℝ ℂ volume

private theorem mellin_profile_inversion
    (F : Type) [Field F] [NumberField F] {m : Ideal (𝓞 F)}
    (ω : RayClassCharacter F m) (U : ℝ) (hU : 2 ≤ U) (s : ℂ)
    (n : Ideal (𝓞 F)) :
    Detector.smoothedDetectorSummand F ω U s n =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, mellin_profile F ω U s n t := by
  classical
  by_cases hn : n ≠ ⊥
  · have hq : (0 : ℝ) < Ideal.absNorm n := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hn)
    have hX : 0 < U ^ (10 : ℕ) := by positivity
    have hp : mellin_profile F ω U s n = fun t : ℝ =>
        ((Detector.truncatedIdealMoebius F U n : ℂ) * ω n * (Ideal.absNorm n : ℂ) ^ (-s)) *
        (Complex.Gamma (2 + (t : ℂ) * Complex.I) *
          (((Ideal.absNorm n : ℝ) / U ^ (10 : ℕ) : ℝ) : ℂ) ^ (-(2 + (t : ℂ) * Complex.I))) := by
      funext t
      dsimp only [mellin_profile, mellin_coefficient]
      rw [if_pos hn, mul_comm (t : ℂ) Complex.I]
      have he := mellin_power (Ideal.absNorm n) (U ^ (10 : ℕ)) hq hX s
        (2 + Complex.I * (t : ℂ))
      linear_combination -((Detector.truncatedIdealMoebius F U n : ℂ) * ω n *
        Complex.Gamma (2 + Complex.I * (t : ℂ))) * he
    rw [hp, integral_const_mul]
    unfold Detector.smoothedDetectorSummand
    rw [if_pos hn]
    have hi := detector_sz_exp_inversion ((Ideal.absNorm n : ℝ) / U ^ (10 : ℕ)) (div_pos hq hX)
    rw [← neg_div] at hi
    rw [hi]
    ring
  · simp [Detector.smoothedDetectorSummand, mellin_profile, mellin_coefficient, hn]

theorem detector_sz_mellin_identity
    (F : Type) [Field F] [NumberField F]
    (htc : NumberField.IsTotallyComplex F)
    (U : ℝ) (hU : 2 ≤ U) (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (ω : RayClassCharacter F m) (hω : ω.IsPrimitive)
    (s : ℂ) (hsLower : (249 / 250 : ℝ) ≤ s.re) (hsUpper : s.re ≤ 1) :
    Summable (fun n : Ideal (𝓞 F) => ‖Detector.smoothedDetectorSummand F ω U s n‖) ∧
      Integrable (Detector.initialMellinIntegrand F htc m hm ω hω U s) volume ∧
      Detector.smoothedDetector F ω U s =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ, Detector.initialMellinIntegrand F htc m hm ω hω U s t := by
  classical
  letI := mellin_ideals_countable F
  have hs2 : 1 < (s + 2).re := by simp only [Complex.add_re, Complex.natCast_re]; norm_num at *; linarith
  have hc : Summable (mellin_coefficient F ω U (s + 2)) :=
    (Detector.idealLSeries_mul_truncatedInverse F m hm ω hω U hU (s + 2) hs2).1
  have hcn := hc.norm
  have hg : Integrable (fun t : ℝ => ‖Complex.Gamma (2 + Complex.I * (t : ℂ))‖) := by
    simpa [mul_comm] using (detector_sz_exp_inversion_integrable 1 (by norm_num)).norm
  have hp := mellin_profile_integrable F ω U hU s
  have hn : Summable (fun n : Ideal (𝓞 F) => ∫ t : ℝ, ‖mellin_profile F ω U s n t‖) := by
    have he (n : Ideal (𝓞 F)) :
        (∫ t : ℝ, ‖mellin_profile F ω U s n t‖) =
        ((∫ t : ℝ, ‖Complex.Gamma (2 + Complex.I * (t : ℂ))‖) * U ^ (20 : ℕ)) *
          ‖mellin_coefficient F ω U (s + 2) n‖ := by
      simp_rw [mellin_profile_norm F ω U hU s n]
      rw [integral_mul_const, integral_mul_const]
    simp_rw [he]
    exact hcn.mul_left _
  have ha : Summable (fun n : Ideal (𝓞 F) => ‖Detector.smoothedDetectorSummand F ω U s n‖) := by
    apply (hn.mul_left ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖).of_nonneg_of_le
      (fun n => norm_nonneg _)
    intro n
    rw [mellin_profile_inversion F ω U hU s n, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
  have hpoint (t : ℝ) : (∑' n : Ideal (𝓞 F), mellin_profile F ω U s n t) =
      Detector.initialMellinIntegrand F htc m hm ω hω U s t := by
    let z : ℂ := 2 + Complex.I * (t : ℂ)
    have hw : 1 < (s + z).re := by dsimp [z]; simp only [Complex.add_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.natCast_re, mul_zero,
      zero_mul, sub_zero, add_zero]; linarith
    have hsum := (Detector.idealLSeries_mul_truncatedInverse F m hm ω hω U hU (s + z) hw).2
    have he := (hsum.mul_left (Complex.Gamma z * ((U ^ (10 : ℕ) : ℝ) : ℂ) ^ z)).tsum_eq
    change (∑' n : Ideal (𝓞 F),
      (Complex.Gamma z * ((U ^ (10 : ℕ) : ℝ) : ℂ) ^ z) * mellin_coefficient F ω U (s + z) n) = _
    unfold mellin_coefficient
    rw [he]
    dsimp only [Detector.initialMellinIntegrand]
    rw [mellin_canonical_series F htc m hm ω hω (s + z) hw]
    ring
  have hint : Integrable (fun t : ℝ => ∑' n : Ideal (𝓞 F), mellin_profile F ω U s n t) := by
    apply (hg.mul_const (U ^ (20 : ℕ) * ∑' n : Ideal (𝓞 F),
      ‖mellin_coefficient F ω U (s + 2) n‖)).mono'
      (AEStronglyMeasurable.tsum fun n => (hp n).aestronglyMeasurable)
    filter_upwards [] with t
    have hnorm : Summable (fun n : Ideal (𝓞 F) => ‖mellin_profile F ω U s n t‖) := by
      simp_rw [mellin_profile_norm F ω U hU s]
      exact hcn.mul_left _
    calc
      _ ≤ ∑' n : Ideal (𝓞 F), ‖mellin_profile F ω U s n t‖ := norm_tsum_le_tsum_norm hnorm
      _ = _ := by simp_rw [mellin_profile_norm F ω U hU s]; rw [tsum_mul_left]; ring
  refine ⟨ha, ?_, ?_⟩
  · simpa only [hpoint] using hint
  · unfold Detector.smoothedDetector
    simp_rw [mellin_profile_inversion F ω U hU s]
    rw [tsum_mul_left, integral_tsum_of_summable_integral_norm hp hn]
    simp only [hpoint]

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.TruncatedIdealInverseBounds
section






open scoped NumberField

namespace DedekindZetaZeroFree.Detector

theorem truncatedIdealInverse_bound (F : Type) [Field F] [NumberField F] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (U : ℝ), 2 ≤ U →
      ∀ (m : Ideal (𝓞 F)), m ≠ ⊥ →
      ∀ (ω : RayClassCharacter F m), ω.IsPrimitive →
      ∀ (s : ℂ), (1 / 2 : ℝ) ≤ s.re →
        ‖truncatedIdealInverse F ω U s‖ ≤ C * U := by
  classical
  obtain ⟨C, hC, hbound⟩ := ideal_norm_summation_bounds F
  refine ⟨C, hC, ?_⟩
  intro U hU m hm ω hω s hs
  have hU0 : 0 ≤ U := by linarith
  have hU2 : 1 ≤ U ^ (2 : ℕ) := by nlinarith
  let t := (ideals_bounded_norm_finite F (U ^ (2 : ℕ))).toFinset
  let f : Ideal (𝓞 F) → ℂ := fun d =>
    if d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ U ^ (2 : ℕ) then
      (idealMoebius F d : ℂ) * ω d * (Ideal.absNorm d : ℂ) ^ (-s) else 0
  let g : Ideal (𝓞 F) → ℝ := fun d =>
    if d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ U ^ (2 : ℕ) then
      (Ideal.absNorm d : ℝ) ^ (-(1 / 2 : ℝ)) else 0
  have hf : Function.support f ⊆ (t : Set (Ideal (𝓞 F))) := by
    intro d hd
    simp only [t, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    by_contra h
    have h' : ¬ (d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ U ^ (2 : ℕ)) := by
      simpa only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_setOf_eq] using h
    exact hd (by simp [f, h'])
  have hg : Function.support g ⊆ (t : Set (Ideal (𝓞 F))) := by
    intro d hd
    simp only [t, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    by_contra h
    have h' : ¬ (d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ U ^ (2 : ℕ)) := by
      simpa only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_setOf_eq] using h
    exact hd (by simp [g, h'])
  have hterm (d : Ideal (𝓞 F)) : ‖f d‖ ≤ g d := by
    by_cases hd : d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ U ^ (2 : ℕ)
    · have hn : 0 < Ideal.absNorm d :=
        Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hd.1)
      have hn1 : 1 ≤ (Ideal.absNorm d : ℝ) := by exact_mod_cast hn
      have hμ : ‖(idealMoebius F d : ℂ)‖ ≤ 1 := by
        unfold idealMoebius UniqueFactorizationMonoid.moebius
        split <;> simp [Int.cast_pow]
      have hωnorm := RayUnitary.ray_character_norm_le_one F m hm ω d
      have hprod : ‖(idealMoebius F d : ℂ)‖ * ‖ω d‖ ≤ 1 := by
        nlinarith [norm_nonneg (idealMoebius F d : ℂ), norm_nonneg (ω d)]
      simp only [f, g, if_pos hd, norm_mul,
        Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
      calc
        ‖(idealMoebius F d : ℂ)‖ * ‖ω d‖ * (Ideal.absNorm d : ℝ) ^ (-s.re)
            ≤ (Ideal.absNorm d : ℝ) ^ (-s.re) := by
          simpa using mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg (by positivity) _)
        _ ≤ (Ideal.absNorm d : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    · simp [f, g, hd]
  have hsqrt : (U ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = U := by
    rw [← Real.rpow_natCast_mul hU0]
    norm_num
  calc
    ‖truncatedIdealInverse F ω U s‖ = ‖∑ d ∈ t, f d‖ := by
      exact congrArg norm (finsum_eq_sum_of_support_subset f hf)
    _ ≤ ∑ d ∈ t, ‖f d‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ t, g d := Finset.sum_le_sum (fun d _ => hterm d)
    _ = ∑ᶠ d, g d := (finsum_eq_sum_of_support_subset g hg).symm
    _ ≤ C * U := by simpa only [hsqrt] using (hbound (U ^ (2 : ℕ)) hU2).2

end DedekindZetaZeroFree.Detector

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.ShiftedMellinEstimate
section









namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField Classical

open MeasureTheory Detector

private lemma shifted_inverse_entire
    (F : Type) [Field F] [NumberField F] {m : Ideal (𝓞 F)}
    (ω : RayClassCharacter F m) (U : ℝ) :
    Differentiable ℂ (Detector.truncatedIdealInverse F ω U) := by
  classical
  let t := (ideals_bounded_norm_finite F (U ^ (2 : ℕ))).toFinset
  have he (s : ℂ) : Detector.truncatedIdealInverse F ω U s =
      ∑ d ∈ t, if d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ U ^ (2 : ℕ) then
        (idealMoebius F d : ℂ) * ω d * (Ideal.absNorm d : ℂ) ^ (-s) else 0 := by
    apply finsum_eq_sum_of_support_subset
    intro d hd
    simp only [t, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    by_contra hn
    have hn' : ¬ (d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ U ^ (2 : ℕ)) := by
      simpa only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_setOf_eq] using hn
    exact hd (by simp [hn'])
  rw [show Detector.truncatedIdealInverse F ω U = _ from funext he]
  apply Differentiable.fun_sum
  intro d hd
  by_cases hn : d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ U ^ (2 : ℕ)
  · simp only [if_pos hn]
    apply Differentiable.const_mul
    apply Differentiable.const_cpow differentiable_id.neg
    left
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr hn.1
  · simp only [if_neg hn]
    exact differentiable_const _

theorem detector_sz_shifted_estimate
    (F : Type) [Field F] [NumberField F]
    (htc : NumberField.IsTotallyComplex F) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    let A_F : ℝ := (detector_convexity_bridge F htc C₀ hC₀).choose
    (∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ U : ℝ, 2 ≤ U →
      ∀ (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥),
      ∀ (ω : RayClassCharacter F 𝔪) (hω : ω.IsPrimitive), ¬ ω.IsPrincipal →
        (Ideal.absNorm 𝔪 : ℝ) ≤ C₀ * U →
        ∀ β γ : ℝ, 249 / 250 ≤ β → β ≤ 1 →
          Detector.canonicalRayHeckeL F htc 𝔪 hm ω hω
            ((β : ℂ) + Complex.I * (γ : ℂ)) = 0 →
          ‖Detector.smoothedDetector F ω U ((β : ℂ) + Complex.I * (γ : ℂ))‖ ≤
            C_ε * U ^ (10 * (1 / 2 - β) + 3 / 2 + ε) * (2 + |γ|) ^ A_F) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < min (1 / 10) (1 / (A_F + 1)) →
      ∃ C : ℝ, 0 < C ∧
        ∀ U : ℝ, 2 ≤ U →
        ∀ (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥),
        ∀ (ω : RayClassCharacter F 𝔪) (hω : ω.IsPrimitive), ¬ ω.IsPrincipal →
          (Ideal.absNorm 𝔪 : ℝ) ≤ C₀ * U →
          ∀ β γ : ℝ, 249 / 250 ≤ β → β ≤ 1 →
            Detector.canonicalRayHeckeL F htc 𝔪 hm ω hω
              ((β : ℂ) + Complex.I * (γ : ℂ)) = 0 →
            |γ| ≤ 4 * U ^ ρ →
            ‖Detector.smoothedDetector F ω U ((β : ℂ) + Complex.I * (γ : ℂ))‖ ≤
              C * U ^ (-2 : ℝ)) := by
  dsimp only
  let A : ℝ := (detector_convexity_bridge F htc C₀ hC₀).choose
  have hA : 0 ≤ A := (detector_convexity_bridge F htc C₀ hC₀).choose_spec.1
  have hbridge := (detector_convexity_bridge F htc C₀ hC₀).choose_spec.2
  obtain ⟨D, hD, hd⟩ := Detector.truncatedIdealInverse_bound F
  obtain ⟨G, hG, hg⟩ := detector_sz_gamma_moments A hA
  have hfirst : ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ U : ℝ, 2 ≤ U →
      ∀ (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥),
      ∀ (ω : RayClassCharacter F 𝔪) (hω : ω.IsPrimitive), ¬ ω.IsPrincipal →
        (Ideal.absNorm 𝔪 : ℝ) ≤ C₀ * U →
        ∀ β γ : ℝ, 249 / 250 ≤ β → β ≤ 1 →
          Detector.canonicalRayHeckeL F htc 𝔪 hm ω hω
            ((β : ℂ) + Complex.I * (γ : ℂ)) = 0 →
          ‖Detector.smoothedDetector F ω U ((β : ℂ) + Complex.I * (γ : ℂ))‖ ≤
            C_ε * U ^ (10 * (1 / 2 - β) + 3 / 2 + ε) * (2 + |γ|) ^ A := by
    intro ε hε
    obtain ⟨K, hK, hk⟩ := hbridge ε hε
    refine ⟨(1 / (2 * Real.pi)) * D * K * G, by positivity, ?_⟩
    intro U hU m hm ω hω hn hnorm β γ hβ hβ1 hz
    have hUp : 0 < U := by linarith
    let s : ℂ := (β : ℂ) + Complex.I * (γ : ℂ)
    let a : ℝ := 1 / 2 - β
    let X : ℝ := U ^ (10 : ℕ)
    let L := Detector.canonicalRayHeckeL F htc m hm ω hω
    let f : ℂ → ℂ := fun v => L (s + v) * Detector.truncatedIdealInverse F ω U (s + v)
    have hsre : s.re = β := by simp [s]
    have hsim : s.im = γ := by simp [s]
    have ha : a ∈ Set.Icc (-1 / 2 : ℝ) (-124 / 250 : ℝ) := by
      constructor <;> dsimp [a] <;> linarith
    have hXp : 0 < X := by dsimp [X]; positivity
    have hL : L = (nonprincipalRayHeckeData F htc m hm ω hω hn).L := by
      simp [L, Detector.canonicalRayHeckeL, hn]
    have hf : DifferentiableOn ℂ f {v : ℂ | (-3 / 4 : ℝ) < v.re} := by
      apply DifferentiableOn.mul
      · rw [hL]
        apply (nonprincipalRayHeckeData F htc m hm ω hω hn).L_holo.comp
          ((differentiable_const s).add differentiable_id).differentiableOn
        intro v hv
        change 0 < (s + v).re
        rw [Complex.add_re, hsre]
        dsimp at hv
        linarith
      · exact ((shifted_inverse_entire F ω U).comp
          ((differentiable_const s).add differentiable_id)).differentiableOn
    have hf0 : f 0 = 0 := by simp [f, L, s, hz]
    have hbound (σ : ℝ) (hσ : σ ∈ Set.Icc a 2) (t : ℝ) :
        ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          (D * K * U ^ (3 / 2 + ε)) * (2 + |γ + t|) ^ A := by
      have hre : (s + ((σ : ℂ) + (t : ℂ) * Complex.I)).re = β + σ := by
        simp [hsre]
      have him : (s + ((σ : ℂ) + (t : ℂ) * Complex.I)).im = γ + t := by
        simp [hsim]
      have hr : 1 / 2 ≤ β + σ := by dsimp [a] at hσ; linarith [hσ.1]
      have hkl := (hk U hU m hm ω hω hnorm _ (by rw [hre]; linarith)
        (by rw [hre]; linarith [hσ.2])).1 hn
          (nonprincipalRayHeckeData F htc m hm ω hω hn)
      rw [← hL, him] at hkl
      have hdl := hd U hU m hm ω hω _ (by rw [hre]; exact hr)
      calc
        _ = ‖L (s + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ *
          ‖Detector.truncatedIdealInverse F ω U (s + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ := norm_mul _ _
        _ ≤ (K * U ^ (1 / 2 + ε) * (2 + |γ + t|) ^ A) * (D * U) :=
          mul_le_mul hkl hdl (norm_nonneg _) (by positivity)
        _ = _ := by
          rw [show (3 / 2 : ℝ) + ε = (1 / 2 + ε) + 1 by ring,
            Real.rpow_add hUp (1 / 2 + ε) 1, Real.rpow_one]
          ring
    have hGrowth : ∃ M B : ℝ, 0 < M ∧ 0 ≤ B ∧
        ∀ σ ∈ Set.Icc a 2, ∀ t : ℝ,
          ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * (2 + |t|) ^ B := by
      refine ⟨D * K * U ^ (3 / 2 + ε) * (2 + |γ|) ^ A, A, by positivity, hA, ?_⟩
      intro σ hσ t
      have ht : 2 + |γ + t| ≤ (2 + |γ|) * (2 + |t|) := by
        nlinarith [abs_add_le γ t, abs_nonneg γ, abs_nonneg t,
          mul_nonneg (abs_nonneg γ) (abs_nonneg t)]
      calc
        _ ≤ (D * K * U ^ (3 / 2 + ε)) * (2 + |γ + t|) ^ A := hbound σ hσ t
        _ ≤ (D * K * U ^ (3 / 2 + ε)) * ((2 + |γ|) * (2 + |t|)) ^ A := by
          gcongr
        _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
    obtain ⟨hia, hi2, heq⟩ := gamma_zero_shift a X f ha hXp hf hf0 hGrowth
    have hmell := (detector_sz_mellin_identity F htc U hU m hm ω hω s
      (by rw [hsre]; exact hβ) (by rw [hsre]; exact hβ1)).2.2
    have hinitial (t : ℝ) : Detector.initialMellinIntegrand F htc m hm ω hω U s t =
        Complex.Gamma (2 + (t : ℂ) * Complex.I) * f (2 + (t : ℂ) * Complex.I) *
          (X : ℂ) ^ (2 + (t : ℂ) * Complex.I) := by
      dsimp [Detector.initialMellinIntegrand, f, L, X]
      rw [mul_comm Complex.I (t : ℂ)]
      ring
    rw [show Detector.initialMellinIntegrand F htc m hm ω hω U s = _ from funext hinitial,
      heq] at hmell
    obtain ⟨hgi, hgb⟩ := hg a (Or.inl (by simpa only [neg_div] using ha)) γ
    have hmajor (t : ℝ) :
        ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) *
          f ((a : ℂ) + (t : ℂ) * Complex.I) *
          (X : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (X ^ a * (D * K * U ^ (3 / 2 + ε))) *
          (‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |γ + t|) ^ A) := by
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hXp]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
      calc
        _ ≤ ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ *
          ((D * K * U ^ (3 / 2 + ε)) * (2 + |γ + t|) ^ A) * X ^ a := by
          gcongr
          exact hbound a ⟨le_rfl, by linarith [ha.2]⟩ t
        _ = _ := by ring
    calc
      ‖Detector.smoothedDetector F ω U s‖ = (1 / (2 * Real.pi)) *
          ‖∫ t : ℝ, Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) *
            f ((a : ℂ) + (t : ℂ) * Complex.I) *
            (X : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)‖ := by
        rw [hmell, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
      _ ≤ (1 / (2 * Real.pi)) *
          ((X ^ a * (D * K * U ^ (3 / 2 + ε))) * (G * (2 + |γ|) ^ A)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ ≤ ∫ t : ℝ, ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) *
              f ((a : ℂ) + (t : ℂ) * Complex.I) *
              (X : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t : ℝ, (X ^ a * (D * K * U ^ (3 / 2 + ε))) *
              (‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |γ + t|) ^ A) :=
            integral_mono hia.norm (hgi.const_mul _) hmajor
          _ = (X ^ a * (D * K * U ^ (3 / 2 + ε))) *
              (∫ t : ℝ, ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |γ + t|) ^ A) :=
            integral_const_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hgb (by positivity)
      _ = _ := by
        dsimp [X, a]
        rw [← Real.rpow_natCast_mul hUp.le]
        rw [show 10 * (1 / 2 - β) + 3 / 2 + ε =
          10 * (1 / 2 - β) + (3 / 2 + ε) by ring,
          Real.rpow_add hUp (10 * (1 / 2 - β)) (3 / 2 + ε)]
        norm_num only [Nat.cast_ofNat]
        ring
  refine ⟨hfirst, ?_⟩
  intro ρ hρ hρlt
  obtain ⟨C, hC, hc⟩ := hfirst (1 / 4) (by norm_num)
  refine ⟨C * 6 ^ A, by positivity, ?_⟩
  intro U hU m hm ω hω hn hnorm β γ hβ hβ1 hz hγ
  have hUp : 0 < U := by linarith
  have hU1 : 1 ≤ U := by linarith
  have hUr : 1 ≤ U ^ ρ := Real.one_le_rpow hU1 hρ.le
  have hAr : A * ρ < 1 := by
    have hlt := lt_of_lt_of_le hρlt (min_le_right _ _)
    have hp : 0 < A + 1 := by linarith
    have hh := (lt_div_iff₀ hp).mp hlt
    nlinarith
  have ht : (2 + |γ|) ^ A ≤ 6 ^ A * U ^ (A * ρ) := by
    calc
      _ ≤ (6 * U ^ ρ) ^ A := Real.rpow_le_rpow (by positivity) (by linarith) hA
      _ = 6 ^ A * U ^ (ρ * A) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (by positivity),
          ← Real.rpow_mul hUp.le]
      _ = _ := by rw [mul_comm ρ A]
  calc
    _ ≤ C * U ^ (10 * (1 / 2 - β) + 3 / 2 + 1 / 4) * (2 + |γ|) ^ A :=
      hc U hU m hm ω hω hn hnorm β γ hβ hβ1 hz
    _ ≤ C * U ^ (10 * (1 / 2 - β) + 3 / 2 + 1 / 4) * (6 ^ A * U ^ (A * ρ)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = (C * 6 ^ A) * U ^ ((10 * (1 / 2 - β) + 3 / 2 + 1 / 4) + A * ρ) := by
      rw [Real.rpow_add hUp (10 * (1 / 2 - β) + 3 / 2 + 1 / 4) (A * ρ)]
      ring
    _ ≤ (C * 6 ^ A) * U ^ (-2 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hU1
      linarith

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.ExceptionalZeros.DyadicMassLowerBound
section







namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField BigOperators Classical

private theorem fixed_mass_presentation_eq
    (F : Type) [Field F] [NumberField F] (m : Ideal (𝓞 F))
    (ω : RayClassCharacter F m) (P Q : NonprincipalRayHeckeData F m ω)
    (s : ℂ) (hs : 0 < s.re) : P.L s = Q.L s := by
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hc : IsPreconnected {z : ℂ | 0 < z.re} :=
    (convex_halfSpace_gt (show IsLinearMap ℝ Complex.re from Complex.reLm.isLinear) 0).isPreconnected
  have hev : P.L =ᶠ[nhds (2 : ℂ)] Q.L := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
    exact (P.series z hz).unique (Q.series z hz)
  exact (P.L_holo.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (Q.L_holo.analyticOnNhd ho) hc (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num) hev hs

private theorem fixed_mass_summand_bound
    (F : Type) [Field F] [NumberField F] (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (ω : RayClassCharacter F m) (U β γ : ℝ) (n : Ideal (𝓞 F)) (hn : n ≠ ⊥) :
    ‖Detector.smoothedDetectorSummand F ω U ((β : ℂ) + Complex.I * (γ : ℂ)) n‖ ≤
      |Detector.truncatedIdealMoebius F U n| * (Ideal.absNorm n : ℝ) ^ (-β) *
        Real.exp (-(Ideal.absNorm n : ℝ) / U ^ 10) := by
  have hnpos : 0 < Ideal.absNorm n :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hn)
  have hw := RayUnitary.ray_character_norm_le_one F m hm ω n
  simp only [Detector.smoothedDetectorSummand, if_pos hn, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hnpos,
    Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero,
    zero_add, add_zero, abs_of_pos (Real.exp_pos _)]
  simp only [zero_mul, add_zero]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.exp_pos _).le

private theorem fixed_mass_cover_bound
    (F : Type) [Field F] [NumberField F] (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (ω : RayClassCharacter F m) (U β γ : ℝ) (hU : 2 ≤ U) (hβ : 249 / 250 ≤ β)
    (hsmall : ‖Detector.smoothedDetector F ω U ((β : ℂ) + Complex.I * (γ : ℂ))‖ ≤ 1 / 8)
    (htail : |Detector.idealDampedTail F (Detector.truncatedIdealMoebius F) U β| < 1 / 8)
    (hunit : 3 / 4 ≤ Real.exp (-1 / U ^ 10)) :
    (1 / 2 : ℝ) ≤
      ‖∑ n ∈ (Detector.ideals_bounded_norm_finite F
          ((2 : ℝ) ^ detector_sz_dyadicUpper U)).toFinset.filter
          (fun n => (2 : ℝ) ^ detector_sz_dyadicLower U < (Ideal.absNorm n : ℝ)),
        (Detector.truncatedIdealMoebius F U n : ℂ) * ω n *
          (Ideal.absNorm n : ℂ) ^ (-(β : ℂ) - Complex.I * (γ : ℂ)) *
          (Real.exp (-(Ideal.absNorm n : ℝ) / U ^ 10) : ℂ)‖ := by
  let K := (Detector.ideals_bounded_norm_finite F
    ((2 : ℝ) ^ detector_sz_dyadicUpper U)).toFinset
  let f := Detector.smoothedDetectorSummand F ω U ((β : ℂ) + Complex.I * (γ : ℂ))
  let t : Ideal (𝓞 F) → ℂ := fun n => if n ∈ K then 0 else f n
  let b : Ideal (𝓞 F) → ℝ := fun n =>
    if n ≠ ⊥ ∧ U ^ 11 < (Ideal.absNorm n : ℝ) then
      |Detector.truncatedIdealMoebius F U n| * (Ideal.absNorm n : ℝ) ^ (-β) *
        Real.exp (-(Ideal.absNorm n : ℝ) / U ^ 10) else 0
  have hK (n : Ideal (𝓞 F)) : n ∈ K ↔ n ≠ ⊥ ∧
      (Ideal.absNorm n : ℝ) ≤ (2 : ℝ) ^ detector_sz_dyadicUpper U :=
    Set.Finite.mem_toFinset _
  have hc := detector_sz_dyadic_cover U hU
  have hb : Summable b := Detector.ideal_damped_tail_summable F
    (Detector.truncatedIdealMoebius F) (Detector.truncatedIdealMoebius_abs_le F) U β hU (by convert hβ using 1 <;> norm_num)
  have htb (n : Ideal (𝓞 F)) : ‖t n‖ ≤ b n := by
    by_cases hnK : n ∈ K
    · simp only [t, if_pos hnK, norm_zero]
      dsimp [b]; split_ifs <;> positivity
    · by_cases hn : n = ⊥
      · simp [t, hnK, f, hn, Detector.smoothedDetectorSummand, b]
      · have hnorm : (2 : ℝ) ^ detector_sz_dyadicUpper U < (Ideal.absNorm n : ℝ) := by
          by_contra H
          exact hnK ((hK n).2 ⟨hn, le_of_not_gt H⟩)
        have hgt := lt_of_le_of_lt hc.2.2.2.1.2 hnorm
        have hcond : n ≠ ⊥ ∧ U ^ 11 < (Ideal.absNorm n : ℝ) := ⟨hn, hgt⟩
        simp only [t, if_neg hnK, b, if_pos hcond]
        exact fixed_mass_summand_bound F m hm ω U β γ n hn
  have ht : Summable t := hb.of_norm_bounded htb
  have htn : Summable (fun n => ‖t n‖) := summable_norm_iff.mpr ht
  have htbound : ‖∑' n, t n‖ < 1 / 8 := by
    calc
      _ ≤ ∑' n, ‖t n‖ := norm_tsum_le_tsum_norm htn
      _ ≤ ∑' n, b n := htn.tsum_le_tsum htb hb
      _ ≤ |Detector.idealDampedTail F (Detector.truncatedIdealMoebius F) U β| := le_abs_self _
      _ < 1 / 8 := htail
  have hfin : Summable (fun n => if n ∈ K then f n else 0) :=
    summable_of_ne_finset_zero (s := K) (by intro n hn; simp [hn])
  have hdecomp : (∑ n ∈ K, f n) + (∑' n, t n) =
      Detector.smoothedDetector F ω U ((β : ℂ) + Complex.I * (γ : ℂ)) := by
    have hfinsum : (∑' n, if n ∈ K then f n else 0) = ∑ n ∈ K, f n := by
      rw [tsum_eq_sum (s := K) (by intro n hn; simp [hn])]
      exact Finset.sum_congr rfl (fun n hn => if_pos hn)
    rw [← hfinsum, ← hfin.tsum_add ht]
    have heq : (fun n => (if n ∈ K then f n else 0) + t n) = f := by
      funext n; dsimp [t]; split_ifs <;> simp
    rw [heq]
    rfl
  have htopK : (⊤ : Ideal (𝓞 F)) ∈ K := (hK _).2
    ⟨top_ne_bot, by simpa only [Ideal.absNorm_top, Nat.cast_one] using
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : 1 ≤ (2 : ℝ) ^ detector_sz_dyadicUpper U)⟩
  have htoplow : ¬ (2 : ℝ) ^ detector_sz_dyadicLower U <
      (Ideal.absNorm (⊤ : Ideal (𝓞 F)) : ℝ) := by
    simpa only [Ideal.absNorm_top, Nat.cast_one, not_lt] using
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : 1 ≤ (2 : ℝ) ^ detector_sz_dyadicLower U)
  have hlow : (∑ n ∈ K.filter (fun n => ¬ (2 : ℝ) ^ detector_sz_dyadicLower U <
      (Ideal.absNorm n : ℝ)), f n) = f ⊤ := by
    apply Finset.sum_eq_single ⊤
    · intro n hn hnt
      obtain ⟨hnK, hnlow⟩ := Finset.mem_filter.mp hn
      have hn0 := ((hK n).1 hnK).1
      have hn1 : 1 < (Ideal.absNorm n : ℝ) := by
        have hp := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hn0)
        have hne : Ideal.absNorm n ≠ 1 := fun H => hnt (Ideal.absNorm_eq_one_iff.mp H)
        exact_mod_cast (show 1 < Ideal.absNorm n by omega)
      have hz := Detector.truncatedIdealMoebius_eq_zero F U hU n hn0 hn1
        ((le_of_not_gt hnlow).trans hc.2.2.1.1)
      simp [f, Detector.smoothedDetectorSummand, hn0, hz]
    · intro H
      exact (H (Finset.mem_filter.mpr ⟨htopK, htoplow⟩)).elim
  have htop : f ⊤ = (Real.exp (-1 / U ^ 10) : ℂ) := by
    simp [f, Detector.smoothedDetectorSummand, Detector.truncatedIdealMoebius_top F U hU,
      ω.map_top', top_ne_bot, neg_div]
  have hband : (∑ n ∈ K.filter (fun n => (2 : ℝ) ^ detector_sz_dyadicLower U <
      (Ideal.absNorm n : ℝ)), f n) =
      ∑ n ∈ K.filter (fun n => (2 : ℝ) ^ detector_sz_dyadicLower U <
        (Ideal.absNorm n : ℝ)),
        (Detector.truncatedIdealMoebius F U n : ℂ) * ω n *
          (Ideal.absNorm n : ℂ) ^ (-(β : ℂ) - Complex.I * (γ : ℂ)) *
          (Real.exp (-(Ideal.absNorm n : ℝ) / U ^ 10) : ℂ) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 := ((hK n).1 (Finset.mem_filter.mp hn).1).1
    simp only [f, Detector.smoothedDetectorSummand, if_pos hn0, neg_add_rev, sub_eq_add_neg]
    rw [add_comm (-(Complex.I * (γ : ℂ))) (-(β : ℂ))]
  have hpart := Finset.sum_filter_add_sum_filter_not K
    (fun n => (2 : ℝ) ^ detector_sz_dyadicLower U < (Ideal.absNorm n : ℝ)) f
  rw [hlow, htop] at hpart
  rw [← hpart] at hdecomp
  have he : (Real.exp (-1 / U ^ 10) : ℂ) =
      Detector.smoothedDetector F ω U ((β : ℂ) + Complex.I * (γ : ℂ)) -
        (∑ n ∈ K.filter (fun n => (2 : ℝ) ^ detector_sz_dyadicLower U <
          (Ideal.absNorm n : ℝ)), f n) - (∑' n, t n) := by
    linear_combination hdecomp
  have hn := norm_sub_le
    (Detector.smoothedDetector F ω U ((β : ℂ) + Complex.I * (γ : ℂ)) -
      (∑ n ∈ K.filter (fun n => (2 : ℝ) ^ detector_sz_dyadicLower U <
        (Ideal.absNorm n : ℝ)), f n)) (∑' n, t n)
  rw [← he] at hn
  have hn2 := norm_sub_le
    (Detector.smoothedDetector F ω U ((β : ℂ) + Complex.I * (γ : ℂ)))
    (∑ n ∈ K.filter (fun n => (2 : ℝ) ^ detector_sz_dyadicLower U <
      (Ideal.absNorm n : ℝ)), f n)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hn
  rw [hband] at hn hn2
  change (1 / 2 : ℝ) ≤ ‖∑ n ∈ K.filter (fun n =>
    (2 : ℝ) ^ detector_sz_dyadicLower U < (Ideal.absNorm n : ℝ)),
      (Detector.truncatedIdealMoebius F U n : ℂ) * ω n *
        (Ideal.absNorm n : ℂ) ^ (-(β : ℂ) - Complex.I * (γ : ℂ)) *
        (Real.exp (-(Ideal.absNorm n : ℝ) / U ^ 10) : ℂ)‖
  linarith

theorem detector_sz_dyadic_mass_at_bridge
    (F : Type) [Field F] [NumberField F]
    (htc : NumberField.IsTotallyComplex F) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    let A_F : ℝ := (detector_convexity_bridge F htc C₀ hC₀).choose
    ∀ ρ : ℝ, 0 < ρ → ρ < min (1 / 10) (1 / (A_F + 1)) →
      ∃ U₀ : ℝ, 2 ≤ U₀ ∧
        ∀ U : ℝ, U₀ ≤ U →
          ∀ (𝔪 : Ideal (𝓞 F)), 𝔪 ≠ ⊥ →
            (Ideal.absNorm 𝔪 : ℝ) ≤ C₀ * U →
            ∀ ω : RayClassCharacter F 𝔪, ω.IsPrimitive → ¬ ω.IsPrincipal →
              ∀ D : NonprincipalRayHeckeData F 𝔪 ω,
                ∀ β γ : ℝ, β ∈ Set.Icc (249 / 250) 1 →
                  |γ| ≤ 4 * U ^ ρ →
                  D.L ((β : ℂ) + Complex.I * (γ : ℂ)) = 0 →
                  (1 / 2 : ℝ) ≤
                    ‖∑ n ∈ (Detector.ideals_bounded_norm_finite F
                        ((2 : ℝ) ^ detector_sz_dyadicUpper U)).toFinset.filter
                        (fun n => (2 : ℝ) ^ detector_sz_dyadicLower U <
                          (Ideal.absNorm n : ℝ)),
                      (Detector.truncatedIdealMoebius F U n : ℂ) * ω n *
                        (Ideal.absNorm n : ℂ) ^
                          (-(β : ℂ) - Complex.I * (γ : ℂ)) *
                        (Real.exp (-(Ideal.absNorm n : ℝ) / U ^ 10) : ℂ)‖ := by
  dsimp only
  intro ρ hρ hρupper
  obtain ⟨C, hC, hbound⟩ :=
    (detector_sz_shifted_estimate F htc C₀ hC₀).2 ρ hρ hρupper
  obtain ⟨X₀, hX₀, htail⟩ :=
    Detector.truncatedIdealMoebius_tail_uniform F (1 / 8) (by norm_num)
  have hlim : Filter.Tendsto (fun U : ℝ => C * U ^ (-2 : ℝ))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2))
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  refine ⟨max X₀ X₁, hX₀.trans (le_max_left _ _), ?_⟩
  intro U hU m hm hmnorm ω hω hnp D β γ hβ hγ hzero
  have hUX₀ : X₀ ≤ U := (le_max_left _ _).trans hU
  have hU2 : 2 ≤ U := hX₀.trans hUX₀
  have hsre : ((β : ℂ) + Complex.I * (γ : ℂ)).re = β := by simp
  have hcanonical : Detector.canonicalRayHeckeL F htc m hm ω hω
      ((β : ℂ) + Complex.I * (γ : ℂ)) = 0 := by
    rw [Detector.canonicalRayHeckeL, dif_neg hnp]
    rw [fixed_mass_presentation_eq F m ω
      (nonprincipalRayHeckeData F htc m hm ω hω hnp) D
      ((β : ℂ) + Complex.I * (γ : ℂ)) (by rw [hsre]; linarith [hβ.1])]
    exact hzero
  have hsmall := (hbound U hU2 m hm ω hω hnp hmnorm β γ hβ.1 hβ.2
    hcanonical hγ).trans (le_of_lt (hX₁ U ((le_max_right _ _).trans hU)))
  have htailU := htail U hUX₀ β (by convert hβ.1 using 1 <;> norm_num)
  have hunit : 3 / 4 ≤ Real.exp (-1 / U ^ 10) := by
    have hp : (4 : ℝ) ≤ U ^ (10 : ℕ) := by
      calc
        4 ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
        _ ≤ U ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) hU2 _
    have hdiv : 1 / U ^ (10 : ℕ) ≤ (1 / 4 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hp
    have hexp := Real.one_sub_le_exp_neg (1 / U ^ (10 : ℕ))
    rw [← neg_div] at hexp
    linarith
  exact fixed_mass_cover_bound F m hm ω U β γ hU2 hβ.1 hsmall htailU hunit

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.DyadicPrefixExtraction
section








namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField BigOperators Classical

private theorem prefix_max {ι : Type*} (S : Finset ι) (r : ι → ℝ) (a : ι → ℂ)
    (N T : ℝ) (hNT : N ≤ T) :
    ∃ y ∈ Set.Icc N T, ∀ z ∈ Set.Icc N T,
      ‖∑ i ∈ S.filter (fun i => r i ≤ z), a i‖ ≤
      ‖∑ i ∈ S.filter (fun i => r i ≤ y), a i‖ := by
  let Q : Set (Finset ι) := {q | ∃ y ∈ Set.Icc N T, q = S.filter (fun i => r i ≤ y)}
  have hQ : Q.Finite := by
    apply (S.powerset.finite_toSet).subset
    rintro q ⟨y, hy, rfl⟩
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hQne : Q.Nonempty := ⟨S.filter (fun i => r i ≤ N), N, ⟨le_rfl, hNT⟩, rfl⟩
  obtain ⟨q, ⟨y, hy, rfl⟩, hmax⟩ := Set.exists_max_image Q
    (fun q => ‖∑ i ∈ q, a i‖) hQ hQne
  exact ⟨y, hy, fun z hz => hmax _ ⟨z, hz, rfl⟩⟩

private theorem dyadic_partition {ι : Type*} (S : Finset ι) (r : ι → ℝ) (f : ι → ℂ)
    (l k : ℕ) (hlk : l ≤ k) :
    (∑ i ∈ S.filter (fun i => (2:ℝ)^l < r i ∧ r i ≤ (2:ℝ)^k), f i) =
    ∑ j ∈ Finset.Ico l k, ∑ i ∈ S.filter
      (fun i => (2:ℝ)^j < r i ∧ r i ≤ (2:ℝ)^(j+1)), f i := by
  induction k with
  | zero =>
    have : l = 0 := by omega
    subst l
    simp only [Finset.Ico_self, Finset.sum_empty]
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hi
    exact False.elim (not_lt_of_ge hhi hlo)
  | succ k ih =>
    by_cases heq : l = k+1
    · subst l
      simp only [Finset.Ico_self, Finset.sum_empty]
      apply Finset.sum_eq_zero
      intro i hi
      obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hi
      exact False.elim (not_lt_of_ge hhi hlo)
    have hl : l ≤ k := by omega
    rw [Finset.sum_Ico_succ_top hl, ← ih hl]
    have hp : (2:ℝ)^l ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) hl
    have hu : (2:ℝ)^k ≤ (2:ℝ)^(k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [← Finset.sum_union]
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hi, hlo, hhi⟩
        by_cases h : r i ≤ (2:ℝ)^k
        · exact Or.inl ⟨hi, hlo, h⟩
        · exact Or.inr ⟨hi, lt_of_not_ge h, hhi⟩
      · rintro (⟨hi, hlo, hhi⟩ | ⟨hi, hlo, hhi⟩)
        · exact ⟨hi, hlo, hhi.trans hu⟩
        · exact ⟨hi, lt_of_le_of_lt hp hlo, hhi⟩
    · apply Finset.disjoint_left.mpr
      intro i hi hj
      simp only [Finset.mem_filter] at hi hj
      exact (not_lt_of_ge hi.2.2) hj.2.1

private theorem cpow_weight (q β γ U : ℝ) (hq : 0 < q) :
    (q:ℂ)^ (-(β:ℂ) - Complex.I * (γ:ℂ)) * (Real.exp (-q/U^10):ℂ) =
      (q:ℂ)^ (-(249/250:ℂ) - Complex.I * (γ:ℂ)) *
        (detector_sz_normWeight U β q : ℂ) := by
  have hr : ((q.rpow (249 / 250 - β) : ℝ) : ℂ) =
      (q : ℂ) ^ ((249 / 250 - β : ℝ) : ℂ) := Complex.ofReal_cpow hq.le _
  rw [detector_sz_normWeight, Complex.ofReal_mul, hr]
  rw [← mul_assoc, ← Complex.cpow_add _ _ (by exact_mod_cast hq.ne')]
  congr 2
  push_cast
  ring

private theorem ideal_prefix_eq (F : Type) [Field F] [NumberField F]
    (K N T y : ℝ) (hy : y ≤ T) (hT : T ≤ K) :
    (((Detector.ideals_bounded_norm_finite F K).toFinset.filter
      (fun n => N < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ T)).filter
      (fun n => (Ideal.absNorm n : ℝ) ≤ y)) =
    (Detector.ideals_bounded_norm_finite F y).toFinset.filter
      (fun n => N < (Ideal.absNorm n : ℝ)) := by
  ext n
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨⟨hn, _⟩, hlo, _⟩, hhi⟩
    exact ⟨⟨hn, hhi⟩, hlo⟩
  · rintro ⟨⟨hn, hhi⟩, hlo⟩
    exact ⟨⟨⟨hn, hhi.trans (hy.trans hT)⟩, hlo, hhi.trans hy⟩, hhi⟩

theorem detector_sz_prefix_extraction (F : Type) [Field F] [NumberField F]
    (U β γ : ℝ) (b : Ideal (𝓞 F) → ℂ)
    (hU : 2 ≤ U) (hβ : 249 / 250 ≤ β)
    (hmass : (1 / 2 : ℝ) ≤
      ‖∑ n ∈ (Detector.ideals_bounded_norm_finite F
          ((2 : ℝ) ^ detector_sz_dyadicUpper U)).toFinset.filter
          (fun n => (2 : ℝ) ^ detector_sz_dyadicLower U < (Ideal.absNorm n : ℝ)),
        b n * (Ideal.absNorm n : ℂ) ^ (-(β : ℂ) - Complex.I * (γ : ℂ)) *
          (Real.exp (-(Ideal.absNorm n : ℝ) / U ^ 10) : ℂ)‖) :
    ∃ j ∈ detector_sz_dyadicIndices U,
      ∃ y ∈ Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)),
        1 / (32 * (1 + Real.log U)) ≤
          ‖∑ n ∈ (Detector.ideals_bounded_norm_finite F y).toFinset.filter
              (fun n => (2 : ℝ) ^ j < (Ideal.absNorm n : ℝ)),
            b n * (Ideal.absNorm n : ℂ) ^
              (-(249 / 250 : ℂ) - Complex.I * (γ : ℂ))‖ := by
  let K := (2:ℝ)^detector_sz_dyadicUpper U
  let S := (Detector.ideals_bounded_norm_finite F K).toFinset
  let r : Ideal (𝓞 F) → ℝ := fun n => (Ideal.absNorm n : ℝ)
  let a : Ideal (𝓞 F) → ℂ := fun n => b n * (Ideal.absNorm n : ℂ) ^
    (-(249/250:ℂ) - Complex.I * (γ:ℂ))
  let f : Ideal (𝓞 F) → ℂ := fun n => b n * (Ideal.absNorm n : ℂ) ^
    (-(β:ℂ) - Complex.I * (γ:ℂ)) * (Real.exp (-r n / U^10):ℂ)
  let J := detector_sz_dyadicIndices U
  let c := 1 / (32 * (1 + Real.log U))
  obtain ⟨hlk, hmem, _, _, _, _, hcard⟩ := detector_sz_dyadic_cover U hU
  have hlog : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
  have hc : 0 < c := by dsimp [c]; positivity
  by_contra hno
  have hblock : ∀ j ∈ J,
      ‖∑ n ∈ S.filter (fun n => (2:ℝ)^j < r n ∧ r n ≤ (2:ℝ)^(j+1)), f n‖ < c := by
    intro j hj
    have hjk : j+1 ≤ detector_sz_dyadicUpper U := by
      have := (hmem j).mp hj
      omega
    have hT : (2:ℝ)^(j+1) ≤ K := pow_le_pow_right₀ (by norm_num) hjk
    have hNT : (2:ℝ)^j ≤ (2:ℝ)^(j+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    let B := S.filter (fun n => (2:ℝ)^j < r n ∧ r n ≤ (2:ℝ)^(j+1))
    obtain ⟨y, hy, hmax⟩ := prefix_max B r a ((2:ℝ)^j) ((2:ℝ)^(j+1)) hNT
    have heq : B.filter (fun n => r n ≤ y) =
        (Detector.ideals_bounded_norm_finite F y).toFinset.filter
          (fun n => (2:ℝ)^j < r n) := ideal_prefix_eq F K _ _ y hy.2 hT
    have hsmall : ‖∑ n ∈ B.filter (fun n => r n ≤ y), a n‖ < c := by
      apply lt_of_not_ge
      intro h
      apply hno
      refine ⟨j, hj, y, hy, ?_⟩
      simpa only [heq] using h
    have hbound := detector_sz_normWeight_prefix_bound B r a U β
      ((2:ℝ)^j) ((2:ℝ)^(j+1))
      (‖∑ n ∈ B.filter (fun n => r n ≤ y), a n‖)
      hU hβ (one_le_pow₀ (by norm_num)) hNT
      (fun n hn => (Finset.mem_filter.mp hn).2) (norm_nonneg _) hmax
    have hident : (∑ n ∈ B, f n) =
        ∑ n ∈ B, a n * (detector_sz_normWeight U β (r n):ℂ) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hp : 0 < r n := lt_trans (by positivity) (Finset.mem_filter.mp hn).2.1
      have hw := cpow_weight (r n) β γ U hp
      simp only [r, Complex.ofReal_natCast] at hw
      dsimp [f, a, r]
      rw [mul_assoc, hw, ← mul_assoc]
    exact (hident ▸ hbound).trans_lt hsmall
  have hfilter : S.filter (fun n => (2:ℝ)^detector_sz_dyadicLower U < r n) =
      S.filter (fun n => (2:ℝ)^detector_sz_dyadicLower U < r n ∧ r n ≤ K) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hn, hlo⟩
      have hnk : n ≠ ⊥ ∧ r n ≤ K := by
        simpa only [S, Set.Finite.mem_toFinset, Set.mem_setOf_eq] using hn
      exact ⟨hn, hlo, hnk.2⟩
    · rintro ⟨hn, hlo, _⟩; exact ⟨hn, hlo⟩
  have hpart := dyadic_partition S r f (detector_sz_dyadicLower U)
    (detector_sz_dyadicUpper U) hlk.le
  have hmass' : (1/2:ℝ) ≤
      ‖∑ j ∈ J, ∑ n ∈ S.filter (fun n => (2:ℝ)^j < r n ∧ r n ≤ (2:ℝ)^(j+1)), f n‖ := by
    change (1/2:ℝ) ≤ ‖∑ j ∈ Finset.Ico (detector_sz_dyadicLower U)
      (detector_sz_dyadicUpper U), ∑ n ∈ S.filter
        (fun n => (2:ℝ)^j < r n ∧ r n ≤ (2:ℝ)^(j+1)), f n‖
    rw [← hpart]
    change (1/2:ℝ) ≤ ‖∑ n ∈ S.filter
      (fun n => (2:ℝ)^detector_sz_dyadicLower U < r n ∧ r n ≤ K), f n‖
    rw [← hfilter]
    exact hmass
  have hJ : J.Nonempty := by
    exact ⟨detector_sz_dyadicLower U, (hmem _).mpr ⟨le_rfl, hlk⟩⟩
  have hsum : (∑ j ∈ J,
      ‖∑ n ∈ S.filter (fun n => (2:ℝ)^j < r n ∧ r n ≤ (2:ℝ)^(j+1)), f n‖) <
      (J.card:ℝ) * c := by
    calc
      _ < ∑ j ∈ J, c := Finset.sum_lt_sum_of_nonempty hJ hblock
      _ = _ := by simp
  have hhalf : (J.card:ℝ) * c ≤ 1/2 := by
    dsimp [c]
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 32 * (1 + Real.log U))).mpr
    change (detector_sz_dyadicIndices U).card ≤ (1/2:ℝ) * (32 * (1 + Real.log U))
    nlinarith
  have hn := norm_sum_le J (fun j => ∑ n ∈ S.filter
    (fun n => (2:ℝ)^j < r n ∧ r n ≤ (2:ℝ)^(j+1)), f n)
  linarith

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.SmoothedZeroPrefixes
section








section

namespace DedekindZetaZeroFree.DetectorSmoothedZero

noncomputable section
open scoped NumberField

theorem zero_re_mem_Icc
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (ω : RayClassCharacter F 𝔪)
    (D : NonprincipalRayHeckeData F 𝔪 ω) (b β γ : ℝ) (hβ : b ≤ β)
    (hzero : D.L ((β : ℂ) + Complex.I * (γ : ℂ)) = 0) :
    β ∈ Set.Icc b 1 := by
  refine ⟨hβ, ?_⟩
  by_contra h
  have h : 1 < β := not_le.mp h
  have hs : 1 < ((β : ℂ) + Complex.I * (γ : ℂ)).re := by
    simpa using h
  have hne : D.L ((β : ℂ) + Complex.I * (γ : ℂ)) ≠ 0 := by
    rw [← HeckeLogProof.ray_exp_eulerLog 𝔪 h𝔪 ω D _ hs]
    exact Complex.exp_ne_zero _
  exact hne hzero

end
end DedekindZetaZeroFree.DetectorSmoothedZero

end

section

namespace DedekindZetaZeroFree.DetectorSmoothedZero

noncomputable section
open scoped NumberField BigOperators Classical

theorem uniform_prefix_of_mass
    (F : Type) [Field F] [NumberField F] (C₀ ρ U₀ : ℝ) (hU₀ : 2 ≤ U₀)
    (hmass : ∀ U : ℝ, U₀ ≤ U →
      ∀ (𝔪 : Ideal (𝓞 F)), 𝔪 ≠ ⊥ →
        (Ideal.absNorm 𝔪 : ℝ) ≤ C₀ * U →
        ∀ ω : RayClassCharacter F 𝔪, ω.IsPrimitive → ¬ ω.IsPrincipal →
          ∀ D : NonprincipalRayHeckeData F 𝔪 ω,
            ∀ β γ : ℝ, β ∈ Set.Icc (249 / 250) 1 →
              |γ| ≤ 4 * U ^ ρ →
              D.L ((β : ℂ) + Complex.I * (γ : ℂ)) = 0 →
              (1 / 2 : ℝ) ≤
                ‖∑ n ∈ (Detector.ideals_bounded_norm_finite F
                    ((2 : ℝ) ^ detector_sz_dyadicUpper U)).toFinset.filter
                    (fun n => (2 : ℝ) ^ detector_sz_dyadicLower U <
                      (Ideal.absNorm n : ℝ)),
                  (Detector.truncatedIdealMoebius F U n : ℂ) * ω n *
                    (Ideal.absNorm n : ℂ) ^
                      (-(β : ℂ) - Complex.I * (γ : ℂ)) *
                    (Real.exp (-(Ideal.absNorm n : ℝ) / U ^ 10) : ℂ)‖) :
    ∀ U : ℝ, U₀ ≤ U →
      ∀ (𝔪 : Ideal (𝓞 F)), 𝔪 ≠ ⊥ →
      ∀ (ω : RayClassCharacter F 𝔪), ω.IsPrimitive → ¬ ω.IsPrincipal →
        (Ideal.absNorm 𝔪 : ℝ) ≤ C₀ * U →
        ∀ (D : NonprincipalRayHeckeData F 𝔪 ω) (β γ : ℝ),
          β ∈ Set.Icc (249 / 250) 1 → |γ| ≤ 4 * U ^ ρ →
          D.L ((β : ℂ) + Complex.I * (γ : ℂ)) = 0 →
          ∃ j ∈ detector_sz_dyadicIndices U,
            U ^ 2 / 2 < (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ U ^ 11 ∧
            ∃ y ∈ Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)),
              (1 / 32 : ℝ) / (1 + Real.log U) ≤
                ‖∑ n ∈ (Detector.ideals_bounded_norm_finite F y).toFinset.filter
                    (fun n => (2 : ℝ) ^ j < (Ideal.absNorm n : ℝ)),
                  (Detector.truncatedIdealMoebius F U n : ℂ) * ω n *
                    (Ideal.absNorm n : ℂ) ^
                      (-(249 / 250 : ℂ) - Complex.I * (γ : ℂ))‖ := by
  intro U hU 𝔪 h𝔪 ω hωprim hωnp h𝔪norm D β γ hβ hγ hzero
  have hU2 : 2 ≤ U := le_trans hU₀ hU
  have hβle : (249 / 250 : ℝ) ≤ β := hβ.1
  obtain ⟨j, hj, y, hy, hle⟩ :=
    detector_sz_prefix_extraction F U β γ
      (fun n => (Detector.truncatedIdealMoebius F U n : ℂ) * ω n)
      hU2 hβle
      (hmass U hU 𝔪 h𝔪 h𝔪norm ω hωprim hωnp D β γ hβ hγ hzero)
  obtain ⟨hjlo, hjhi⟩ :=
    (detector_sz_dyadic_cover U hU2).2.2.2.2.2.1 j hj
  refine ⟨j, hj, hjlo, hjhi, y, hy, ?_⟩
  rwa [div_div]

end
end DedekindZetaZeroFree.DetectorSmoothedZero

end

section

namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField BigOperators Classical

theorem detector_smoothed_zero
    (F : Type) [Field F] [NumberField F]
    (htc : NumberField.IsTotallyComplex F) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    let A_F : ℝ := (detector_convexity_bridge F htc C₀ hC₀).choose
    ∀ ρ : ℝ, 0 < ρ → ρ < min (1 / 10) (1 / (A_F + 1)) →
      ∃ c : ℝ, 0 < c ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧
        ∀ U : ℝ, U₀ ≤ U →
        ∀ (𝔪 : Ideal (𝓞 F)), 𝔪 ≠ ⊥ →
        ∀ (ω : RayClassCharacter F 𝔪), ω.IsPrimitive → ¬ ω.IsPrincipal →
          (Ideal.absNorm 𝔪 : ℝ) ≤ C₀ * U →
          ∀ (D : NonprincipalRayHeckeData F 𝔪 ω) (β γ : ℝ),
            249 / 250 ≤ β → |γ| ≤ 4 * U ^ ρ →
            D.L ((β : ℂ) + Complex.I * (γ : ℂ)) = 0 →
            ∃ j ∈ detector_sz_dyadicIndices U,
              U ^ 2 / 2 < (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ U ^ 11 ∧
              ∃ y ∈ Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)),
                c / (1 + Real.log U) ≤
                  ‖∑ n ∈ (Detector.ideals_bounded_norm_finite F y).toFinset.filter
                      (fun n => (2 : ℝ) ^ j < (Ideal.absNorm n : ℝ)),
                    (Detector.truncatedIdealMoebius F U n : ℂ) * ω n *
                      (Ideal.absNorm n : ℂ) ^
                        (-(249 / 250 : ℂ) - Complex.I * (γ : ℂ))‖ := by
  dsimp only
  intro ρ hρ hρhi
  obtain ⟨U₀, hU₀, hmass⟩ :=
    detector_sz_dyadic_mass_at_bridge F htc C₀ hC₀ ρ hρ hρhi
  refine ⟨1 / 32, by norm_num, U₀, hU₀, ?_⟩
  intro U hU 𝔪 h𝔪 ω hprim hn hnorm D β γ hβ hγ hzero
  exact DetectorSmoothedZero.uniform_prefix_of_mass F C₀ ρ U₀ hU₀ hmass
    U hU 𝔪 h𝔪 ω hprim hn hnorm D β γ
    (DetectorSmoothedZero.zero_re_mem_Icc F 𝔪 h𝔪 ω D _ β γ hβ hzero)
    hγ hzero

end
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.SingleModulusGaussBound
section







namespace DedekindZetaZeroFree

open scoped Classical

theorem detector_single_modulus_gauss_sieve
    (B : Type*) [CommRing B] [Fintype B]
    (J : Type*) [Fintype J]
    (χ : J → MulChar B ℂ) (hχ : Function.Injective χ)
    (ψ : AddChar B ℂ)
    (hprimitive : ∀ j : J, IsPrimitiveResidueCharacter (χ j))
    (horthogonal : IsOrthogonalResidueAddChar ψ)
    (T : Type*) [Fintype T] (n : T → B) (c : T → ℂ) :
    ((∑ j : J, ‖∑ t : T, c t * χ j (n t)‖ ^ 2) ≤
      ((Fintype.card Bˣ : ℝ) / (Fintype.card B : ℝ)) *
        ∑ d : Bˣ, ‖∑ t : T, c t * ψ (n t * (d : B))‖ ^ 2) ∧
    (((Fintype.card Bˣ : ℝ) / (Fintype.card B : ℝ)) *
        ∑ d : Bˣ, ‖∑ t : T, c t * ψ (n t * (d : B))‖ ^ 2 ≤
      ∑ d : Bˣ, ‖∑ t : T, c t * ψ (n t * (d : B))‖ ^ 2) := by
  classical
  let A : Bˣ → ℂ := fun d => ∑ t : T, c t * ψ (n t * (d : B))
  let η : J → (Bˣ →* ℂˣ) := fun j => MulChar.equivToUnitHom (χ j)
  have hη : Function.Injective η := MulChar.equivToUnitHom.injective.comp hχ
  have hB : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  have hexpand (j : J) : (∑ t : T, c t * χ j (n t)) =
      (gaussSum (χ j)⁻¹ ψ)⁻¹ *
        ∑ d : Bˣ, star ((η j d : ℂˣ) : ℂ) * A d := by
    obtain ⟨_, ht, _⟩ := detector_gauss_residue B (χ j) ψ (hprimitive j) horthogonal
    simp_rw [ht]
    simp only [η, MulChar.coe_equivToUnitHom, MulChar.star_apply', A,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro t ht
    ring
  have hnorm (j : J) : ‖∑ t : T, c t * χ j (n t)‖ ^ 2 =
      (Fintype.card B : ℝ)⁻¹ *
        ‖∑ d : Bˣ, star ((η j d : ℂˣ) : ℂ) * A d‖ ^ 2 := by
    rw [hexpand, norm_mul, mul_pow, norm_inv, inv_pow,
      (detector_gauss_residue B (χ j) ψ (hprimitive j) horthogonal).1]
  have hbes := detector_finite_character_bessel Bˣ J η hη A
  have hcard : (Fintype.card Bˣ : ℝ) ≤ (Fintype.card B : ℝ) := by
    exact_mod_cast Fintype.card_le_of_injective Units.val Units.val_injective
  have hnonneg : 0 ≤ ∑ d : Bˣ, ‖A d‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  constructor
  · simp_rw [hnorm]
    rw [← Finset.mul_sum]
    calc
      _ ≤ (Fintype.card B : ℝ)⁻¹ *
          ((Fintype.card Bˣ : ℝ) * ∑ d : Bˣ, ‖A d‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hbes (le_of_lt (inv_pos.mpr hB))
      _ = _ := by dsimp [A]; ring
  · have hratio : (Fintype.card Bˣ : ℝ) / (Fintype.card B : ℝ) ≤ 1 :=
      (div_le_one hB).mpr hcard
    simpa [A] using mul_le_mul_of_nonneg_right hratio hnonneg

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.AdditiveResidueQuotients
section








section

namespace DedekindZetaZeroFree.Detector.ExteriorDyadic

noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain

theorem residue_orthogonal_of_primitive {R : Type*} [CommRing R] [Fintype R]
    (psi : AddChar R ℂ) (hp : psi.IsPrimitive) : IsOrthogonalResidueAddChar psi := by
  intro n hn
  simpa only [mul_comm, if_neg hn, Nat.cast_zero] using AddChar.sum_mulShift n hp

theorem additive_residue_row_sieve_of_scaled_trace_adapter
    (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (K_bal : Set A.G) (hK : IsCompact K_bal)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v)) (htrace : ProbeAdditive.TraceCompatible F A.Sf e)
    (C0 : ℝ) (hC0 : 1 ≤ C0)
    (hAdapter : ∀ (B : Subgroup A.V) (s : A.BalancedIdealSection B K_bal)
      (V : ℝ), 1 ≤ V → ∀ (Q : Type) [Fintype Q] (q : Q → Ideal A.R)
        [∀ j, Fintype (A.R ⧸ q j)],
        Function.Injective q → (∀ j, q j ≠ ⊥) →
        (∀ j, (Nat.card (A.R ⧸ q j) : ℝ) ≤ V) →
        ∃ (p : ProbeSeparation.Presentation F A.Sf)
          (rho : (Σ j, (A.R ⧸ q j)ˣ) → ProbeSeparation.ReducedPair F A.Sf),
          Function.Injective rho ∧
          (∀ jd, ProbeSeparation.denominatorNorm F (rho jd) ≤ C0 * V) ∧
          ∃ psi : ∀ j, AddChar (A.R ⧸ q j) ℂ,
            (∀ j, (psi j).IsPrimitive) ∧
            ∀ j (d : (A.R ⧸ q j)ˣ) (m : A.R),
              psi j (Ideal.Quotient.mk (q j) m * (d : A.R ⧸ q j)) =
                ProbeAdditive.phase F A.Sf e (sLocalDiagonal F A.Sf
                  (-((m : F) * ProbeSeparation.value F p (rho ⟨j, d⟩))))) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (B : Subgroup A.V) (s : A.BalancedIdealSection B K_bal)
        (X V : ℝ), 1 ≤ X → 1 ≤ V →
        ∀ (Q : Type) [Fintype Q] (q : Q → Ideal A.R)
          [∀ j, Fintype (A.R ⧸ q j)],
          Function.Injective q → (∀ j, q j ≠ ⊥) →
          (∀ j, (Nat.card (A.R ⧸ q j) : ℝ) ≤ V) →
          ∃ psi : ∀ j, AddChar (A.R ⧸ q j) ℂ,
            (∀ j, IsOrthogonalResidueAddChar (psi j)) ∧
            let rows := (probe_additive_box_rows_finite F A.Sf X
              (A.balancedDyadicBox K_bal)
              (A.detector_balanced_ideal_section B K_bal hK s).1).toFinset
            ∀ z : ↥rows → ℂ,
              (∑ j, ∑ d : (A.R ⧸ q j)ˣ, ‖∑ m : ↥rows,
                z m * psi j (Ideal.Quotient.mk (q j) m.val *
                  (d : A.R ⧸ q j))‖ ^ 2) ≤
                D * (X + V ^ 2) * ∑ m : ↥rows, ‖z m‖ ^ 2 := by
  by_cases hs : ∃ (B : Subgroup A.V), Nonempty (A.BalancedIdealSection B K_bal)
  · obtain ⟨B0, ⟨s0⟩⟩ := hs
    have hbox := (A.detector_balanced_ideal_section B0 K_bal hK s0).1
    obtain ⟨D, hD, hb⟩ := probe_additive_row_box_sieve F A.zeta12 A.primitive_zeta12
      A.Sf e he htrace (A.balancedDyadicBox K_bal) hbox
    refine ⟨D * C0 ^ 2, mul_nonneg hD (sq_nonneg _), ?_⟩
    intro B s X V hX hV Q inst q instq hinj hq hnorm
    obtain ⟨p, rho, hrho, hrnorm, psi, hp, hphase⟩ :=
      hAdapter B s V hV Q q hinj hq hnorm
    refine ⟨psi, fun j => residue_orthogonal_of_primitive (psi j) (hp j), ?_⟩
    dsimp only
    intro z
    let P := Finset.univ.image rho
    have hP : ∀ beta ∈ P, ProbeSeparation.denominatorNorm F beta ≤ C0 * V := by
      intro beta hbeta
      obtain ⟨jd, _, rfl⟩ := Finset.mem_image.mp hbeta
      exact hrnorm jd
    have hCV : 1 ≤ C0 * V := by nlinarith [mul_le_mul_of_nonneg_right hC0 (by linarith : 0 ≤ V)]
    have hd := (hb X (C0 * V) hX hCV p P hP).2 z
    let f : ProbeSeparation.ReducedPair F A.Sf → ℝ := fun beta =>
      ‖∑ m, z m * ProbeAdditive.phase F A.Sf e
        (sLocalDiagonal F A.Sf (-((m.val : F) * ProbeSeparation.value F p beta)))‖ ^ 2
    have hreindex : (∑ jd, f (rho jd)) = ∑ beta : ↥P, f beta.val := by
      rw [Finset.sum_coe_sort]
      symm
      exact Finset.sum_image (fun i _ j _ hij => hrho hij)
    have hh : (∑ jd, f (rho jd)) ≤ D * (X + (C0 * V) ^ 2) * ∑ m, ‖z m‖ ^ 2 :=
      hreindex.le.trans hd
    have hh' : (∑ j, ∑ d : (A.R ⧸ q j)ˣ, ‖∑ m,
        z m * psi j (Ideal.Quotient.mk (q j) m.val * (d : A.R ⧸ q j))‖ ^ 2) ≤
        D * (X + (C0 * V) ^ 2) * ∑ m, ‖z m‖ ^ 2 := by
      simpa only [Fintype.sum_sigma, f, ← hphase] using hh
    apply hh'.trans
    have hX0 : 0 ≤ X := le_trans (by norm_num) hX
    have hC2 : 1 ≤ C0 ^ 2 := by nlinarith
    have hscale : X + (C0 * V) ^ 2 ≤ C0 ^ 2 * (X + V ^ 2) := by
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right hC2 hX0]
    have hE : 0 ≤ ∑ m, ‖z m‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hscale hD) hE
    simpa only [mul_assoc] using h
  · refine ⟨0, le_rfl, ?_⟩
    intro B s
    exact (hs ⟨B, ⟨s⟩⟩).elim

theorem additive_residue_row_sieve
    (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (K_bal : Set A.G) (hK : IsCompact K_bal) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (B : Subgroup A.V) (s : A.BalancedIdealSection B K_bal)
        (X V : ℝ), 1 ≤ X → 1 ≤ V →
        ∀ (Q : Type) [Fintype Q] (q : Q → Ideal A.R)
          [∀ j, Fintype (A.R ⧸ q j)],
          Function.Injective q →
          (∀ j, q j ≠ ⊥) →
          (∀ j, (Nat.card (A.R ⧸ q j) : ℝ) ≤ V) →
          ∃ psi : ∀ j, AddChar (A.R ⧸ q j) ℂ,
            (∀ j, IsOrthogonalResidueAddChar (psi j)) ∧
            let rows := (probe_additive_box_rows_finite F A.Sf X
              (A.balancedDyadicBox K_bal)
              (A.detector_balanced_ideal_section B K_bal hK s).1).toFinset
            ∀ z : ↥rows → ℂ,
              (∑ j, ∑ d : (A.R ⧸ q j)ˣ, ‖∑ m : ↥rows,
                z m * psi j (Ideal.Quotient.mk (q j) m.val *
                  (d : A.R ⧸ q j))‖ ^ 2) ≤
                D * (X + V ^ 2) * ∑ m : ↥rows, ‖z m‖ ^ 2 := by
  let T := CodifferentResidueSieve.canonical_trace_dual_data A
  exact additive_residue_row_sieve_of_scaled_trace_adapter F A K_bal hK
    (CodifferentResidueSieve.finiteTrace A) T.continuous T.compatible
    (CodifferentResidueSieve.denominatorScale A) (le_max_left _ _)
    (fun B s V hV Q _ q _ hinj hq hnorm =>
      CodifferentResidueSieve.scaled_reduced_pair_adapter A T K_bal B s
        V hV Q q hinj hq hnorm)

end
end DedekindZetaZeroFree.Detector.ExteriorDyadic

end

section

namespace DedekindZetaZeroFree.Detector

noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain

def HasFixedFullSLocalTuple (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (omega : PrimitiveFrequencyCharacter F)
    (sigma : FixedSResidue.FullLocalCharacters A) : Prop :=
  (∀ w : InfinitePlace F, sigma.1 w = 1) ∧
    ∀ v : {v // v ∈ A.Sf},
      ∃ delta : (v.val.adicCompletion F)ˣ →ₜ* ℂˣ,
        delta.toMonoidHom = sigma.2 v ∧
          IsFrequencyLocalComponent F omega v.val delta

namespace ExteriorDyadicTransport

theorem local_twist_energy {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (B : Subgroup A.V) (K_bal : Set A.G)
    (s : A.BalancedIdealSection B K_bal)
    (sigma : FixedSResidue.FullLocalCharacters A)
    (hSigma : FixedSResidue.HasFiniteOrder A sigma)
    (T : Finset A.Exterior) (c : A.Exterior → ℂ) :
    (∑ a ∈ T, ‖c a * FixedSResidue.localInverseProduct A sigma
      ⟨s.generator a, (s.generates a).1⟩‖ ^ 2) =
      ∑ a ∈ T, ‖c a‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro a ha
  rw [norm_mul, FixedSResidue.localInverseProduct_norm A sigma hSigma, mul_one]

theorem row_energy {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (B : Subgroup A.V) (K_bal : Set A.G)
    (hK : IsCompact K_bal) (s : A.BalancedIdealSection B K_bal)
    (sigma : FixedSResidue.FullLocalCharacters A)
    (hSigma : FixedSResidue.HasFiniteOrder A sigma)
    (X : ℝ) (hX : 1 ≤ X) (T : Finset A.Exterior)
    (hT : ∀ a ∈ T, a ∈ A.balancedDyadicIdeals X) (c : A.Exterior → ℂ) :
    let rows := (probe_additive_box_rows_finite F A.Sf X
      (A.balancedDyadicBox K_bal) (A.detector_balanced_ideal_section B K_bal hK s).1).toFinset
    (∑ m ∈ rows, ‖A.balancedTransportCoeff B K_bal s T
      (fun a => c a * FixedSResidue.localInverseProduct A sigma
        ⟨s.generator a, (s.generates a).1⟩) m‖ ^ 2) =
      ∑ a ∈ T, ‖c a‖ ^ 2 := by
  exact (A.balanced_ideal_section_energy B K_bal hK s X hX T hT _).2.trans
    (local_twist_energy A B K_bal s sigma hSigma T c)

theorem row_sum {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (B : Subgroup A.V) (K_bal : Set A.G)
    (hK : IsCompact K_bal) (s : A.BalancedIdealSection B K_bal)
    (X : ℝ) (hX : 1 ≤ X) (T : Finset A.Exterior)
    (hT : ∀ a ∈ T, a ∈ A.balancedDyadicIdeals X)
    (c : A.Exterior → ℂ) (f : A.R → ℂ) :
    let rows := (probe_additive_box_rows_finite F A.Sf X
      (A.balancedDyadicBox K_bal) (A.detector_balanced_ideal_section B K_bal hK s).1).toFinset
    (∑ m ∈ rows, A.balancedTransportCoeff B K_bal s T c m * f m) =
      ∑ a ∈ T, c a * f (s.generator a) := by
  dsimp only
  let rows := (probe_additive_box_rows_finite F A.Sf X
    (A.balancedDyadicBox K_bal) (A.detector_balanced_ideal_section B K_bal hK s).1).toFinset
  have hsub : T.image s.generator ⊆ rows :=
    (A.balanced_ideal_section_energy B K_bal hK s X hX T hT c).1
  calc
    _ = ∑ m ∈ T.image s.generator, A.balancedTransportCoeff B K_bal s T c m * f m := by
      symm
      apply Finset.sum_subset hsub
      intro m hm hnot
      rw [A.balancedTransportCoeff_zero B K_bal s T c m hnot, zero_mul]
    _ = ∑ a ∈ T, A.balancedTransportCoeff B K_bal s T c (s.generator a) *
        f (s.generator a) := by
      apply Finset.sum_image
      intro a ha b hb hab
      exact A.balanced_ideal_section_injective B K_bal s hab
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [A.balancedTransportCoeff_generator B K_bal s T c a ha]

theorem conductor_fiber_gauss_sieve
    {I Q T : Type*} [Fintype I] [Fintype Q] [Fintype T]
    (g : I → Q) (R : Q → Type*) [∀ q, CommRing (R q)] [∀ q, Fintype (R q)]
    (chi : ∀ q, {i : I // g i = q} → MulChar (R q) ℂ)
    (hchi : ∀ q, Function.Injective (chi q))
    (psi : ∀ q, AddChar (R q) ℂ)
    (hp : ∀ q i, IsPrimitiveResidueCharacter (chi q i))
    (ho : ∀ q, IsOrthogonalResidueAddChar (psi q))
    (row : ∀ q, T → R q) (c : T → ℂ)
    (value : I → ℂ)
    (hv : ∀ q (i : {i : I // g i = q}),
      value i = ∑ t, c t * chi q i (row q t)) :
    (∑ i, ‖value i‖ ^ 2) ≤
      ∑ q, ∑ d : (R q)ˣ, ‖∑ t, c t * psi q (row q t * (d : R q))‖ ^ 2 := by
  classical
  rw [← Fintype.sum_fiberwise g (fun i => ‖value i‖ ^ 2)]
  apply Finset.sum_le_sum
  intro q hq
  simp_rw [hv q]
  exact le_trans
    (detector_single_modulus_gauss_sieve (R q) {i : I // g i = q}
      (chi q) (hchi q) (psi q) (hp q) (ho q) T (row q) c).1
    (detector_single_modulus_gauss_sieve (R q) {i : I // g i = q}
      (chi q) (hchi q) (psi q) (hp q) (ho q) T (row q) c).2

theorem conductor_scale_bound (C0 U : ℝ) (hU : 2 ≤ U) :
    (max 1 (C0 * U)) ^ 2 ≤ max (C0 ^ 2) (1 / 4) * U ^ 2 := by
  have hUp : 0 ≤ U := le_trans (by norm_num) hU
  by_cases h : 1 ≤ C0 * U
  · rw [max_eq_right h, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg U)
  · rw [max_eq_left (le_of_not_ge h)]
    have hm : (1 / 4 : ℝ) ≤ max (C0 ^ 2) (1 / 4) := le_max_right _ _
    have hsq : 4 ≤ U ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg U)]

theorem conductor_scale_energy_bound (D C0 X U E : ℝ)
    (hD : 0 ≤ D) (hX : 0 ≤ X) (hU : 2 ≤ U) (hE : 0 ≤ E) :
    D * (X + (max 1 (C0 * U)) ^ 2) * E ≤
      (D * max 1 (max (C0 ^ 2) (1 / 4))) * (X + U ^ 2) * E := by
  let M := max 1 (max (C0 ^ 2) (1 / 4))
  have hMX : X ≤ M * X := le_mul_of_one_le_left hX (le_max_left _ _)
  have hMU : (max 1 (C0 * U)) ^ 2 ≤ M * U ^ 2 :=
    (conductor_scale_bound C0 U hU).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg U))
  have hscale : X + (max 1 (C0 * U)) ^ 2 ≤ M * (X + U ^ 2) := by
    nlinarith
  have hd := mul_le_mul_of_nonneg_left hscale hD
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hd hE

theorem row_gauss_to_ideal_bound
    {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (B : Subgroup A.V) (K_bal : Set A.G)
    (hK : IsCompact K_bal) (s : A.BalancedIdealSection B K_bal)
    (sigma : FixedSResidue.FullLocalCharacters A)
    (hSigma : FixedSResidue.HasFiniteOrder A sigma)
    (D C0 X U : ℝ) (hD : 0 ≤ D) (hX : 1 ≤ X) (hU : 2 ≤ U)
    (I Q : Type) [Fintype I] [Fintype Q]
    (omega : I → PrimitiveFrequencyCharacter F) (g : I → Q)
    (q : Q → Ideal A.R) [∀ j, Fintype (A.R ⧸ q j)]
    (chi : ∀ j, {i : I // g i = j} → MulChar (A.R ⧸ q j) ℂ)
    (hinj : ∀ j, Function.Injective (chi j))
    (psi : ∀ j, AddChar (A.R ⧸ q j) ℂ)
    (hp : ∀ j i, IsPrimitiveResidueCharacter (chi j i))
    (ho : ∀ j, IsOrthogonalResidueAddChar (psi j))
    (hbridge : ∀ j (i : {i : I // g i = j}) (a : A.Exterior)
      (m : FixedSResidue.NonzeroSInteger A),
      Ideal.span {m.val} = A.extendIdeal a →
        (omega i).character a.val = FixedSResidue.localInverseProduct A sigma m *
          chi j i (Ideal.Quotient.mk (q j) m.val))
    (T : Finset A.Exterior) (hT : ∀ a ∈ T, a ∈ A.balancedDyadicIdeals X)
    (c : A.Exterior → ℂ) :
    let rows := (probe_additive_box_rows_finite F A.Sf X
      (A.balancedDyadicBox K_bal) (A.detector_balanced_ideal_section B K_bal hK s).1).toFinset
    (∀ z : ↥rows → ℂ,
      (∑ j, ∑ d : (A.R ⧸ q j)ˣ, ‖∑ m : ↥rows,
        z m * psi j (Ideal.Quotient.mk (q j) m.val * (d : A.R ⧸ q j))‖ ^ 2) ≤
        D * (X + (max 1 (C0 * U)) ^ 2) * ∑ m : ↥rows, ‖z m‖ ^ 2) →
    (∑ i, ‖∑ a ∈ T, c a * (omega i).character a.val‖ ^ 2) ≤
      (D * max 1 (max (C0 ^ 2) (1 / 4))) * (X + U ^ 2) *
        ∑ a ∈ T, ‖c a‖ ^ 2 := by
  let rows := (probe_additive_box_rows_finite F A.Sf X
    (A.balancedDyadicBox K_bal) (A.detector_balanced_ideal_section B K_bal hK s).1).toFinset
  let ct : A.Exterior → ℂ := fun a => c a * FixedSResidue.localInverseProduct A sigma
    ⟨s.generator a, (s.generates a).1⟩
  let z : ↥rows → ℂ := fun m => A.balancedTransportCoeff B K_bal s T ct m.val
  have hv : ∀ j (i : {i : I // g i = j}),
      (∑ a ∈ T, c a * (omega i).character a.val) =
        ∑ m : ↥rows, z m * chi j i (Ideal.Quotient.mk (q j) m.val) := by
    intro j i
    rw [Finset.sum_coe_sort rows (fun m =>
      A.balancedTransportCoeff B K_bal s T ct m * chi j i (Ideal.Quotient.mk (q j) m))]
    rw [row_sum A B K_bal hK s X hX T hT ct]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hbridge j i a ⟨s.generator a, (s.generates a).1⟩ (s.generates a).2]
    exact (mul_assoc _ _ _).symm
  have henergy : (∑ m : ↥rows, ‖z m‖ ^ 2) = ∑ a ∈ T, ‖c a‖ ^ 2 := by
    rw [Finset.sum_coe_sort rows (fun m =>
      ‖A.balancedTransportCoeff B K_bal s T ct m‖ ^ 2)]
    exact row_energy A B K_bal hK s sigma hSigma X hX T hT c
  dsimp only
  intro hadd
  have hg := conductor_fiber_gauss_sieve g (fun j => A.R ⧸ q j) chi hinj psi hp ho
    (fun j m => Ideal.Quotient.mk (q j) m.val) z
    (fun i => ∑ a ∈ T, c a * (omega i).character a.val) hv
  calc
    _ ≤ _ := hg
    _ ≤ D * (X + (max 1 (C0 * U)) ^ 2) * ∑ m : ↥rows, ‖z m‖ ^ 2 := hadd z
    _ = D * (X + (max 1 (C0 * U)) ^ 2) * ∑ a ∈ T, ‖c a‖ ^ 2 := by rw [henergy]
    _ ≤ _ := conductor_scale_energy_bound D C0 X U _ hD (by linarith) hU
      (Finset.sum_nonneg (fun a _ => sq_nonneg ‖c a‖))

end ExteriorDyadicTransport

theorem detector_exterior_dyadic_conductor_sieve
    (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (B : Subgroup A.V)
    (K_bal : Set A.G) (hK : IsCompact K_bal)
    (sigma : FixedSResidue.FullLocalCharacters A)
    (hSigma : FixedSResidue.HasFiniteOrder A sigma)
    (C0 : ℝ) (hC0 : 0 < C0) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (s : A.BalancedIdealSection B K_bal)
        (X U : ℝ), 1 ≤ X → 2 ≤ U →
        ∀ (n : ℕ) (omega : Fin n → PrimitiveFrequencyCharacter F),
          (Pairwise (fun i j =>
            ¬ samePrimitiveFrequencyCharacter F (omega i) (omega j))) →
          (∀ i : Fin n, HasFixedFullSLocalTuple F A (omega i) sigma) →
          (∀ i : Fin n, (Ideal.absNorm (omega i).conductor : ℝ) ≤ C0 * U) →
          ∀ c : A.Exterior →₀ ℂ,
            (∀ a ∈ c.support, a ∈ A.balancedDyadicIdeals X) →
            (∑ i : Fin n, ‖∑ a ∈ c.support, c a * (omega i).character a.val‖ ^ 2) ≤
              K * (X + U ^ 2) * ∑ a ∈ c.support, ‖c a‖ ^ 2 := by
  obtain ⟨D, hD, hadditive⟩ :=
    ExteriorDyadic.additive_residue_row_sieve F A K_bal hK
  refine ⟨D * max 1 (max (C0 ^ 2) (1 / 4)),
    mul_nonneg hD (le_trans (by norm_num) (le_max_left _ _)), ?_⟩
  intro s X U hX hU n omega hdist hlocal hconductor c hc
  have hprincipal : FixedSInjectivity.ExteriorPrincipalization A := by
    intro a
    exact ⟨⟨s.generator a, (s.generates a).1⟩, (s.generates a).2⟩
  obtain ⟨r, g, q, hfinite, chi, hqinj, hqzero, hqnorm, hchi, hp, hbridge⟩ :=
    ExteriorDyadic.primitive_residue_fibers F A hprincipal sigma hSigma
      (Fin n) omega hdist hlocal (C0 * U) hconductor
  letI : ∀ j, Fintype (A.R ⧸ q j) := hfinite
  obtain ⟨psi, ho, hadd⟩ := hadditive B s X (max 1 (C0 * U)) hX
    (le_max_left _ _) (Fin r) q hqinj hqzero
    (fun j => (hqnorm j).trans (le_max_right _ _))
  exact ExteriorDyadicTransport.row_gauss_to_ideal_bound A B K_bal hK s sigma hSigma
    D C0 X U hD hX hU (Fin n) (Fin r) omega g q chi hchi psi hp ho hbridge
    c.support hc c hadd

end
end DedekindZetaZeroFree.Detector

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.ExteriorDyadicConductorBounds
section







namespace DedekindZetaZeroFree.Detector

noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain

def HasExteriorDyadicConductorSieve
    (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F)
    (sigma : FixedSResidue.FullLocalCharacters A)
    (C0 : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧
    ∀ (X U : ℝ), 1 ≤ X → 2 ≤ U →
    ∀ (n : ℕ) (omega : Fin n → PrimitiveFrequencyCharacter F),
      Pairwise (fun i j =>
        ¬ samePrimitiveFrequencyCharacter F (omega i) (omega j)) →
      (∀ i : Fin n, HasFixedFullSLocalTuple F A (omega i) sigma) →
      (∀ i : Fin n, (Ideal.absNorm (omega i).conductor : ℝ) ≤ C0 * U) →
      ∀ c : A.Exterior →₀ ℂ,
        (∀ a ∈ c.support, a ∈ A.balancedDyadicIdeals X) →
        (∑ i : Fin n, ‖∑ a ∈ c.support, c a * (omega i).character a.val‖ ^ 2) ≤
          K * (X + U ^ 2) * ∑ a ∈ c.support, ‖c a‖ ^ 2

theorem hasExteriorDyadicConductorSieve_of_balancedSection
    (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (B : Subgroup A.V)
    (K_bal : Set A.G) (hK : IsCompact K_bal)
    (s : A.BalancedIdealSection B K_bal)
    (sigma : FixedSResidue.FullLocalCharacters A)
    (hSigma : FixedSResidue.HasFiniteOrder A sigma)
    (C0 : ℝ) (hC0 : 0 < C0) :
    HasExteriorDyadicConductorSieve F A sigma C0 := by
  obtain ⟨K, hK0, hbound⟩ :=
    detector_exterior_dyadic_conductor_sieve F A B K_bal hK sigma hSigma C0 hC0
  exact ⟨K, hK0, hbound s⟩

private theorem dyadic_arbitrary {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (sigma : FixedSResidue.FullLocalCharacters A) (C0 K : ℝ)
    (hK : ∀ (X U : ℝ), 1 ≤ X → 2 ≤ U →
      ∀ (n : ℕ) (omega : Fin n → PrimitiveFrequencyCharacter F),
      Pairwise (fun i j => ¬ samePrimitiveFrequencyCharacter F (omega i) (omega j)) →
      (∀ i, HasFixedFullSLocalTuple F A (omega i) sigma) →
      (∀ i, (Ideal.absNorm (omega i).conductor : ℝ) ≤ C0 * U) →
      ∀ c : A.Exterior →₀ ℂ, (∀ a ∈ c.support, a ∈ A.balancedDyadicIdeals X) →
      (∑ i, ‖∑ a ∈ c.support, c a * (omega i).character a.val‖^2) ≤
        K * (X + U^2) * ∑ a ∈ c.support, ‖c a‖^2)
    {ι : Type} [Fintype ι] (omega : ι → PrimitiveFrequencyCharacter F)
    (hω : Pairwise (fun i j => ¬ samePrimitiveFrequencyCharacter F (omega i) (omega j)))
    (htype : ∀ i, HasFixedFullSLocalTuple F A (omega i) sigma)
    (X U : ℝ) (hX : 1 ≤ X) (hU : 2 ≤ U)
    (hcond : ∀ i, (Ideal.absNorm (omega i).conductor : ℝ) ≤ C0 * U)
    (c : A.Exterior →₀ ℂ) (hc : ∀ a ∈ c.support, a ∈ A.balancedDyadicIdeals X) :
    (∑ i, ‖∑ a ∈ c.support, c a * (omega i).character a.val‖^2) ≤
      K * (X + U^2) * ∑ a ∈ c.support, ‖c a‖^2 := by
  let e := (Fintype.equivFin ι).symm
  have h := hK X U hX hU (Fintype.card ι) (omega ∘ e)
    (fun i j hij => hω (e.injective.ne hij)) (fun i => htype (e i))
    (fun i => hcond (e i)) c hc
  simpa only [Function.comp_apply,
    e.sum_comp (fun i => ‖∑ a ∈ c.support, c a * (omega i).character a.val‖^2)] using h
private theorem finite_cauchy_schwarz {ι : Type} (s : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ s, z i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖z i‖ ^ 2 := by
  calc
    _ ≤ (∑ i ∈ s, ‖z i‖)^2 := by
      gcongr
      exact norm_sum_le s z
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖z i‖)

private theorem finite_partition_sum {α β M : Type} [DecidableEq β] [Nonempty β]
    [AddCommMonoid M] (T : Finset α) (L : Finset β) (B : β → Finset α)
    (hsub : ∀ l ∈ L, B l ⊆ T)
    (huniq : ∀ a ∈ T, ∃! l : {l // l ∈ L}, a ∈ B l.val)
    (f : α → M) : (∑ l ∈ L, ∑ a ∈ B l, f a) = ∑ a ∈ T, f a := by
  classical
  choose label hlabel hunique using huniq
  let g : α → β := fun a => if ha : a ∈ T then (label a ha).val else Classical.arbitrary β
  have hf : ∀ l ∈ L, B l = T.filter (fun a => g a = l) := by
    intro l hl
    ext a
    simp only [Finset.mem_filter]
    constructor
    · intro ha
      have haT := hsub l hl ha
      refine ⟨haT, ?_⟩
      dsimp [g]
      rw [dif_pos haT]
      exact congrArg Subtype.val (hunique a haT ⟨l, hl⟩ ha).symm
    · rintro ⟨haT, hg⟩
      dsimp [g] at hg
      rw [dif_pos haT] at hg
      simpa only [← hg] using hlabel a haT
  calc
    _ = ∑ l ∈ L, ∑ a ∈ T with g a = l, f a := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [hf l hl]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun a ha => by
      dsimp [g]
      rw [dif_pos ha]
      exact (label a ha).property) f
private theorem block_coefficients {F : Type} [Field F] [NumberField F]
    (Sf : Finset (HeightOneSpectrum (𝓞 F)))
    (h : SSupportedPartition.SupportedIdeal Sf)
    (B : Finset (NonzeroIdeal F))
    (hex : ∀ I ∈ B, ∃ a : SSupportedPartition.Exterior Sf, I.val = h.val.val * a.val)
    (b : NonzeroIdeal F → ℂ) :
    ∃ c : SSupportedPartition.Exterior Sf →₀ ℂ,
      (∀ a ∈ c.support, ∃ I ∈ B, I.val = h.val.val * a.val) ∧
      (∀ ω : PrimitiveFrequencyCharacter F,
        (∑ I ∈ B, b I * ω.character I.val) =
          ω.character h.val.val * (∑ a ∈ c.support, c a * ω.character a.val)) ∧
      (∑ a ∈ c.support, ‖c a‖^2) = ∑ I ∈ B, ‖b I‖^2 := by
  classical
  let f : SSupportedPartition.Exterior Sf → NonzeroIdeal F :=
    fun a => ⟨h.val.val * a.val, mul_ne_zero h.val.property a.property.1⟩
  have hf : Function.Injective f := by
    intro a a' he
    exact SSupportedPartition.mul_exterior_injective Sf h (congrArg Subtype.val he)
  let T := B.preimage f hf.injOn
  let c : SSupportedPartition.Exterior Sf →₀ ℂ := Finsupp.onFinset T
    (fun a => if a ∈ T then b (f a) else 0)
    (fun a ha => by by_contra hh; simp [hh] at ha)
  have hc : c.support ⊆ T := Finsupp.support_onFinset_subset
  have sum_transport {M : Type} [AddCommMonoid M] (g : NonzeroIdeal F → M) :
      (∑ a ∈ T, g (f a)) = ∑ I ∈ B, g I := by
    apply Finset.sum_bij (fun a _ => f a)
    · intro a ha
      exact Finset.mem_preimage.mp ha
    · intro a ha a' ha' he
      exact hf he
    · intro I hI
      obtain ⟨a, ha⟩ := hex I hI
      have he : f a = I := Subtype.ext ha.symm
      exact ⟨a, Finset.mem_preimage.mpr (he ▸ hI), he⟩
    · intro a ha
      rfl
  refine ⟨c, ?_, ?_, ?_⟩
  · intro a ha
    exact ⟨f a, Finset.mem_preimage.mp (hc ha), rfl⟩
  · intro ω
    rw [← sum_transport (fun I => b I * ω.character I.val)]
    have hsum : (∑ a ∈ c.support, c a * ω.character a.val) =
        ∑ a ∈ T, b (f a) * ω.character a.val := by
      calc
        _ = ∑ a ∈ T, c a * ω.character a.val := by
          apply Finset.sum_subset hc
          intro a ha hnot
          simp [Finsupp.notMem_support_iff.mp hnot]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a ha
          simp [c, ha]
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    change b (f a) * ω.character (h.val.val * a.val) = _
    rw [ω.character.map_mul']
    ring
  · have hsum : (∑ a ∈ c.support, ‖c a‖^2) = ∑ a ∈ T, ‖b (f a)‖^2 := by
      calc
        _ = ∑ a ∈ T, ‖c a‖^2 := by
          apply Finset.sum_subset hc
          intro a ha hnot
          simp [Finsupp.notMem_support_iff.mp hnot]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a ha
          simp [c, ha]
    exact hsum.trans (sum_transport (fun I => ‖b I‖^2))

theorem detector_logarithmic_sieve_gluing
    (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (C0 : ℝ) (hC0 : 0 < C0)
    (L_S : Set (FixedSResidue.FullLocalCharacters A)) (hL : L_S.Finite)
    (hDyadic : ∀ sigma ∈ L_S, HasExteriorDyadicConductorSieve F A sigma C0) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (N U : ℝ), 2 ≤ N → 2 ≤ U →
        ∀ (n : ℕ) (omega : Fin n → PrimitiveFrequencyCharacter F),
          Pairwise (fun i j =>
            ¬ samePrimitiveFrequencyCharacter F (omega i) (omega j)) →
          (∀ i : Fin n, ∃ sigma ∈ L_S,
            HasFixedFullSLocalTuple F A (omega i) sigma) →
          (∀ i : Fin n, (Ideal.absNorm (omega i).conductor : ℝ) ≤ C0 * U) →
          ∀ b : NonzeroIdeal F →₀ ℂ,
            (∀ I ∈ b.support, (Ideal.absNorm I.val : ℝ) ≤ N) →
            (∑ i : Fin n,
              ‖∑ I ∈ b.support, b I * (omega i).character I.val‖ ^ 2) ≤
              D * (1 + Real.log N) ^ (A.Sf.card + 1) * (N + U ^ 2) *
                ∑ I ∈ b.support, ‖b I‖ ^ 2 := by
  classical
  obtain ⟨D0, hD0, hpartition⟩ := SSupportedPartition.finite_dyadic_partition (F := F) A.Sf
  choose K hKpos hKbound using hDyadic
  let Ks : FixedSResidue.FullLocalCharacters A → ℝ := fun sigma =>
    if h : sigma ∈ L_S then K sigma h else 0
  let Ksum : ℝ := ∑ sigma ∈ hL.toFinset, Ks sigma
  have hKs : ∀ sigma, 0 ≤ Ks sigma := by
    intro sigma
    dsimp [Ks]
    split_ifs with h
    · exact hKpos sigma h
    · rfl
  have hKsum : 0 ≤ Ksum := Finset.sum_nonneg (fun sigma _ => hKs sigma)
  refine ⟨2 * D0 * (Ksum + 1), by positivity, ?_⟩
  intro N U hN hU n omega hω htype hcond b hb
  obtain ⟨T, L, B, hT, hLbounds, hB, huniq, hcard, henergy⟩ := hpartition N hN
  have hsub : ∀ l ∈ L, B l ⊆ T := fun l hl I hI => ((hB l hl I).mp hI).1
  have hbs : b.support ⊆ T := fun I hI => (hT I).mpr (hb I hI)
  have hsum (f : NonzeroIdeal F → ℂ) :
      (∑ l ∈ L, ∑ I ∈ B l, b I * f I) = ∑ I ∈ b.support, b I * f I := by
    haveI : Nonempty (SSupportedPartition.SupportedIdeal A.Sf × ℕ) := by
      obtain ⟨ha, _, _⟩ := SSupportedPartition.factor_unique A.Sf (⟨1, one_ne_zero⟩ : NonzeroIdeal F)
      exact ⟨(ha.1, 0)⟩
    rw [finite_partition_sum T L B hsub huniq]
    symm
    apply Finset.sum_subset hbs
    intro I hI hn
    simp [Finsupp.notMem_support_iff.mp hn]
  have hE : (∑ l ∈ L, ∑ I ∈ B l, ‖b I‖^2) = ∑ I ∈ b.support, ‖b I‖^2 := by
    rw [henergy b]
    symm
    apply Finset.sum_subset hbs
    intro I hI hn
    simp [Finsupp.notMem_support_iff.mp hn]
  choose tag htag hfixed using htype
  have htagfin : ∀ i, tag i ∈ hL.toFinset := fun i => hL.mem_toFinset.mpr (htag i)
  have hblock : ∀ l ∈ L, ∀ sigma ∈ hL.toFinset,
      (∑ i : Fin n with tag i = sigma,
        ‖∑ I ∈ B l, b I * (omega i).character I.val‖^2) ≤
        Ks sigma * (2 * N + U^2) * ∑ I ∈ B l, ‖b I‖^2 := by
    intro l hl sigma hsigma
    obtain ⟨c, hc, hsplit, hce⟩ := block_coefficients A.Sf l.1 (B l)
      (fun I hI => by
        obtain ⟨a, ha, hband⟩ := ((hB l hl I).mp hI).2
        exact ⟨a, ha⟩) b
    have hcband : ∀ a ∈ c.support, a ∈ A.balancedDyadicIdeals ((2 : ℝ)^l.2) := by
      intro a ha
      obtain ⟨I, hI, he⟩ := hc a ha
      obtain ⟨a', he', hband⟩ := ((hB l hl I).mp hI).2
      have haa : a = a' := SSupportedPartition.mul_exterior_injective A.Sf l.1 (he.symm.trans he')
      rw [← haa] at hband
      change (2 : ℝ)^l.2 / 2 < idealNorm a.val ∧ idealNorm a.val ≤ (2 : ℝ)^l.2
      unfold SSupportedPartition.DyadicBand at hband
      split_ifs at hband with hz
      · simp only [hz, pow_zero] at *
        rw [hband]
        norm_num
      · have hk : l.2 = (l.2-1)+1 := by omega
        rw [hk, pow_succ]
        constructor
        · nlinarith [hband.1]
        · rw [hk, pow_succ] at hband
          exact hband.2
    have hX : 1 ≤ (2 : ℝ)^l.2 := one_le_pow₀ (by norm_num)
    have hσ : sigma ∈ L_S := hL.mem_toFinset.mp hsigma
    have hbnd := dyadic_arbitrary A sigma C0 (K sigma hσ) (hKbound sigma hσ)
      (ι := {i : Fin n // tag i = sigma}) (fun i => omega i.val)
      (fun i j hij => hω (Subtype.val_injective.ne hij))
      (fun i => by simpa only [i.property] using hfixed i.val)
      ((2 : ℝ)^l.2) U hX hU (fun i => hcond i.val) c hcband
    have hnorm (i : Fin n) :
        ‖∑ I ∈ B l, b I * (omega i).character I.val‖^2 ≤
          ‖∑ a ∈ c.support, c a * (omega i).character a.val‖^2 := by
      rw [hsplit (omega i), norm_mul]
      have hχ := RayUnitary.ray_character_norm_le_one F (omega i).conductor
        (omega i).conductor_ne_zero (omega i).character l.1.val.val
      have hmul := mul_le_mul_of_nonneg_right hχ
        (norm_nonneg (∑ a ∈ c.support, c a * (omega i).character a.val))
      simp only [one_mul] at hmul
      exact pow_le_pow_left₀ (by positivity) hmul 2
    have hfilter : (∑ i : Fin n with tag i = sigma,
        ‖∑ a ∈ c.support, c a * (omega i).character a.val‖^2) =
        ∑ i : {i : Fin n // tag i = sigma},
          ‖∑ a ∈ c.support, c a * (omega i.val).character a.val‖^2 := by
      apply Finset.sum_subtype
      simp
    calc
      _ ≤ ∑ i : Fin n with tag i = sigma,
          ‖∑ a ∈ c.support, c a * (omega i).character a.val‖^2 :=
        Finset.sum_le_sum (fun i _ => hnorm i)
      _ ≤ K sigma hσ * ((2 : ℝ)^l.2 + U^2) * ∑ a ∈ c.support, ‖c a‖^2 := by
        rw [hfilter]
        exact hbnd
      _ ≤ Ks sigma * (2 * N + U^2) * ∑ I ∈ B l, ‖b I‖^2 := by
        rw [hce]
        simp only [Ks, dif_pos hσ]
        gcongr
        · exact hKpos sigma hσ
        · exact (hLbounds l hl).2.2
  have hblockall : ∀ l ∈ L,
      (∑ i : Fin n, ‖∑ I ∈ B l, b I * (omega i).character I.val‖^2) ≤
        Ksum * (2 * N + U^2) * ∑ I ∈ B l, ‖b I‖^2 := by
    intro l hl
    rw [← Finset.sum_fiberwise_of_maps_to (fun i _ => htagfin i)
      (fun i => ‖∑ I ∈ B l, b I * (omega i).character I.val‖^2)]
    calc
      _ ≤ ∑ sigma ∈ hL.toFinset,
          Ks sigma * (2 * N + U^2) * ∑ I ∈ B l, ‖b I‖^2 :=
        Finset.sum_le_sum (fun sigma hs => hblock l hl sigma hs)
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hcs : (∑ i : Fin n,
      ‖∑ I ∈ b.support, b I * (omega i).character I.val‖^2) ≤
      (L.card : ℝ) * ∑ l ∈ L, ∑ i : Fin n,
        ‖∑ I ∈ B l, b I * (omega i).character I.val‖^2 := by
    calc
      _ ≤ ∑ i : Fin n, (L.card : ℝ) * ∑ l ∈ L,
          ‖∑ I ∈ B l, b I * (omega i).character I.val‖^2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← hsum (fun I => (omega i).character I.val)]
        exact finite_cauchy_schwarz L (fun l => ∑ I ∈ B l, b I * (omega i).character I.val)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
  calc
    _ ≤ (L.card : ℝ) * ∑ l ∈ L, ∑ i : Fin n,
          ‖∑ I ∈ B l, b I * (omega i).character I.val‖^2 := hcs
    _ ≤ (L.card : ℝ) * ∑ l ∈ L,
          Ksum * (2 * N + U^2) * ∑ I ∈ B l, ‖b I‖^2 := by
      gcongr with l hl
      exact hblockall l hl
    _ = (L.card : ℝ) * (Ksum * (2 * N + U^2)) *
          ∑ I ∈ b.support, ‖b I‖^2 := by
      rw [← Finset.mul_sum, hE]
      ring
    _ ≤ (2 * D0 * (Ksum + 1)) * (1 + Real.log N) ^ (A.Sf.card + 1) *
          (N + U ^ 2) * ∑ I ∈ b.support, ‖b I‖ ^ 2 := by
      have hlog0 : 0 ≤ (1 + Real.log N)^(A.Sf.card+1) :=
        pow_nonneg (by linarith [Real.log_nonneg (show 1 ≤ N by linarith)]) _
      have hN0 : 0 ≤ N := by linarith
      have hU0 : 0 ≤ U^2 := sq_nonneg U
      have hfac : Ksum * (2 * N + U^2) ≤ 2 * (Ksum+1) * (N+U^2) := by
        nlinarith
      have hener0 : 0 ≤ ∑ I ∈ b.support, ‖b I‖^2 := by positivity
      calc
        _ ≤ (D0 * (1 + Real.log N)^(A.Sf.card+1)) *
              (Ksum * (2 * N + U^2)) * ∑ I ∈ b.support, ‖b I‖^2 := by
          gcongr
        _ ≤ (D0 * (1 + Real.log N)^(A.Sf.card+1)) *
              (2 * (Ksum+1) * (N+U^2)) * ∑ I ∈ b.support, ‖b I‖^2 := by
          gcongr
        _ = _ := by ring

private theorem logarithmic_power_absorption (m : ℕ) (hm : 0 < m)
    (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 2 ≤ N →
      (1 + Real.log N)^m ≤ C * N^e := by
  let d := e / (m : ℝ)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hd : 0 < d := div_pos he hmR
  refine ⟨(1 + 1 / d)^m, pow_pos (by positivity) _, ?_⟩
  intro N hN
  have hN0 : 0 ≤ N := by linarith
  have hpow : 1 ≤ N^d := Real.one_le_rpow (by linarith) hd.le
  have hlog := Real.log_le_rpow_div hN0 hd
  have hbase : 1 + Real.log N ≤ (1 + 1 / d) * N^d := by
    calc
      1 + Real.log N ≤ N^d + N^d / d := add_le_add hpow hlog
      _ = (1 + 1 / d) * N^d := by ring
  have h := pow_le_pow_left₀
    (by linarith [Real.log_nonneg (show 1 ≤ N by linarith)]) hbase m
  rw [mul_pow] at h
  have hp : (N^d)^m = N^e := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
    congr 1
    dsimp [d]
    field_simp
  rwa [hp] at h

theorem detector_logarithmic_sieve_gluing_epsilon
    (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (C0 : ℝ) (hC0 : 0 < C0)
    (L_S : Set (FixedSResidue.FullLocalCharacters A)) (hL : L_S.Finite)
    (hDyadic : ∀ sigma ∈ L_S, HasExteriorDyadicConductorSieve F A sigma C0)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ C_epsilon : ℝ, 0 < C_epsilon ∧
      ∀ (N U : ℝ), 2 ≤ N → 2 ≤ U →
        ∀ (n : ℕ) (omega : Fin n → PrimitiveFrequencyCharacter F),
          Pairwise (fun i j =>
            ¬ samePrimitiveFrequencyCharacter F (omega i) (omega j)) →
          (∀ i : Fin n, ∃ sigma ∈ L_S,
            HasFixedFullSLocalTuple F A (omega i) sigma) →
          (∀ i : Fin n, (Ideal.absNorm (omega i).conductor : ℝ) ≤ C0 * U) →
          ∀ b : NonzeroIdeal F →₀ ℂ,
            (∀ I ∈ b.support, (Ideal.absNorm I.val : ℝ) ≤ N) →
            (∑ i : Fin n,
              ‖∑ I ∈ b.support, b I * (omega i).character I.val‖ ^ 2) ≤
              C_epsilon * (N + U ^ 2) * (N * U) ^ epsilon *
                ∑ I ∈ b.support, ‖b I‖ ^ 2 := by
  obtain ⟨D, hD, hbound⟩ :=
    detector_logarithmic_sieve_gluing F A C0 hC0 L_S hL hDyadic
  obtain ⟨C, hC, hlog⟩ :=
    logarithmic_power_absorption (A.Sf.card + 1) (by omega) epsilon hepsilon
  refine ⟨D * C, mul_pos hD hC, ?_⟩
  intro N U hN hU n omega hω htype hcond b hb
  have hfirst := hbound N U hN hU n omega hω htype hcond b hb
  have hNU : N ≤ N * U := by nlinarith
  have hpow : N ^ epsilon ≤ (N * U) ^ epsilon :=
    Real.rpow_le_rpow (by linarith) hNU hepsilon.le
  have hNUSq : 0 ≤ N + U ^ 2 := by positivity
  have henergy : 0 ≤ ∑ I ∈ b.support, ‖b I‖ ^ 2 := by positivity
  calc
    _ ≤ D * (1 + Real.log N) ^ (A.Sf.card + 1) * (N + U ^ 2) *
          ∑ I ∈ b.support, ‖b I‖ ^ 2 := hfirst
    _ ≤ (D * C) * (N + U ^ 2) * (N * U) ^ epsilon *
          ∑ I ∈ b.support, ‖b I‖ ^ 2 := by
      calc
        _ ≤ D * (C * N ^ epsilon) * (N + U ^ 2) *
              ∑ I ∈ b.support, ‖b I‖ ^ 2 := by gcongr; exact hlog N hN
        _ ≤ D * (C * (N * U) ^ epsilon) * (N + U ^ 2) *
              ∑ I ∈ b.support, ‖b I‖ ^ 2 := by gcongr
        _ = _ := by ring

end
end DedekindZetaZeroFree.Detector

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.HeightPrefixMaximalBounds
section







namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField Classical

def detectorDyadicPrefix (F : Type) [Field F] [NumberField F]
    (b ω : Ideal (𝓞 F) → ℂ) (N y t : ℝ) : ℂ :=
  ∑ᶠ J : Ideal (𝓞 F),
    if J ≠ ⊥ ∧ N < (Ideal.absNorm J : ℝ) ∧ (Ideal.absNorm J : ℝ) ≤ y then
      b J * ω J * (Ideal.absNorm J : ℂ) ^ (-Complex.I * (t : ℂ))
    else 0

def detectorDyadicSupport (F : Type) [Field F] [NumberField F]
    (b : Ideal (𝓞 F) → ℂ) (N : ℝ) : Prop :=
  ∀ J, ¬ (J ≠ ⊥ ∧ N < (Ideal.absNorm J : ℝ) ∧ (Ideal.absNorm J : ℝ) ≤ 2 * N) →
    b J = 0

def detectorDyadicCoefficientMass (F : Type) [Field F] [NumberField F]
    (b : Ideal (𝓞 F) → ℂ) (N : ℝ) : ℝ :=
  ∑ᶠ J : Ideal (𝓞 F),
    if J ≠ ⊥ ∧ N < (Ideal.absNorm J : ℝ) ∧ (Ideal.absNorm J : ℝ) ≤ 2 * N then
      ‖b J‖ ^ 2 else 0

def detectorPrefixMaximum (F : Type) [Field F] [NumberField F]
    (b ω : Ideal (𝓞 F) → ℂ) (N t : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ y ∈ Set.Icc N (2 * N),
    v = ‖detectorDyadicPrefix F b ω N y t‖ ^ 2}

def detectorHeightPrefixMaximum (F : Type) [Field F] [NumberField F]
    (b ω : Ideal (𝓞 F) → ℂ) (N T : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ t ∈ Set.Icc (-T) T, v = detectorPrefixMaximum F b ω N t}

theorem detectorDyadicCoefficientMass_expression (F : Type) [Field F] [NumberField F]
    (b : Ideal (𝓞 F) → ℂ) (N : ℝ) :
    detectorDyadicCoefficientMass F b N = DetectorMaximalExpressions.mass F b N := rfl

theorem detectorHeightPrefixMaximum_expression (F : Type) [Field F] [NumberField F]
    (b ω : Ideal (𝓞 F) → ℂ) (N T : ℝ) :
    detectorHeightPrefixMaximum F b ω N T = DetectorMaximalExpressions.heightMaximum F b ω N T := rfl

theorem detectorDyadicCoefficientMass_nonneg (F : Type) [Field F] [NumberField F]
    (b : Ideal (𝓞 F) → ℂ) (N : ℝ) : 0 ≤ detectorDyadicCoefficientMass F b N := by
  apply finsum_nonneg
  intro J
  split_ifs <;> positivity

theorem ball_finite (F : Type) [Field F] [NumberField F] (X : ℝ) :
    {J : Ideal (𝓞 F) | J ≠ ⊥ ∧ (Ideal.absNorm J : ℝ) ≤ X}.Finite := by
  apply (Ideal.finite_setOfPred_absNorm_le ⌈X⌉₊).subset
  intro J hJ
  exact Nat.cast_le.mp (hJ.2.trans (Nat.le_ceil X))
def ball (F : Type) [Field F] [NumberField F] (N : ℝ) : Finset (Ideal (𝓞 F)) :=
  (ball_finite F (2 * N)).toFinset
def active (F : Type) [Field F] [NumberField F] (N y : ℝ) :=
  (ball F N).filter (fun J => N < (Ideal.absNorm J : ℝ) ∧ (Ideal.absNorm J : ℝ) ≤ y)
def poly (F : Type) [Field F] [NumberField F]
    (b ω : Ideal (𝓞 F) → ℂ) (B : Finset (Ideal (𝓞 F))) (t : ℝ) : ℂ :=
  ∑ J ∈ B, b J * ω J * (Ideal.absNorm J : ℂ) ^ (-Complex.I * (t : ℂ))
private theorem prefix_eq (F : Type) [Field F] [NumberField F]
    (b ω : Ideal (𝓞 F) → ℂ) (N y t : ℝ) (hy : y ≤ 2 * N) :
    detectorDyadicPrefix F b ω N y t = poly F b ω (active F N y) t := by
  unfold detectorDyadicPrefix poly active
  rw [finsum_eq_sum_of_support_subset _ (s := ball F N)]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro J hJ
    have hJ' : J ≠ ⊥ ∧ (Ideal.absNorm J : ℝ) ≤ 2 * N := by
      simpa [ball] using hJ
    simp [hJ'.1]
  · intro J hJ
    simp only [Function.mem_support, ne_eq] at hJ
    have h : J ≠ ⊥ ∧ N < (Ideal.absNorm J : ℝ) ∧ (Ideal.absNorm J : ℝ) ≤ y := by
      by_contra hc
      simp [hc] at hJ
    simpa [ball] using And.intro h.1 (h.2.2.trans hy)
private theorem poly_cont (F : Type) [Field F] [NumberField F]
    (b ω : Ideal (𝓞 F) → ℂ) (B : Finset (Ideal (𝓞 F)))
    (hB : ∀ J ∈ B, J ≠ ⊥) : Continuous (poly F b ω B) := by
  unfold poly
  apply continuous_finsetSum
  intro J hJ
  apply Continuous.mul continuous_const
  apply Continuous.const_cpow
  · fun_prop
  · left
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr (hB J hJ))
def prefixSets (F : Type) [Field F] [NumberField F] (N : ℝ) : Set (Finset (Ideal (𝓞 F))) :=
  active F N '' Set.Icc N (2 * N)
private theorem sets_finite (F : Type) [Field F] [NumberField F] (N : ℝ) :
    (prefixSets F N).Finite := by
  apply (ball F N).powerset.finite_toSet.subset
  rintro B ⟨y, hy, rfl⟩
  exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
private theorem sets_nonempty (F : Type) [Field F] [NumberField F] (N : ℝ) (hN : 2 ≤ N) :
    (prefixSets F N).Nonempty := by
  exact ⟨active F N N, N, ⟨le_rfl, by linarith⟩, rfl⟩
private theorem values_eq (F : Type) [Field F] [NumberField F]
    (b ω : Ideal (𝓞 F) → ℂ) (N t : ℝ) :
    {v : ℝ | ∃ y ∈ Set.Icc N (2 * N), v = ‖detectorDyadicPrefix F b ω N y t‖ ^ 2} =
      (fun B => ‖poly F b ω B t‖ ^ 2) '' prefixSets F N := by
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨active F N y, ⟨y, hy, rfl⟩, by rw [prefix_eq F b ω N y t hy.2]⟩
  · rintro ⟨B, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, by rw [prefix_eq F b ω N y t hy.2]⟩

theorem detectorPrefixMaximum_attained (F : Type) [Field F] [NumberField F]
    (b ω : Ideal (𝓞 F) → ℂ) (N t : ℝ) (hN : 2 ≤ N) :
    ∃ y ∈ Set.Icc N (2 * N),
      detectorPrefixMaximum F b ω N t = ‖detectorDyadicPrefix F b ω N y t‖ ^ 2 ∧
      ∀ z ∈ Set.Icc N (2 * N),
        ‖detectorDyadicPrefix F b ω N z t‖ ^ 2 ≤ detectorPrefixMaximum F b ω N t := by
  have hv := values_eq F b ω N t
  have hf : {v : ℝ | ∃ y ∈ Set.Icc N (2 * N), v = ‖detectorDyadicPrefix F b ω N y t‖ ^ 2}.Finite := by
    rw [hv]
    exact (sets_finite F N).image _
  have hn : {v : ℝ | ∃ y ∈ Set.Icc N (2 * N), v = ‖detectorDyadicPrefix F b ω N y t‖ ^ 2}.Nonempty := by
    rw [hv]
    exact (sets_nonempty F N hN).image _
  obtain ⟨y, hy, he⟩ := hf.isCompact.sSup_mem hn
  refine ⟨y, hy, he, ?_⟩
  intro z hz
  exact le_csSup hf.bddAbove ⟨z, hz, rfl⟩

private theorem max_cont (F : Type) [Field F] [NumberField F]
    (b ω : Ideal (𝓞 F) → ℂ) (N : ℝ) (hN : 2 ≤ N) :
    Continuous (detectorPrefixMaximum F b ω N) := by
  let S := (sets_finite F N).toFinset
  have hS : S.Nonempty := by
    simpa [S] using sets_nonempty F N hN
  have he : detectorPrefixMaximum F b ω N =
      fun t => S.sup' hS (fun B => ‖poly F b ω B t‖ ^ 2) := by
    funext t
    rw [Finset.sup'_eq_csSup_image]
    simp only [S, Set.Finite.coe_toFinset]
    exact values_eq F b ω N t ▸ rfl
  rw [he]
  apply Continuous.finset_sup'_apply hS
  intro B hB
  apply Continuous.pow
  apply Continuous.norm
  apply poly_cont F b ω B
  intro J hJ
  have hb : B ∈ prefixSets F N := by simpa [S] using hB
  obtain ⟨y, hy, rfl⟩ := hb
  have hj : J ∈ ball F N := (Finset.mem_filter.mp hJ).1
  exact (show J ≠ ⊥ ∧ (Ideal.absNorm J : ℝ) ≤ 2 * N by simpa [ball] using hj).1

theorem detectorHeightPrefixMaximum_attained (F : Type) [Field F] [NumberField F]
    (b ω : Ideal (𝓞 F) → ℂ) (N T : ℝ) (hN : 2 ≤ N) (hT : 1 ≤ T) :
    ∃ t ∈ Set.Icc (-T) T,
      detectorHeightPrefixMaximum F b ω N T = detectorPrefixMaximum F b ω N t ∧
      ∀ u ∈ Set.Icc (-T) T,
        detectorPrefixMaximum F b ω N u ≤ detectorHeightPrefixMaximum F b ω N T := by
  obtain ⟨t, ht, he, hm⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge
    (f := detectorPrefixMaximum F b ω N) (Set.nonempty_Icc.mpr (by linarith : -T ≤ T))
    (max_cont F b ω N hN).continuousOn
  have hset : {v : ℝ | ∃ t ∈ Set.Icc (-T) T, v = detectorPrefixMaximum F b ω N t} =
      (detectorPrefixMaximum F b ω N) '' Set.Icc (-T) T := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_image]
    exact exists_congr (fun t => and_congr_right (fun ht => eq_comm))
  refine ⟨t, ht, ?_, ?_⟩
  · change sSup {v : ℝ | ∃ t ∈ Set.Icc (-T) T, v = detectorPrefixMaximum F b ω N t} = _
    rw [hset]
    exact he
  · intro u hu
    rw [detectorHeightPrefixMaximum, hset, he]
    exact hm u hu

theorem detector_maximal_sieve (F : Type) [Field F] [NumberField F]
    (ε C₀ : ℝ) (hε : 0 < ε) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ι : Type*) [Fintype ι] (ω : ι → Ideal (𝓞 F) → ℂ)
        (U N T : ℝ) (b : Ideal (𝓞 F) → ℂ),
        2 ≤ U → 2 ≤ N → 1 ≤ T →
        (∀ (M : ℝ) (c : Ideal (𝓞 F) → ℂ), 2 ≤ M →
          (∀ J, ¬ (J ≠ ⊥ ∧ (Ideal.absNorm J : ℝ) ≤ M) → c J = 0) →
          (∑ i : ι, ‖∑ᶠ J : Ideal (𝓞 F),
            if J ≠ ⊥ ∧ (Ideal.absNorm J : ℝ) ≤ M then c J * ω i J else 0‖ ^ 2) ≤
            C₀ * (M + U ^ 2) * (M * U) ^ (ε / 2) *
              (∑ᶠ J : Ideal (𝓞 F),
                if J ≠ ⊥ ∧ (Ideal.absNorm J : ℝ) ≤ M then ‖c J‖ ^ 2 else 0)) →
        detectorDyadicSupport F b N →
        (∑ i : ι, detectorHeightPrefixMaximum F b (ω i) N T) ≤
          C * (T + 1) * (N + U ^ 2) * (N * U) ^ ε *
            detectorDyadicCoefficientMass F b N := by
  obtain ⟨A, hA, hmax⟩ := DetectorMaximalIdealAdapter.ideal_operator_maximal
  obtain ⟨D, hD, hcard⟩ := DetectorMaximalIdealAdapter.card_bound F
  obtain ⟨B, hB, habs⟩ := LogAbsorption.log_absorption_linear_two D hD.le hε
  refine ⟨2 * A * C₀ * B, by positivity, ?_⟩
  intro ι _ ω U N T b hU hN hT hSieve _hsupport
  have hop : ∀ c : Ideal (𝓞 F) → ℂ,
      (∀ J, J ∉ DetectorMaximalIdealAdapter.dyad F N → c J = 0) →
      (∑ i : ι, ‖∑ᶠ J : Ideal (𝓞 F),
        if J ≠ ⊥ ∧ (Ideal.absNorm J : ℝ) ≤ 2 * N then c J * ω i J else 0‖ ^ 2) ≤
          C₀ * (2 * N + U ^ 2) * (2 * N * U) ^ (ε / 2) *
          (∑ᶠ J : Ideal (𝓞 F),
            if J ≠ ⊥ ∧ (Ideal.absNorm J : ℝ) ≤ 2 * N then ‖c J‖ ^ 2 else 0) := by
    intro c hc
    apply hSieve (2 * N) c (by linarith)
    intro J hJ
    apply hc J
    intro hd
    have hj := (DetectorMaximalIdealAdapter.mem_dyad F N J).mp hd
    exact hJ ⟨hj.1, hj.2.2⟩
  have hh := hmax F ι ω N T (C₀ * (2 * N + U ^ 2) * (2 * N * U) ^ (ε / 2))
    (Real.log (2 * N)) hN (by linarith) (by positivity)
    (Real.log_nonneg (by linarith)) (DetectorMaximalIdealAdapter.log_bound F N hN) hop b
  simp only [← detectorHeightPrefixMaximum_expression,
    ← detectorDyadicCoefficientMass_expression] at hh
  have ha := habs (DetectorMaximalIdealAdapter.dyad F N).card N U hN hU (hcard N hN)
  have hn : 0 ≤ A * C₀ * (T + 1) * (2 * N + U ^ 2) * detectorDyadicCoefficientMass F b N :=
    mul_nonneg (by positivity) (detectorDyadicCoefficientMass_nonneg F b N)
  have he := mul_le_mul_of_nonneg_left ha hn
  have hstep : (∑ i, detectorHeightPrefixMaximum F b (ω i) N T) ≤
      A * C₀ * B * (T + 1) * (2 * N + U ^ 2) * (N * U) ^ ε *
        detectorDyadicCoefficientMass F b N := by
    apply hh.trans
    convert he using 1 <;> ring
  have hc : 2 * N + U ^ 2 ≤ 2 * (N + U ^ 2) := by nlinarith [sq_nonneg U]
  have hnonneg : 0 ≤ A * C₀ * B * (T + 1) * (N * U) ^ ε *
      detectorDyadicCoefficientMass F b N :=
    mul_nonneg (by positivity) (detectorDyadicCoefficientMass_nonneg F b N)
  exact hstep.trans (by
    convert mul_le_mul_of_nonneg_left hc hnonneg using 1 <;> ring)

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.ExceptionalZeros.BlockEnergyCounts
section











set_option synthInstance.maxHeartbeats 160000

section

namespace DedekindZetaZeroFree.Detector.ExceptionalBlockEnergy

noncomputable section
open scoped NumberField Classical

def blockCoefficients (F : Type) [Field F] [NumberField F]
    (X N : ℝ) (n : Ideal (𝓞 F)) : ℂ :=
  if n ≠ ⊥ ∧ N < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ 2 * N then
    (truncatedIdealMoebius F X n : ℂ) *
      (Ideal.absNorm n : ℂ) ^ (-(249 / 250 : ℂ))
  else 0

def blockEnergy (F : Type) [Field F] [NumberField F]
    (ω : Ideal (𝓞 F) → ℂ) (ρ X : ℝ) (j : ℕ) : ℝ :=
  detectorHeightPrefixMaximum F (blockCoefficients F X ((2 : ℝ)^j)) ω
    ((2 : ℝ)^j) (4 * X^ρ)

end
end DedekindZetaZeroFree.Detector.ExceptionalBlockEnergy

end

section

namespace DedekindZetaZeroFree.Detector.ExceptionalBlockEnergy

noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

theorem uniform_zero_block_detection
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F),
      ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S)
    [IsPrincipalIdealRing (S.integer F)]
    (η : PrimitiveFrequencyCharacter F) (hηS : conductorSupportedOn F S η) :
    ∃ (ρ X₀ c : ℝ), 0 < ρ ∧ ρ < 1 / 10 ∧ 2 ≤ X₀ ∧ 0 < c ∧
      ∀ (U : FrequencyRepresentatives F S)
        (K : KummerFrequencyFamily F ζ12 ι S U)
        (T : TwistedFrequencyFamily F ζ12 ι S U K η)
        (X : ℝ), X₀ ≤ X →
        ∀ u : U.carrier, u ∈ frequencyDyad F S U X →
          ¬ (T.denominator u).character.IsPrincipal →
          (∃ D : NonprincipalRayHeckeData F (T.denominator u).conductor
              (T.denominator u).character,
            ∃ s : ℂ, (249 / 250 : ℝ) ≤ s.re ∧
              |s.im| ≤ 4 * X ^ ρ ∧ D.L s = 0) →
          ∃ j ∈ detector_sz_dyadicIndices X,
            (c / (1 + Real.log X))^2 ≤
              blockEnergy F (T.denominator u).character ρ X j := by
  classical
  have htc : NumberField.IsTotallyComplex F :=
    NumberField.nrRealPlaces_eq_zero_iff.mp
      (NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
        (by norm_num) hζ12)
  obtain ⟨C, hC, hcond⟩ :=
    frequency_denominator_conductor_bound F ζ12 hζ12 ι S hS hSix η hηS
  let C₀ : ℝ := 2 * C
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  let A : ℝ := (detector_convexity_bridge F htc C₀ hC₀).choose
  have hA : 0 ≤ A :=
    (detector_convexity_bridge F htc C₀ hC₀).choose_spec.1
  let ρ : ℝ := min (1 / 10) (1 / (A + 1)) / 2
  have hm : 0 < min (1 / 10 : ℝ) (1 / (A + 1)) := by
    apply lt_min <;> positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρhi : ρ < min (1 / 10) (1 / (A + 1)) := by dsimp [ρ]; linarith
  obtain ⟨c, hc, X₀, hX₀, hdetect⟩ :=
    detector_smoothed_zero F htc C₀ hC₀ ρ hρ hρhi
  refine ⟨ρ, X₀, c, hρ, hρhi.trans_le (min_le_left _ _), hX₀, hc, ?_⟩
  intro U K T X hX u hu hnon hzero
  have hX2 : 2 ≤ X := hX₀.trans hX
  have hnorm : (Ideal.absNorm (T.denominator u).conductor : ℝ) ≤ C₀ * X := by
    have hu' : (frequencySNorm F S U u : ℝ) < 2 * X := hu.2
    calc
      _ ≤ C * (frequencySNorm F S U u : ℝ) := hcond U K T u
      _ ≤ C * (2 * X) := mul_le_mul_of_nonneg_left hu'.le hC.le
      _ = C₀ * X := by dsimp [C₀]; ring
  obtain ⟨D, s, hsre, hsim, hs⟩ := hzero
  have hsform : (s.re : ℂ) + Complex.I * (s.im : ℂ) = s := by
    simpa only [mul_comm] using Complex.re_add_im s
  obtain ⟨j, hj, hlo, hhi, y, hy, hprefix⟩ :=
    hdetect X hX (T.denominator u).conductor (T.denominator u).conductor_ne_zero
      (T.denominator u).character (T.denominator u).primitive hnon hnorm
      D s.re s.im hsre hsim (by rwa [hsform])
  have hN : 2 ≤ (2 : ℝ)^j := by nlinarith [sq_nonneg (X - 2)]
  have hy' : y ∈ Set.Icc ((2 : ℝ)^j) (2 * (2 : ℝ)^j) := by
    simpa only [pow_succ, mul_comm] using hy
  have hT : 1 ≤ 4 * X ^ ρ := by
    have := Real.one_le_rpow (show 1 ≤ X by linarith) hρ.le
    linarith
  have ht : s.im ∈ Set.Icc (-(4 * X ^ ρ)) (4 * X ^ ρ) := abs_le.mp hsim
  have heq : detectorDyadicPrefix F (blockCoefficients F X ((2 : ℝ)^j))
      (T.denominator u).character ((2 : ℝ)^j) y s.im =
      ∑ n ∈ (ideals_bounded_norm_finite F y).toFinset.filter
          (fun n => (2 : ℝ)^j < (Ideal.absNorm n : ℝ)),
        (truncatedIdealMoebius F X n : ℂ) * (T.denominator u).character n *
          (Ideal.absNorm n : ℂ) ^
            (-(249 / 250 : ℂ) - Complex.I * (s.im : ℂ)) := by
    unfold detectorDyadicPrefix
    rw [finsum_eq_sum_of_support_subset _ (s := (ideals_bounded_norm_finite F y).toFinset)]
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      have hn' : n ≠ ⊥ ∧ (Ideal.absNorm n : ℝ) ≤ y := by simpa using hn
      by_cases hnj : (2 : ℝ)^j < (Ideal.absNorm n : ℝ)
      · have hn2 : (Ideal.absNorm n : ℝ) ≤ 2 * (2 : ℝ)^j := hn'.2.trans hy'.2
        have hn0 : (Ideal.absNorm n : ℂ) ≠ 0 := by
          exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr hn'.1)
        simp only [blockCoefficients, hn'.1, hnj, hn'.2, hn2, ne_eq,
          not_false_eq_true, and_self, and_true, ↓reduceIte]
        rw [sub_eq_add_neg, Complex.cpow_add _ _ hn0]
        ring
      · simp [hnj]
    · intro n hn
      have hn' : n ≠ ⊥ ∧ (2 : ℝ)^j < (Ideal.absNorm n : ℝ) ∧
          (Ideal.absNorm n : ℝ) ≤ y := by
        by_contra hh
        simp [hh, Function.mem_support] at hn
      simpa using And.intro hn'.1 hn'.2.2
  obtain ⟨z, hz, hez, hmax⟩ := detectorPrefixMaximum_attained F
    (blockCoefficients F X ((2 : ℝ)^j)) (T.denominator u).character
    ((2 : ℝ)^j) s.im hN
  obtain ⟨t, ht', het, hheight⟩ := detectorHeightPrefixMaximum_attained F
    (blockCoefficients F X ((2 : ℝ)^j)) (T.denominator u).character
    ((2 : ℝ)^j) (4 * X ^ ρ) hN hT
  refine ⟨j, hj, ?_⟩
  have hlog : 0 < 1 + Real.log X := by
    have := Real.log_nonneg (show 1 ≤ X by linarith)
    linarith
  calc
    (c / (1 + Real.log X))^2 ≤
        ‖detectorDyadicPrefix F (blockCoefficients F X ((2 : ℝ)^j))
          (T.denominator u).character ((2 : ℝ)^j) y s.im‖^2 := by
      apply pow_le_pow_left₀ (by positivity)
      rwa [heq]
    _ ≤ detectorPrefixMaximum F (blockCoefficients F X ((2 : ℝ)^j))
        (T.denominator u).character ((2 : ℝ)^j) s.im := hmax y hy'
    _ ≤ blockEnergy F (T.denominator u).character ρ X j := hheight s.im ht

end
end DedekindZetaZeroFree.Detector.ExceptionalBlockEnergy

end

section

namespace DedekindZetaZeroFree.Detector.ExceptionalBlockEnergy

noncomputable section
open scoped NumberField Classical BigOperators
open IsDedekindDomain

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem primitive_sieve_finset_transfer_of_property
    (F : Type) [Field F] [NumberField F]
    (C Ccond N X ε : ℝ)
    (P : PrimitiveFrequencyCharacter F → Prop)
    (hbound : ∀ (n : ℕ) (ω : Fin n → PrimitiveFrequencyCharacter F),
      Pairwise (fun i j => ¬ samePrimitiveFrequencyCharacter F (ω i) (ω j)) →
      (∀ i, (Ideal.absNorm (ω i).conductor : ℝ) ≤ Ccond * X) →
      (∀ i, P (ω i)) →
      ∀ c : NonzeroIdeal F →₀ ℂ,
        (∀ I ∈ c.support, (Ideal.absNorm I.val : ℝ) ≤ N) →
        (∑ i, ‖∑ I ∈ c.support, c I * (ω i).character I.val‖ ^ 2) ≤
          C * (N + X ^ (2 : ℕ)) * (N * X) ^ ε * ∑ I ∈ c.support, ‖c I‖ ^ 2)
    {α : Type} (J : Finset α) (ω : α → PrimitiveFrequencyCharacter F)
    (hdist : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      ¬ samePrimitiveFrequencyCharacter F (ω i) (ω j))
    (hcond : ∀ i ∈ J, (Ideal.absNorm (ω i).conductor : ℝ) ≤ Ccond * X)
    (hP : ∀ i ∈ J, P (ω i))
    (B : Finset (Ideal (𝓞 F)))
    (hB : ∀ I ∈ B, I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ N)
    (b : Ideal (𝓞 F) → ℂ) :
    (∑ i ∈ J, ‖∑ I ∈ B, b I * (ω i).character I‖ ^ 2) ≤
      C * (N + X ^ (2 : ℕ)) * (N * X) ^ ε * ∑ I ∈ B, ‖b I‖ ^ 2 := by
  classical
  let D : Finset (NonzeroIdeal F) := B.attach.image (fun I => (⟨I.val, (hB I.val I.property).1⟩ : NonzeroIdeal F))
  have hD (I : NonzeroIdeal F) : I ∈ D ↔ I.val ∈ B := by
    simp only [D, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨I, rfl⟩
      exact I.property
    · intro hI
      exact ⟨⟨I.val, hI⟩, Subtype.ext rfl⟩
  let c : NonzeroIdeal F →₀ ℂ := Finsupp.onFinset D
    (fun I => if I ∈ D then b I.val else 0) (by
      intro I hI
      by_contra hn
      simp [hn] at hI)
  have hc : c.support ⊆ D := Finsupp.support_onFinset_subset
  have hcval (I : NonzeroIdeal F) (hI : I ∈ D) : c I = b I.val := by
    simp [c, hI]
  have sumD {M : Type} [AddCommMonoid M] (f : Ideal (𝓞 F) → M) :
      (∑ I ∈ D, f I.val) = ∑ I ∈ B, f I := by
    dsimp only [D]
    rw [Finset.sum_image]
    · exact Finset.sum_attach B f
    · intro I hI K hK h
      exact Subtype.ext (congrArg (fun I : NonzeroIdeal F => I.val) h)
  have sumChar (χ : PrimitiveFrequencyCharacter F) :
      (∑ I ∈ c.support, c I * χ.character I.val) =
        ∑ I ∈ B, b I * χ.character I := by
    calc
      _ = ∑ I ∈ D, c I * χ.character I.val := by
        apply Finset.sum_subset hc
        intro I hI hn
        rw [Finsupp.notMem_support_iff.mp hn, zero_mul]
      _ = ∑ I ∈ D, b I.val * χ.character I.val :=
        Finset.sum_congr rfl (fun I hI => by rw [hcval I hI])
      _ = _ := sumD (fun I => b I * χ.character I)
  have sumEnergy : (∑ I ∈ c.support, ‖c I‖ ^ 2) = ∑ I ∈ B, ‖b I‖ ^ 2 := by
    calc
      _ = ∑ I ∈ D, ‖c I‖ ^ 2 := by
        apply Finset.sum_subset hc
        intro I hI hn
        simp [Finsupp.notMem_support_iff.mp hn]
      _ = ∑ I ∈ D, ‖b I.val‖ ^ 2 :=
        Finset.sum_congr rfl (fun I hI => by rw [hcval I hI])
      _ = _ := sumD (fun I => ‖b I‖ ^ 2)
  let e := (Fintype.equivFin J).symm
  have h := hbound (Fintype.card J) (fun i => ω (e i).val)
    (fun i j hij => hdist _ (e i).property _ (e j).property
      (fun hh => hij (e.injective (Subtype.ext hh))))
    (fun i => hcond _ (e i).property) (fun i => hP _ (e i).property) c
    (fun I hI => (hB I.val ((hD I).mp (hc hI))).2)
  simp only [sumChar, sumEnergy] at h
  rw [e.sum_comp (fun i : J => ‖∑ I ∈ B, b I * (ω i.val).character I‖ ^ 2)] at h
  rw [Finset.sum_coe_sort J (fun i => ‖∑ I ∈ B, b I * (ω i).character I‖ ^ 2)] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem frequency_denominator_full_local_tuples
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F),
      ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S)
    [IsPrincipalIdealRing (S.integer F)]
    (η : PrimitiveFrequencyCharacter F) (hηS : conductorSupportedOn F S η)
    (A : SArithmeticData F) (hAS : (A.Sf : Set (HeightOneSpectrum (𝓞 F))) = S) :
    ∃ L : Set (FixedSResidue.FullLocalCharacters A), L.Finite ∧
      (∀ σ ∈ L, FixedSResidue.HasFiniteOrder A σ) ∧
      ∀ (U : FrequencyRepresentatives F S)
        (K : KummerFrequencyFamily F ζ12 ι S U)
        (T : TwistedFrequencyFamily F ζ12 ι S U K η) (u : U.carrier),
        ∃ σ ∈ L, HasFixedFullSLocalTuple F A (T.denominator u) σ := by
  classical
  obtain ⟨P, Q, hfin, hlocal⟩ :=
    frequency_rows_finite_ramified_local_types F ζ12 hζ12 ι S hS hSix η hηS
  let index : {v // v ∈ A.Sf} → S := fun v => ⟨v.val, hAS ▸ v.property⟩
  let R := Set.univ.pi (fun v : {v // v ∈ A.Sf} => Q (index v))
  have hR : R.Finite := Set.Finite.pi (fun v => (hfin (index v)).2)
  let tuple : ((v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ →ₜ* ℂˣ) →
      FixedSResidue.FullLocalCharacters A :=
    fun δ => (fun _ => 1, fun v => (δ v).toMonoidHom)
  let L := (tuple '' R) ∩ {σ | FixedSResidue.HasFiniteOrder A σ}
  refine ⟨L, (hR.image tuple).inter_of_left _, fun σ hσ => hσ.2, ?_⟩
  intro U K T u
  choose δ hδmem hδlocal using fun v : {v // v ∈ A.Sf} =>
    (hlocal U K T u (index v)).2
  have hδR : δ ∈ R := by
    intro v hv
    exact hδmem v
  have hfiniteOrder : FixedSResidue.HasFiniteOrder A (tuple δ) := by
    let χ := T.denominator u
    let hc := primitive12_totallyComplex F ζ12 hζ12
    let k := Nat.card (ClassFieldTheory.RayClassGroup
      (RayClassBridge.narrowIdealModulus F χ.conductor χ.conductor_ne_zero))
    refine ⟨k, RayClassBridge.ideleClassCharacter_exponent_pos F χ.conductor
      χ.conductor_ne_zero, ?_, ?_⟩
    · intro w x
      simp [tuple]
    · intro v x
      have hcan : Conductor.Raw.IsFrequencyLocalComponent F χ v.val
          (Conductor.canonicalFrequencyLocalCharacter F hc χ v.val) :=
        Conductor.LocalTwistSteps.idelic_restriction_is_raw_local_component
          F hc χ v.val _ (by intro x; rfl)
      have heq := Conductor.LocalTwistSteps.raw_local_component_unique
        F χ v.val (δ v) _ (hδlocal v) hcan
      change δ v x ^ k = 1
      rw [heq]
      exact Conductor.canonicalFrequencyLocalCharacter_pow_card F hc χ v.val x
  refine ⟨tuple δ, ⟨⟨δ, hδR, rfl⟩, hfiniteOrder⟩, ?_, ?_⟩
  · intro w
    rfl
  · intro v
    exact ⟨δ v, rfl, hδlocal v⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem raw_arithmetic_data_exists
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F),
      ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S) :
    ∃ A : SArithmeticData F, (A.Sf : Set (HeightOneSpectrum (𝓞 F))) = S := by
  classical
  refine ⟨{
    zeta12 := ζ12
    primitive_zeta12 := hζ12
    Sf := hS.toFinset
    S₀ := ∅
    bad_subset := Finset.empty_subset _
    modulus := ⊤
    modulus_ne_zero := top_ne_bot
    above_six := ?_
    modulus_support := ?_ }, hS.coe_toFinset⟩
  · intro v hv
    rw [hS.mem_toFinset]
    apply hSix
    letI : v.asIdeal.IsMaximal := v.isMaximal
    obtain ⟨p, n, hn, hpI, hp, hq⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    intro hcop
    have hpc : p.Coprime 6 := (Nat.coprime_pow_left_iff hn p 6).mp (hq ▸ hcop)
    obtain ⟨a, b, hab⟩ := (hpc.cast : IsCoprime (p : 𝓞 F) 6)
    have hone : (1 : 𝓞 F) ∈ v.asIdeal := by
      rw [← hab]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left a hpI) (v.asIdeal.mul_mem_left b hv)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hone)
  · intro v hv
    exact False.elim (v.isPrime.ne_top (top_le_iff.mp hv))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem unrestricted_balanced_section
    (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) [IsPrincipalIdealRing A.R] :
    ∃ K_bal : Set A.G, IsCompact K_bal ∧
      Nonempty (A.BalancedIdealSection ⊤ K_bal) := by
  classical
  obtain ⟨K, hK, hcover⟩ := A.exists_compact_balanced_cover
  let K_bal : Set A.G := Subtype.val '' K
  have hcompact : IsCompact K_bal := hK.image continuous_subtype_val
  have hex : ∀ I : A.Exterior, ∃ (r : A.R) (a : Fˣ),
      A.Generates I r ∧ (a : F) = (r : F) ∧
      A.diagonal a / A.radialSection (A.exteriorNorm I) (A.exteriorNorm_pos I) ∈ K_bal := by
    intro I
    let J := A.extendIdeal I
    let r := Submodule.IsPrincipal.generator J
    have hspan : Ideal.span {r} = J := Submodule.IsPrincipal.span_singleton_generator J
    have hr : r ≠ 0 := by
      intro h
      have hJ : J = ⊥ := by rw [← hspan, h]; simp
      have hJ0 : J ≠ ⊥ := A.extendIdeal_ne_zero I
      exact hJ0 hJ
    let a := Units.mk0 (r : F) (by exact_mod_cast hr)
    have ha : (a : F) = (r : F) := rfl
    have hg : A.Generates I r := ⟨hr, hspan⟩
    let y : A.G1 := ⟨A.diagonal a /
      A.radialSection (A.exteriorNorm I) (A.exteriorNorm_pos I),
        A.normalized_generator_mem_G1 I r hg a ha⟩
    obtain ⟨γ, hγ⟩ := hcover y
    have hΓ : (γ.val : A.G) ∈ A.Gamma := γ.property
    obtain ⟨v, hv, hvγ⟩ := hΓ
    obtain ⟨u, hu, huv⟩ := hv
    let ε : A.U := ⟨u, hu⟩
    let r' : A.R := r * (A.unitEquiv ε ^ 6 : A.Rˣ)
    let a' : Fˣ := a * u ^ 6
    have ha' : (a' : F) = (r' : F) := by
      simp [a', r', ha, SArithmeticData.unitEquiv, ε]
    have hr' : A.Generates I r' := by
      refine ⟨mul_ne_zero hr (Units.ne_zero _), ?_⟩
      rw [Ideal.span_singleton_mul_right_unit (Units.isUnit _) r]
      exact hspan
    refine ⟨r', a', hr', ha', ?_⟩
    refine ⟨γ.val * y, hγ, ?_⟩
    change (γ.val : A.G) * (y : A.G) = _
    rw [← hvγ, ← huv]
    simp only [y, a', map_mul, map_pow, powMonoidHom_apply, div_eq_mul_inv]
    ac_rfl
  choose r a hr ha hb using hex
  refine ⟨K_bal, hcompact, ⟨{
    generator := r
    fieldUnit := a
    generates := hr
    fieldUnit_coe := ha
    allowed := ?_
    balanced := hb}⟩⟩
  intro I
  trivial

private theorem frequency_conductor_sieve
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F),
      ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S)
    [IsPrincipalIdealRing (S.integer F)]
    (η : PrimitiveFrequencyCharacter F) (hηS : conductorSupportedOn F S η) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (U : FrequencyRepresentatives F S)
        (K : KummerFrequencyFamily F ζ12 ι S U)
        (T : TwistedFrequencyFamily F ζ12 ι S U K η)
        (X N : ℝ), 2 ≤ X → 2 ≤ N →
        ∀ (J : Finset U.carrier),
          (∀ u ∈ J, u ∈ frequencyDyad F S U X) →
          ∀ (B : Finset (Ideal (𝓞 F))),
            (∀ I ∈ B, I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ N) →
            ∀ b : Ideal (𝓞 F) → ℂ,
              (∑ u ∈ J, ‖∑ I ∈ B, b I * (T.denominator u).character I‖ ^ 2) ≤
                C * (N + X ^ (2 : ℕ)) * (N * X) ^ ε *
                  ∑ I ∈ B, ‖b I‖ ^ 2 := by
  classical
  obtain ⟨A, hAS⟩ := raw_arithmetic_data_exists F ζ12 hζ12 S hS hSix
  have hR : A.R = S.integer F := by rw [SArithmeticData.R, hAS]
  letI : IsPrincipalIdealRing A.R := hR ▸ inferInstance
  obtain ⟨K_bal, hK, ⟨s⟩⟩ := unrestricted_balanced_section F A
  obtain ⟨L, hL, hOrder, hType⟩ :=
    frequency_denominator_full_local_tuples F ζ12 hζ12 ι S hS hSix η hηS A hAS
  obtain ⟨Cd, hCd, hcond⟩ :=
    frequency_denominator_conductor_bound F ζ12 hζ12 ι S hS hSix η hηS
  have hCcond : 0 < 2 * Cd := by positivity
  have hDyadic : ∀ sigma ∈ L, HasExteriorDyadicConductorSieve F A sigma (2 * Cd) :=
    fun sigma hsigma =>
      hasExteriorDyadicConductorSieve_of_balancedSection F A ⊤ K_bal hK s sigma
        (hOrder sigma hsigma) (2 * Cd) hCcond
  intro ε hε
  obtain ⟨C, hC, hbound⟩ :=
    detector_logarithmic_sieve_gluing_epsilon F A (2 * Cd) hCcond L hL hDyadic ε hε
  refine ⟨C, hC, ?_⟩
  intro U K T X N hX hN J hJ B hB b
  have hcondJ : ∀ u ∈ J,
      (Ideal.absNorm (T.denominator u).conductor : ℝ) ≤ (2 * Cd) * X := by
    intro u hu
    have hq : (frequencySNorm F S U u : ℝ) < 2 * X := (hJ u hu).2
    calc
      (Ideal.absNorm (T.denominator u).conductor : ℝ) ≤
          Cd * (frequencySNorm F S U u : ℝ) := hcond U K T u
      _ ≤ Cd * (2 * X) := mul_le_mul_of_nonneg_left hq.le hCd.le
      _ = (2 * Cd) * X := by ring
  apply primitive_sieve_finset_transfer_of_property F C (2 * Cd) N X ε
    (fun ω => ∃ sigma ∈ L, HasFixedFullSLocalTuple F A ω sigma)
    (fun n ω hω hcondω htype c hc => hbound N X hN hX n ω hω htype hcondω c hc)
    J T.denominator ?_ hcondJ (fun u _ => hType U K T u) B hB b
  intro u hu v hv huv hsame
  exact huv (twisted_frequency_character_injective F ζ12 hζ12 ι S hS hSix
    U K η T u v hsame)

private theorem block_support (F : Type) [Field F] [NumberField F] (X N : ℝ) :
    detectorDyadicSupport F (blockCoefficients F X N) N := by
  intro n hn
  simp [blockCoefficients, hn]

private theorem block_mass (F : Type) [Field F] [NumberField F]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X N : ℝ, 2 ≤ X → 2 ≤ N →
      detectorDyadicCoefficientMass F (blockCoefficients F X N) N ≤
        C * N ^ (1 - 2 * (249 / 250 : ℝ) + ε) := by
  obtain ⟨C, hC, hdiv⟩ := ideal_divisor_bound F (ε / 2) (by positivity)
  obtain ⟨K, hK, hcount⟩ := ideal_norm_summation_bounds F
  refine ⟨C^2 * 2^ε * (2 * K), by positivity, ?_⟩
  intro X N hX hN
  have hN0 : 0 < N := by linarith
  let B := (ideals_bounded_norm_finite F (2 * N)).toFinset
  have hB (n : Ideal (𝓞 F)) : n ∈ B ↔ n ≠ ⊥ ∧ (Ideal.absNorm n : ℝ) ≤ 2 * N := by
    simp [B]
  have hpoint (n : Ideal (𝓞 F)) (hn : n ∈ B) :
      (if n ≠ ⊥ ∧ N < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ 2 * N then
        ‖blockCoefficients F X N n‖^2 else 0) ≤
        C^2 * (2 * N)^ε * N^(-2 * (249 / 250 : ℝ)) := by
    split_ifs with ha
    · have hn0 : 0 < (Ideal.absNorm n : ℝ) := lt_trans hN0 ha.2.1
      have hm : ‖(truncatedIdealMoebius F X n : ℂ)‖ ≤
          C * (Ideal.absNorm n : ℝ)^(ε/2) := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (truncatedIdealMoebius_abs_le F X hX n ha.1).trans (hdiv n ha.1)
      have hp : ‖(Ideal.absNorm n : ℂ)^(-(249 / 250 : ℂ))‖ =
          (Ideal.absNorm n : ℝ)^(-(249 / 250 : ℝ)) := by
        change ‖((Ideal.absNorm n : ℝ) : ℂ)^(-(249 / 250 : ℂ))‖ = _
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hn0]
        norm_num
      rw [blockCoefficients, if_pos ha, norm_mul, hp, mul_pow]
      have hm2 := pow_le_pow_left₀ (norm_nonneg _) hm 2
      rw [mul_pow] at hm2
      rw [← Real.rpow_natCast ((Ideal.absNorm n : ℝ)^(ε/2)) 2, ← Real.rpow_mul hn0.le] at hm2
      have he : ε / 2 * (2 : ℝ) = ε := by ring
      norm_num only [Nat.cast_ofNat] at hm2
      rw [he] at hm2
      have hd : ((Ideal.absNorm n : ℝ)^(-(249 / 250 : ℝ)))^2 ≤
          N^(-2 * (249 / 250 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
        convert Real.rpow_le_rpow_of_nonpos hN0 ha.2.1.le (by norm_num : -2 * (249 / 250 : ℝ) ≤ 0) using 1 <;> norm_num <;> ring
      have hu := Real.rpow_le_rpow (by positivity : 0 ≤ (Ideal.absNorm n : ℝ)) ha.2.2 hε.le
      exact (mul_le_mul hm2 hd (by positivity) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (sq_nonneg C)) (by positivity))
    · positivity
  unfold detectorDyadicCoefficientMass
  rw [finsum_eq_sum_of_support_subset _ (s := B)]
  · calc
      _ ≤ ∑ n ∈ B, C^2 * (2 * N)^ε * N^(-2 * (249 / 250 : ℝ)) := Finset.sum_le_sum hpoint
      _ = (B.card : ℝ) * (C^2 * (2 * N)^ε * N^(-2 * (249 / 250 : ℝ))) := by simp
      _ ≤ (K * (2 * N)) * (C^2 * (2 * N)^ε * N^(-2 * (249 / 250 : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hc := (hcount (2 * N) (by linarith)).1
        change (B.card : ℝ) ≤ _
        convert hc using 1
        congr 1
        exact (Set.ncard_eq_toFinset_card _ (ideals_bounded_norm_finite F (2 * N))).symm
      _ = (C^2 * 2^ε * (2 * K)) * N^(1 - 2 * (249 / 250 : ℝ) + ε) := by
        rw [Real.mul_rpow (by norm_num) hN0.le]
        rw [show 1 - 2 * (249 / 250 : ℝ) + ε = 1 + ε + (-2 * (249 / 250 : ℝ)) by ring,
          Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
        ring
  · intro n hn
    by_contra hnot
    have hb := mt (hB n).2 hnot
    have ha : ¬ (n ≠ ⊥ ∧ N < (Ideal.absNorm n : ℝ) ∧ (Ideal.absNorm n : ℝ) ≤ 2 * N) :=
      fun ha => hb ⟨ha.1, ha.2.2⟩
    simp [Function.mem_support, ha] at hn

theorem uniform_row_block_energy_bound
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F),
      ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S)
    [IsPrincipalIdealRing (S.integer F)]
    (η : PrimitiveFrequencyCharacter F) (hηS : conductorSupportedOn F S η)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (ρ : ℝ), 0 ≤ ρ →
      ∀ (U : FrequencyRepresentatives F S)
        (K : KummerFrequencyFamily F ζ12 ι S U)
        (T : TwistedFrequencyFamily F ζ12 ι S U K η)
        (X : ℝ), 2 ≤ X →
        ∀ (J : Finset U.carrier), (↑J : Set U.carrier) ⊆ frequencyDyad F S U X →
          ∀ j ∈ detector_sz_dyadicIndices X,
            (∑ u ∈ J, blockEnergy F (T.denominator u).character ρ X j) ≤
              D * X^(11 * (2 - 2 * (249 / 250 : ℝ)) + ρ + 23 * ε) := by
  obtain ⟨C₀, hC₀, hsieve⟩ := frequency_conductor_sieve F ζ12 hζ12 ι S hS hSix η hηS
    (ε / 2) (by positivity)
  obtain ⟨C, hC, hmax⟩ := detector_maximal_sieve F ε C₀ hε hC₀
  obtain ⟨Kc, hKc, hmass⟩ := block_mass F ε hε
  refine ⟨15 * C * Kc, by positivity, ?_⟩
  intro ρ hρ U K T X hX J hJ j hj
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  let N : ℝ := (2 : ℝ)^j
  have hband : X^2 / 2 < N ∧ N ≤ X^11 :=
    (detector_sz_dyadic_cover X hX).2.2.2.2.2.1 j hj
  have hN : 2 ≤ N := by
    have hx2 : 4 ≤ X^2 := by nlinarith
    linarith [hband.1]
  have hN0 : 0 < N := by linarith
  have hheight : 1 ≤ 4 * X^ρ := by
    have := Real.one_le_rpow hX1 hρ
    linarith
  have hop : ∀ (M : ℝ) (c : Ideal (𝓞 F) → ℂ), 2 ≤ M →
      (∀ n, ¬ (n ≠ ⊥ ∧ (Ideal.absNorm n : ℝ) ≤ M) → c n = 0) →
      (∑ u : J, ‖∑ᶠ n : Ideal (𝓞 F),
        if n ≠ ⊥ ∧ (Ideal.absNorm n : ℝ) ≤ M then
          c n * (T.denominator u.val).character n else 0‖^2) ≤
        C₀ * (M + X^2) * (M * X)^(ε/2) *
          (∑ᶠ n : Ideal (𝓞 F),
            if n ≠ ⊥ ∧ (Ideal.absNorm n : ℝ) ≤ M then ‖c n‖^2 else 0) := by
    intro M c hM hc
    let B := (ideals_bounded_norm_finite F M).toFinset
    have hB (n : Ideal (𝓞 F)) : n ∈ B ↔ n ≠ ⊥ ∧ (Ideal.absNorm n : ℝ) ≤ M := by
      simp [B]
    have hpoly (u : U.carrier) :
        (∑ᶠ n : Ideal (𝓞 F), if n ≠ ⊥ ∧ (Ideal.absNorm n : ℝ) ≤ M then
          c n * (T.denominator u).character n else 0) =
            ∑ n ∈ B, c n * (T.denominator u).character n := by
      rw [finsum_eq_sum_of_support_subset _ (s := B)]
      · apply Finset.sum_congr rfl
        intro n hn
        rw [if_pos ((hB n).mp hn)]
      · intro n hn
        by_contra hb
        simp [Function.mem_support, mt (hB n).mpr hb] at hn
    have hm : (∑ᶠ n : Ideal (𝓞 F), if n ≠ ⊥ ∧ (Ideal.absNorm n : ℝ) ≤ M then ‖c n‖^2 else 0) =
        ∑ n ∈ B, ‖c n‖^2 := by
      rw [finsum_eq_sum_of_support_subset _ (s := B)]
      · apply Finset.sum_congr rfl
        intro n hn
        rw [if_pos ((hB n).mp hn)]
      · intro n hn
        by_contra hb
        simp [Function.mem_support, mt (hB n).mpr hb] at hn
    simp_rw [hpoly, hm]
    rw [Finset.sum_coe_sort J (fun u => ‖∑ n ∈ B, c n * (T.denominator u).character n‖^2)]
    exact hsieve U K T X M hX hM J (fun u hu => hJ hu) B (fun n hn => (hB n).mp hn) c
  have hb := hmax J (fun u n => (T.denominator u.val).character n) X N (4 * X^ρ)
    (blockCoefficients F X N) hX hN hheight hop (block_support F X N)
  change (∑ u : J, blockEnergy F (T.denominator u.val).character ρ X j) ≤ _ at hb
  rw [Finset.sum_coe_sort J (fun u => blockEnergy F (T.denominator u).character ρ X j)] at hb
  change (∑ u ∈ J, blockEnergy F (T.denominator u).character ρ X j) ≤ _ at hb
  have hm := hmass X N hX hN
  have hbase : N + X^2 ≤ 3 * N := by linarith [hband.1]
  have ht : 4 * X^ρ + 1 ≤ 5 * X^ρ := by linarith [Real.one_le_rpow hX1 hρ]
  have hNU : (N * X)^ε ≤ X^(12 * ε) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ N * X)
      (mul_le_mul_of_nonneg_right hband.2 hX0.le) hε.le
    have he : X^11 * X = X^(12 : ℝ) := by
      rw [show (12 : ℝ) = (11 : ℝ) + 1 by norm_num, Real.rpow_add hX0,
        Real.rpow_one]
      norm_num
    rw [he, ← Real.rpow_mul hX0.le] at h
    exact h
  have hpow : N^(2 - 2 * (249 / 250 : ℝ) + ε) ≤
      X^(11 * (2 - 2 * (249 / 250 : ℝ) + ε)) := by
    have h := Real.rpow_le_rpow hN0.le hband.2 (by linarith : 0 ≤ 2 - 2 * (249 / 250 : ℝ) + ε)
    rw [← Real.rpow_natCast X 11, ← Real.rpow_mul hX0.le] at h
    exact h
  have hmass0 : 0 ≤ detectorDyadicCoefficientMass F (blockCoefficients F X N) N := by
    unfold detectorDyadicCoefficientMass
    apply finsum_nonneg
    intro n
    split_ifs <;> positivity
  calc
    _ ≤ C * (4 * X^ρ + 1) * (N + X^2) * (N * X)^ε *
        detectorDyadicCoefficientMass F (blockCoefficients F X N) N := hb
    _ ≤ C * (5 * X^ρ) * (3 * N) * X^(12 * ε) *
        (Kc * N^(1 - 2 * (249 / 250 : ℝ) + ε)) := by
      gcongr
    _ = (15 * C * Kc) * X^ρ * X^(12 * ε) * N^(2 - 2 * (249 / 250 : ℝ) + ε) := by
      rw [show 2 - 2 * (249 / 250 : ℝ) + ε = 1 + (1 - 2 * (249 / 250 : ℝ) + ε) by ring,
        Real.rpow_add hN0 1 (1 - 2 * (249 / 250 : ℝ) + ε), Real.rpow_one]
      ring
    _ ≤ (15 * C * Kc) * X^ρ * X^(12 * ε) * X^(11 * (2 - 2 * (249 / 250 : ℝ) + ε)) := by
      gcongr
    _ = _ := by
      rw [mul_assoc (15 * C * Kc), ← Real.rpow_add hX0,
        mul_assoc (15 * C * Kc), ← Real.rpow_add hX0]
      congr 2
      ring

end
end DedekindZetaZeroFree.Detector.ExceptionalBlockEnergy

end

section

open scoped NumberField
open IsDedekindDomain

namespace DedekindZetaZeroFree.Detector

noncomputable section
open scoped Classical

namespace ExceptionalCount
open scoped BigOperators
noncomputable section

theorem finite_row_chebyshev {α β : Type*} (J : Finset α) (B : Finset β)
    (energy : α → β → ℝ) (a M : ℝ) (ha : 0 < a)
    (hnonneg : ∀ u ∈ J, ∀ j ∈ B, 0 ≤ energy u j)
    (hdetect : ∀ u ∈ J, ∃ j ∈ B, a ≤ energy u j)
    (henergy : ∀ j ∈ B, ∑ u ∈ J, energy u j ≤ M) :
    (J.card : ℝ) ≤ (B.card : ℝ) * M / a := by
  have hrow : ∀ u ∈ J, a ≤ ∑ j ∈ B, energy u j := by
    intro u hu
    obtain ⟨j, hj, hbig⟩ := hdetect u hu
    exact hbig.trans (Finset.single_le_sum (fun k hk => hnonneg u hu k hk) hj)
  have hsum : (J.card : ℝ) * a ≤ (B.card : ℝ) * M := by
    calc
      (J.card : ℝ) * a = ∑ u ∈ J, a := by simp
      _ ≤ ∑ u ∈ J, ∑ j ∈ B, energy u j := Finset.sum_le_sum hrow
      _ = ∑ j ∈ B, ∑ u ∈ J, energy u j := Finset.sum_comm
      _ ≤ ∑ j ∈ B, M := Finset.sum_le_sum henergy
      _ = (B.card : ℝ) * M := by simp
  exact (le_div_iff₀ ha).mpr hsum

theorem logarithmic_power_absorption (m : ℕ) (hm : 0 < m)
    (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      (1 + Real.log X)^m ≤ C * X^e := by
  let d := e / (m : ℝ)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hd : 0 < d := div_pos he hmR
  refine ⟨(1 + 1 / d)^m, pow_pos (by positivity) _, ?_⟩
  intro X hX
  have hX0 : 0 ≤ X := by linarith
  have hpow : 1 ≤ X^d := Real.one_le_rpow (by linarith) hd.le
  have hlog := Real.log_le_rpow_div hX0 hd
  have hbase : 1 + Real.log X ≤ (1 + 1 / d) * X^d := by
    calc
      1 + Real.log X ≤ X^d + X^d / d := add_le_add hpow hlog
      _ = (1 + 1 / d) * X^d := by ring
  have h := pow_le_pow_left₀
    (by linarith [Real.log_nonneg (show 1 ≤ X by linarith)]) hbase m
  rw [mul_pow] at h
  have hp : (X^d)^m = X^e := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0]
    congr 1
    dsimp [d]
    field_simp
  rwa [hp] at h

theorem count_of_logarithmic_block_energy {α β : Type*}
    (J : Finset α) (B : Finset β) (energy : α → β → ℝ)
    (X c D q : ℝ) (hX : 2 ≤ X) (hc : 0 < c) (hD : 0 ≤ D)
    (hblocks : (B.card : ℝ) ≤ 16 * (1 + Real.log X))
    (hnonneg : ∀ u ∈ J, ∀ j ∈ B, 0 ≤ energy u j)
    (hdetect : ∀ u ∈ J, ∃ j ∈ B, (c / (1 + Real.log X))^2 ≤ energy u j)
    (henergy : ∀ j ∈ B, ∑ u ∈ J, energy u j ≤ D * X^q) :
    (J.card : ℝ) ≤ (16 * D / c^2) * (1 + Real.log X)^3 * X^q := by
  have hl : 0 < 1 + Real.log X := by
    linarith [Real.log_nonneg (show 1 ≤ X by linarith)]
  have ha : 0 < (c / (1 + Real.log X))^2 := sq_pos_of_pos (div_pos hc hl)
  have hc2 : 0 < c^2 := sq_pos_of_pos hc
  have h := finite_row_chebyshev J B energy _ _ ha hnonneg hdetect henergy
  have hb : (B.card : ℝ) * (D * X^q) ≤
      (16 * (1 + Real.log X)) * (D * X^q) := by
    exact mul_le_mul_of_nonneg_right hblocks (mul_nonneg hD (Real.rpow_nonneg (by linarith) _))
  calc
    (J.card : ℝ) ≤ (B.card : ℝ) * (D * X^q) / (c / (1 + Real.log X))^2 := h
    _ ≤ (16 * (1 + Real.log X)) * (D * X^q) / (c / (1 + Real.log X))^2 :=
      div_le_div_of_nonneg_right hb ha.le
    _ = (16 * D / c^2) * (1 + Real.log X)^3 * X^q := by
      field_simp
      <;> ring

theorem square_root_count_of_block_energy {α β : Type*}
    (c D q : ℝ) (hc : 0 < c) (hD : 0 < D) (hq : q < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 2 ≤ X →
      ∀ (J : Finset α) (B : Finset β) (energy : α → β → ℝ),
        (B.card : ℝ) ≤ 16 * (1 + Real.log X) →
        (∀ u ∈ J, ∀ j ∈ B, 0 ≤ energy u j) →
        (∀ u ∈ J, ∃ j ∈ B, (c / (1 + Real.log X))^2 ≤ energy u j) →
        (∀ j ∈ B, ∑ u ∈ J, energy u j ≤ D * X^q) →
        (J.card : ℝ) ≤ C * X^(1 / 2 : ℝ) := by
  obtain ⟨K, hK, hlog⟩ := logarithmic_power_absorption 3 (by decide)
    (1 / 2 - q) (by linarith)
  refine ⟨(16 * D / c^2) * K, by positivity, ?_⟩
  intro X hX J B energy hblocks hnonneg hdetect henergy
  have hX0 : 0 ≤ X := by linarith
  calc
    (J.card : ℝ) ≤ (16 * D / c^2) * (1 + Real.log X)^3 * X^q :=
      count_of_logarithmic_block_energy J B energy X c D q hX hc hD.le
        hblocks hnonneg hdetect henergy
    _ ≤ (16 * D / c^2) * (K * X^(1 / 2 - q)) * X^q := by
      gcongr
      exact hlog X hX
    _ = ((16 * D / c^2) * K) * X^(1 / 2 : ℝ) := by
      rw [mul_assoc (16 * D / c^2), mul_assoc K, ← Real.rpow_add (show 0 < X by linarith)]
      rw [show (1 / 2 : ℝ) - q + q = 1 / 2 by ring]
      ring

theorem dyadic_density_exponent_lt_half (ρ : ℝ) (hρ : ρ < 1 / 10) :
    11 * (2 - 2 * (249 / 250 : ℝ)) + ρ + 23 * (1 / 100) < 1 / 2 := by
  linarith

end
end ExceptionalCount

 def principalRows
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (U : FrequencyRepresentatives F S)
    (K : KummerFrequencyFamily F ζ12 ι S U) (η : PrimitiveFrequencyCharacter F)
    (T : TwistedFrequencyFamily F ζ12 ι S U K η) (X : ℝ) : Set U.carrier :=
  {u | u ∈ frequencyDyad F S U X ∧ (T.denominator u).character.IsPrincipal}

 def zeroRows
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (U : FrequencyRepresentatives F S)
    (K : KummerFrequencyFamily F ζ12 ι S U) (η : PrimitiveFrequencyCharacter F)
    (T : TwistedFrequencyFamily F ζ12 ι S U K η) (ρ X : ℝ) : Set U.carrier :=
  {u | u ∈ frequencyDyad F S U X ∧
    ¬ (T.denominator u).character.IsPrincipal ∧
    ∃ D : NonprincipalRayHeckeData F (T.denominator u).conductor
        (T.denominator u).character,
      ∃ s : ℂ, (249 / 250 : ℝ) ≤ s.re ∧
        |s.im| ≤ 4 * X ^ ρ ∧ D.L s = 0}

private theorem principalRows_count
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F),
      ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S)
    [IsPrincipalIdealRing (S.integer F)]
    (U : FrequencyRepresentatives F S) (K : KummerFrequencyFamily F ζ12 ι S U)
    (η : PrimitiveFrequencyCharacter F) (T : TwistedFrequencyFamily F ζ12 ι S U K η)
    (X : ℝ) :
    (principalRows F ζ12 ι S U K η T X).Finite ∧
      (principalRows F ζ12 ι S U K η T X).ncard ≤ 1 := by
  have hs : (principalRows F ζ12 ι S U K η T X).Subsingleton := by
    intro u hu v hv
    exact twisted_frequency_at_most_one_principal F ζ12 hζ12 ι S hS hSix
      U K η T u v hu.2 hv.2
  have hf := hs.finite
  letI := hf.fintype
  exact ⟨hf, Set.ncard_le_one_iff_subsingleton.mpr hs⟩

private theorem exceptionalSet_of_zeroRows_bound
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F),
      ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S)
    [IsPrincipalIdealRing (S.integer F)]
    (η : PrimitiveFrequencyCharacter F)
    (U : FrequencyRepresentatives F S) (K : KummerFrequencyFamily F ζ12 ι S U)
    (T : TwistedFrequencyFamily F ζ12 ι S U K η) (ρ X C : ℝ)
    (hX : 2 ≤ X) (hf : (frequencyDyad F S U X).Finite)
    (hbound : ((zeroRows F ζ12 ι S U K η T ρ X).ncard : ℝ) ≤
      C * X ^ ((1 / 2 : ℝ))) :
    ∃ E : Set U.carrier,
      E ⊆ frequencyDyad F S U X ∧ E.Finite ∧
      (E.ncard : ℝ) ≤ (C + 1) * X ^ ((1 / 2 : ℝ)) ∧
      (∀ u : U.carrier, u ∈ frequencyDyad F S U X →
        (T.denominator u).character.IsPrincipal → u ∈ E) ∧
      (∀ u : U.carrier, u ∈ frequencyDyad F S U X →
        ¬ (T.denominator u).character.IsPrincipal →
        (∃ D : NonprincipalRayHeckeData F (T.denominator u).conductor
            (T.denominator u).character,
          ∃ s : ℂ, (249 / 250 : ℝ) ≤ s.re ∧
            |s.im| ≤ 4 * X ^ ρ ∧ D.L s = 0) → u ∈ E) := by
  let P := principalRows F ζ12 ι S U K η T X
  let Z := zeroRows F ζ12 ι S U K η T ρ X
  obtain ⟨hPfin, hPcard⟩ := principalRows_count F ζ12 hζ12 ι S hS hSix U K η T X
  have hZsub : Z ⊆ frequencyDyad F S U X := fun _ hu => hu.1
  refine ⟨P ∪ Z, ?_, hPfin.union (hf.subset hZsub), ?_, ?_, ?_⟩
  · rintro u (hu | hu)
    · exact hu.1
    · exact hu.1
  · have hcard : ((P ∪ Z).ncard : ℝ) ≤ (P.ncard : ℝ) + (Z.ncard : ℝ) := by
      exact_mod_cast Set.ncard_union_le P Z
    have hPcard' : (P.ncard : ℝ) ≤ 1 := by exact_mod_cast hPcard
    have hpow : 1 ≤ X ^ ((1 / 2 : ℝ)) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    dsimp [Z] at hcard ⊢
    nlinarith
  · intro u hu hprincipal
    exact Or.inl ⟨hu, hprincipal⟩
  · intro u hu hnonprincipal hzero
    exact Or.inr ⟨hu, hnonprincipal, hzero⟩

theorem frequency_dyad_exceptional_count
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F),
      ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S)
    [IsPrincipalIdealRing (S.integer F)]
    (η : PrimitiveFrequencyCharacter F) (hηS : conductorSupportedOn F S η) :
    ∃ (ρ X₀ C : ℝ), 0 < ρ ∧ ρ < 1 / 10 ∧ 2 ≤ X₀ ∧ 0 < C ∧
      ∀ (U : FrequencyRepresentatives F S)
        (K : KummerFrequencyFamily F ζ12 ι S U)
        (T : TwistedFrequencyFamily F ζ12 ι S U K η)
        (X : ℝ), X₀ ≤ X →
        ∃ E : Set U.carrier,
          E ⊆ frequencyDyad F S U X ∧ E.Finite ∧
          (E.ncard : ℝ) ≤ C * X ^ ((1 / 2 : ℝ)) ∧
          (∀ u : U.carrier, u ∈ frequencyDyad F S U X →
            (T.denominator u).character.IsPrincipal → u ∈ E) ∧
          (∀ u : U.carrier, u ∈ frequencyDyad F S U X →
            ¬ (T.denominator u).character.IsPrincipal →
            (∃ D : NonprincipalRayHeckeData F (T.denominator u).conductor
                (T.denominator u).character,
                ∃ s : ℂ, (249 / 250 : ℝ) ≤ s.re ∧
                  |s.im| ≤ 4 * X ^ ρ ∧ D.L s = 0) → u ∈ E) := by

  have hZeroDensity :
      ∃ (ρ X₀ C : ℝ), 0 < ρ ∧ ρ < 1 / 10 ∧ 2 ≤ X₀ ∧ 0 < C ∧
        ∀ (U : FrequencyRepresentatives F S)
          (K : KummerFrequencyFamily F ζ12 ι S U)
          (T : TwistedFrequencyFamily F ζ12 ι S U K η)
          (X : ℝ), X₀ ≤ X →
          ((zeroRows F ζ12 ι S U K η T ρ X).ncard : ℝ) ≤
            C * X ^ ((1 / 2 : ℝ)) := by
    obtain ⟨ρ, X₀, c, hρ, hρsmall, hX₀, hc, hdetect⟩ :=
      ExceptionalBlockEnergy.uniform_zero_block_detection F ζ12 hζ12 ι S hS hSix η hηS
    obtain ⟨D, hD, henergy⟩ :=
      ExceptionalBlockEnergy.uniform_row_block_energy_bound F ζ12 hζ12 ι S hS hSix η hηS
        (1 / 100) (by norm_num)
    let q : ℝ := 11 * (2 - 2 * (249 / 250 : ℝ)) + ρ + 23 * (1 / 100)
    obtain ⟨C, hC, hcount⟩ := ExceptionalCount.square_root_count_of_block_energy
      (α := Fˣ) (β := ℕ) c D q hc hD
      (ExceptionalCount.dyadic_density_exponent_lt_half ρ hρsmall)
    refine ⟨ρ, X₀, C, hρ, hρsmall, hX₀, hC, ?_⟩
    intro U K T X hX
    have hXtwo : 2 ≤ X := hX₀.trans hX
    obtain ⟨_, _, hfinite⟩ := frequency_dyad_row_count F ζ12 hζ12 S hS hSix
    have hZsub : zeroRows F ζ12 ι S U K η T ρ X ⊆ frequencyDyad F S U X :=
      fun _ hu => hu.1
    have hZfin := ((hfinite U X hXtwo).1).subset hZsub
    let J := hZfin.toFinset
    let J' : Finset Fˣ := J.map ⟨Subtype.val, Subtype.val_injective⟩
    let energy : Fˣ → ℕ → ℝ := fun u j =>
      if hu : u ∈ U.carrier then
        ExceptionalBlockEnergy.blockEnergy F (T.denominator ⟨u, hu⟩).character ρ X j
      else 0
    have heval (u : U.carrier) (j : ℕ) : energy u.val j =
        ExceptionalBlockEnergy.blockEnergy F (T.denominator u).character ρ X j := by
      simp [energy, u.property]
    have hblocks := (detector_sz_dyadic_cover X hXtwo).2.2.2.2.2.2
    have hnonneg : ∀ u ∈ J', ∀ j ∈ detector_sz_dyadicIndices X, 0 ≤ energy u j := by
      intro u hu j hj
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu
      simp only [Function.Embedding.coeFn_mk] at hu ⊢
      rw [heval]
      have hNlo := ((detector_sz_dyadic_cover X hXtwo).2.2.2.2.2.1 j hj).1
      have hN : 2 ≤ (2 : ℝ)^j := by nlinarith [sq_nonneg (X - 2)]
      have hheight : 1 ≤ 4 * X^ρ := by
        have := Real.one_le_rpow (show 1 ≤ X by linarith) hρ.le
        linarith
      obtain ⟨t, ht, he, _⟩ := detectorHeightPrefixMaximum_attained F
        (ExceptionalBlockEnergy.blockCoefficients F X ((2 : ℝ)^j))
        (T.denominator v).character ((2 : ℝ)^j) (4 * X^ρ) hN hheight
      obtain ⟨y, hy, he', _⟩ := detectorPrefixMaximum_attained F
        (ExceptionalBlockEnergy.blockCoefficients F X ((2 : ℝ)^j))
        (T.denominator v).character ((2 : ℝ)^j) t hN
      dsimp [ExceptionalBlockEnergy.blockEnergy]
      rw [he, he']
      positivity
    have hdetected : ∀ u ∈ J', ∃ j ∈ detector_sz_dyadicIndices X,
        (c / (1 + Real.log X))^2 ≤ energy u j := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu
      simp only [Function.Embedding.coeFn_mk] at hu ⊢
      have hvZ : v ∈ zeroRows F ζ12 ι S U K η T ρ X := by
        simpa [J] using hv
      simpa only [heval] using hdetect U K T X hX v hvZ.1 hvZ.2.1 hvZ.2.2
    have hbounded : ∀ j ∈ detector_sz_dyadicIndices X,
        ∑ u ∈ J', energy u j ≤ D * X^q := by
      intro j hj
      have hJsub : (↑J : Set U.carrier) ⊆ frequencyDyad F S U X := by
        intro u hu
        exact hZsub (by simpa [J] using hu)
      have he := henergy ρ hρ.le U K T X hXtwo J hJsub j hj
      simpa only [J', Finset.sum_map, Function.Embedding.coeFn_mk, heval] using he
    have h := hcount X hXtwo J' (detector_sz_dyadicIndices X) energy
      hblocks hnonneg hdetected hbounded
    simpa only [J', Finset.card_map, J, ← Set.ncard_eq_toFinset_card _ hZfin] using h
  obtain ⟨ρ, X₀, C, hρ, hρsmall, hX₀, hC, hcount⟩ := hZeroDensity
  obtain ⟨_, _, hfinite⟩ := frequency_dyad_row_count F ζ12 hζ12 S hS hSix
  refine ⟨ρ, X₀, C + 1, hρ, hρsmall, hX₀, by linarith, ?_⟩
  intro U K T X hX
  have hXtwo : 2 ≤ X := hX₀.trans hX
  exact exceptionalSet_of_zeroRows_bound F ζ12 hζ12 ι S hS hSix η U K T
    ρ X C hXtwo (hfinite U X hXtwo).1 (hcount U K T X hX)

end
end DedekindZetaZeroFree.Detector

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.FrequencyNormValuations
section






namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound.ConductorEstimate.RawInducerArithmetic
noncomputable section
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem actual_frequency_norm_dictionary
    (R : PrincipalMellin.ActualRecipe S η) (u : Frequency R) :
    frequencyNorm R u = (Detector.frequencyNorm F
      (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) u.val.val : ℝ) ∧
    1 ≤ frequencyNorm R u := by
  refine ⟨rfl, ?_⟩
  change (1 : ℝ) ≤ (Detector.frequencyNorm F _ u.val.val : ℝ)
  exact_mod_cast (Detector.exterior_frequency_support_finite_norm_pos F _
    R.A.Sf.finite_toSet u.val.val u.val.property).2.2

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound.ConductorEstimate.RawInducerArithmetic

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Conductors.FrequencyRepresentatives
section






namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic
noncomputable section
open scoped Classical NumberField
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

private theorem order_mul_local (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (x y : Fˣ) :
    ThetaBranch.order p (x * y) = ThetaBranch.order p x + ThetaBranch.order p y := by
  simp only [ThetaBranch.order, Units.val_mul, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr x.ne_zero)
    ((Valuation.ne_zero_iff _).mpr y.ne_zero), neg_add]

private theorem order_pow_local (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (x : Fˣ) (n : ℕ) :
    ThetaBranch.order p (x ^ n) = n * ThetaBranch.order p x := by
  induction n with
  | zero => simp [ThetaBranch.order]
  | succ n ih => rw [pow_succ, order_mul_local, ih]; push_cast; ring

private theorem order_eq_exp (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (x : Fˣ) (e : ℤ) :
    ThetaBranch.order p x = e ↔ p.valuation F (x : F) = WithZero.exp (-e) := by
  have hn : p.valuation F (x : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr x.ne_zero
  constructor
  · intro h
    have hl : WithZero.log (p.valuation F (x : F)) = -e := by
      have h2 := congrArg Neg.neg h
      simpa only [ThetaBranch.order, neg_neg] using h2
    rw [← WithZero.exp_log hn, hl]
  · intro h
    simp only [ThetaBranch.order, h, WithZero.log_exp, neg_neg]

private theorem order_sunit_eq_zero (A : SArithmeticData F)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) (u : A.U) :
    ThetaBranch.order v u.val = 0 := by
  rw [ThetaBranch.order, u.property v hv, WithZero.log_one, neg_zero]

private theorem order_nonneg_of_le_one (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (g : Fˣ) (h : v.valuation F (g : F) ≤ 1) : 0 ≤ ThetaBranch.order v g := by
  rw [ThetaBranch.order, neg_nonneg]
  have hne : v.valuation F (g : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr g.ne_zero
  exact (WithZero.log_le_iff_le_exp hne).mpr (by simpa [WithZero.exp_zero] using h)

private theorem valuation_eq_one_of_order_zero (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (g : Fˣ) (h : ThetaBranch.order v g = 0) : v.valuation F (g : F) = 1 := by
  have := (order_eq_exp v g 0).mp h
  simpa [WithZero.exp_zero] using this

private theorem sixthPowerFree_rowUnit
    (R : PrincipalMellin.ActualRecipe S η) (u : Frequency R) :
    Detector.sixthPowerFreeFrequency F (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
      (ThetaReflectionData.rowUnit R.A u.val) := by
  refine ⟨u.val.val.property, ?_⟩
  intro v hv
  have hfree := R.probe.frequencies.sixthFree u.val u.property ⟨v, hv⟩
  have h0 : 0 ≤ ThetaBranch.order v (ThetaReflectionData.rowUnit R.A u.val) := hfree.1
  have h6 : ThetaBranch.order v (ThetaReflectionData.rowUnit R.A u.val) < 6 := hfree.2
  refine ⟨⟨(ThetaBranch.order v (ThetaReflectionData.rowUnit R.A u.val)).toNat, by omega⟩, ?_⟩
  have hcast : (((⟨(ThetaBranch.order v (ThetaReflectionData.rowUnit R.A u.val)).toNat,
      by omega⟩ : Fin 6)).val : ℤ) = ThetaBranch.order v (ThetaReflectionData.rowUnit R.A u.val) :=
    Int.toNat_of_nonneg h0
  rw [hcast]
  exact (order_eq_exp v (ThetaReflectionData.rowUnit R.A u.val)
    (ThetaBranch.order v (ThetaReflectionData.rowUnit R.A u.val))).mp rfl

private theorem rowUnit_represents
    (R : PrincipalMellin.ActualRecipe S η) (x : Fˣ)
    (hx : Detector.sixthPowerFreeFrequency F
      (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) x) :
    ∃! u : Frequency R, Detector.frequencyEquivalent F
      (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) x
        (ThetaReflectionData.rowUnit R.A u.val) := by
  classical
  let A := R.A
  have hxmem : (x : F) ∈ A.R := hx.1
  let hrow : ThetaReflectionData.Row A :=
    ⟨⟨(x : F), hxmem⟩, by
      intro h
      exact x.ne_zero (Subtype.ext_iff.mp h)⟩
  have hrowunit : ThetaReflectionData.rowUnit A hrow = x := Units.ext rfl
  obtain ⟨⟨u0, I⟩, hpres, huniq⟩ := R.probe.frequencies.factorization hrow
  obtain ⟨γ, hγ⟩ := hpres
  have hxeq : x = ThetaReflectionData.rowUnit A u0.val *
      R.probe.allowed.generator I ^ 6 * γ.val ^ 6 := by
    rw [← hrowunit, hγ]
  have hgenU : R.probe.allowed.generator I ∈ A.U := by
    intro v hv
    refine valuation_eq_one_of_order_zero v _ ?_
    have hgen0 : 0 ≤ ThetaBranch.order v (R.probe.allowed.generator I) := by
      obtain ⟨r, hgen, hgenF⟩ := R.probe.allowed.generates I
      refine order_nonneg_of_le_one v _ ?_
      rw [hgenF]
      exact Set.integer_valuation_le_one
        (A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) F r hv
    have hxord : 0 ≤ ThetaBranch.order v x ∧ ThetaBranch.order v x < 6 := by
      obtain ⟨e, he⟩ := hx.2 v hv
      have hxe : ThetaBranch.order v x = (e.val : ℤ) := (order_eq_exp v x (e.val : ℤ)).mpr he
      constructor
      · rw [hxe]; exact Int.natCast_nonneg _
      · rw [hxe]; exact_mod_cast e.isLt
    have huord : 0 ≤ ThetaBranch.order v (ThetaReflectionData.rowUnit A u0.val) ∧
        ThetaBranch.order v (ThetaReflectionData.rowUnit A u0.val) < 6 :=
      R.probe.frequencies.sixthFree u0.val u0.property ⟨v, hv⟩
    have hrel : ThetaBranch.order v x =
        ThetaBranch.order v (ThetaReflectionData.rowUnit A u0.val) +
          6 * ThetaBranch.order v (R.probe.allowed.generator I) := by
      conv_lhs => rw [hxeq]
      rw [order_mul_local, order_mul_local, order_pow_local, order_pow_local,
        order_sunit_eq_zero A v hv γ]
      ring
    have h6eq : 6 * ThetaBranch.order v (R.probe.allowed.generator I) =
        ThetaBranch.order v x - ThetaBranch.order v (ThetaReflectionData.rowUnit A u0.val) := by
      linarith [hrel]
    omega
  have hequiv : Detector.frequencyEquivalent F
      (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) x
        (ThetaReflectionData.rowUnit A u0.val) := by
    change x / ThetaReflectionData.rowUnit A u0.val ∈
      ((R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))).unit F).map (powMonoidHom 6)
    refine ⟨R.probe.allowed.generator I * γ.val, ?_, ?_⟩
    · exact A.U.mul_mem hgenU γ.property
    · change (R.probe.allowed.generator I * γ.val) ^ 6 =
        x / ThetaReflectionData.rowUnit A u0.val
      rw [hxeq, mul_pow, mul_assoc, mul_div_cancel_left]
  refine ⟨u0, hequiv, ?_⟩
  intro y hy
  obtain ⟨s, hs, hsy⟩ := hy
  have hgenS : s / R.probe.allowed.generator I ∈ A.U := A.U.div_mem hs hgenU
  have hyx : x = ThetaReflectionData.rowUnit A y.val * s ^ 6 := by
    have hsy' : s ^ 6 = x / ThetaReflectionData.rowUnit A y.val := hsy
    have h2 : ThetaReflectionData.rowUnit A y.val * s ^ 6 = x := by
      rw [hsy', mul_div_cancel]
    exact h2.symm
  have hpres' : ∃ γ' : A.U, ThetaReflectionData.rowUnit A hrow =
      ThetaReflectionData.rowUnit A y.val *
        R.probe.allowed.generator I ^ 6 * γ'.val ^ 6 := by
    refine ⟨⟨s / R.probe.allowed.generator I, hgenS⟩, ?_⟩
    rw [hrowunit, hyx, div_pow, mul_assoc, mul_div_cancel]
  have hpair := huniq (y, I) hpres'
  exact congrArg Prod.fst hpair

theorem actual_detector_frequency_representatives
    (R : PrincipalMellin.ActualRecipe S η) :
    ∃ (V : Detector.FrequencyRepresentatives F
        (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) ))
      (e : Frequency R ≃ V.carrier),
      (∀ u : Frequency R, (e u).val = ThetaReflectionData.rowUnit R.A u.val) ∧
      ∀ u : Frequency R,
        (Detector.frequencySNorm F
          (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) V (e u) : ℝ) =
            frequencyNorm R u := by
  classical
  let φ : Frequency R → Fˣ := fun u => ThetaReflectionData.rowUnit R.A u.val
  have hφinj : Function.Injective φ := by
    intro u v huv
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    have h := congrArg (fun z : Fˣ => (z : F)) huv
    simpa [φ, ThetaReflectionData.rowUnit] using h
  let V : Detector.FrequencyRepresentatives F
      (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :=
    { carrier := Set.range φ
      one_mem := ⟨principalFrequency R, by
        apply Units.ext
        simp [φ, principalFrequency, ThetaReflectionData.rowUnit]⟩
      power_free := by
        rintro u ⟨u', rfl⟩
        exact sixthPowerFree_rowUnit R u'
      represents := by
        intro x hx
        obtain ⟨u0, hP, huniq⟩ := rowUnit_represents R x hx
        refine ⟨⟨φ u0, ⟨u0, rfl⟩⟩, hP, ?_⟩
        intro v hv
        obtain ⟨v', hv'⟩ := v.property
        exact Subtype.ext (hv'.symm.trans (congrArg φ (huniq v' (by simpa [φ, hv'] using hv)))) }
  have hVc : V.carrier = Set.range φ := rfl
  have hmem : ∀ u : Frequency R, φ u ∈ V.carrier := fun u => by
    rw [hVc]; exact ⟨u, rfl⟩
  let ψfun : Frequency R → V.carrier := fun u => ⟨φ u, hmem u⟩
  have hψinj : Function.Injective ψfun := fun u v huv => hφinj (Subtype.ext_iff.mp huv)
  have hψsurj : Function.Surjective ψfun := by
    intro v
    have hv : v.val ∈ Set.range φ := by rw [← hVc]; exact v.property
    obtain ⟨a, ha⟩ := hv
    exact ⟨a, Subtype.ext ha⟩
  refine ⟨V, Equiv.ofBijective ψfun ⟨hψinj, hψsurj⟩, ?_, ?_⟩
  · intro u
    rfl
  · intro u
    have hdict :=
      RightBound.ConductorEstimate.RawInducerArithmetic.actual_frequency_norm_dictionary
        R u
    have hS : Detector.frequencySInteger F
        (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) V
          (Equiv.ofBijective ψfun ⟨hψinj, hψsurj⟩ u) = u.val.val := by
      apply Subtype.ext
      simp [Detector.frequencySInteger, ψfun, φ, ThetaReflectionData.rowUnit]
    have hnorm1 : Detector.frequencySNorm F
        (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) V
          (Equiv.ofBijective ψfun ⟨hψinj, hψsurj⟩ u)
        = Detector.frequencyNorm F
          (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) u.val.val := by
      simp only [Detector.frequencySNorm, Detector.frequencyNorm]
      rw [hS]
    rw [hnorm1]
    exact hdict.1.symm

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.KummerConductorStripBounds
section










section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound.ConductorEstimate
noncomputable section
open scoped NumberField

theorem nonprincipal_hecke_positive_strip_bound
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ ε : ℝ, 0 < ε →
      ∃ B : ℝ, 0 < B ∧
        ∀ (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥)
          (χ : RayClassCharacter F 𝔪) (hprim : χ.IsPrimitive)
          (hnp : ¬ χ.IsPrincipal) (w : ℂ),
          a ≤ w.re → w.re ≤ b →
          ‖(nonprincipalRayHeckeData F hF 𝔪 hm χ hprim hnp).L w‖ ≤
            B * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ (1 / 2 + ε) *
              (2 + |w.im|) ^ d := by
  classical
  set k : ℕ := 2 * NumberField.InfinitePlace.nrComplexPlaces F + 1 with hk
  refine ⟨(k : ℝ), by positivity, ?_⟩
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 10) with hδ
  have hδpos : 0 < δ := by
    rw [hδ]; exact lt_min (by linarith) (by norm_num)
  have hδle : δ ≤ 1 / 10 := by rw [hδ]; exact min_le_right _ _
  have hδε : δ ≤ ε := by
    rw [hδ]
    calc min (ε / 2) (1 / 10) ≤ ε / 2 := min_le_left _ _
      _ ≤ ε := by linarith
  obtain ⟨C0, hC0pos, hnb, _hpb⟩ :=
    heckeEntireRegularizations_uniform_boundaries F hF δ hδpos hδle
  set C : ℝ := max (6 ^ k * C0) (idealAbsoluteSum F (1 + δ)) + 1 with hC
  have hCpos : 0 < C := by
    rw [hC]
    have h6 : 0 < 6 ^ k * C0 := by positivity
    have hle := le_max_left (6 ^ k * C0) (idealAbsoluteSum F (1 + δ))
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro 𝔪 hm χ hprim hnp w hwlo hwhi
  let D := nonprincipalRayHeckeData F hF 𝔪 hm χ hprim hnp
  have hNm1 : (1 : ℝ) ≤ 1 + (Ideal.absNorm 𝔪 : ℝ) := by
    have h := Nat.cast_nonneg (α := ℝ) (Ideal.absNorm 𝔪)
    linarith
  have hNeq : ∀ t : ℂ, 0 < t.re →
      nonprincipalHeckeEntireContinuation F 𝔪 χ D t = D.L t :=
    fun t ht => nonprincipalHeckeEntireContinuation_eq F hF 𝔪 hm χ D t ht
  have hNdiff : Differentiable ℂ (nonprincipalHeckeEntireContinuation F 𝔪 χ D) :=
    nonprincipalHeckeEntireContinuation_differentiable F hF 𝔪 hm χ D
  obtain ⟨M, Bg, hM, hBg, hgr⟩ :=
    nonprincipalHeckeEntireContinuation_quadratic_strip_growth F hF 𝔪 hm χ D
      (-δ) (1 + δ) (by linarith)
  have hPL : ∀ t : ℂ, -δ ≤ t.re ∧ t.re ≤ 1 + δ →
      ‖nonprincipalHeckeEntireContinuation F 𝔪 χ D t‖ ≤
        6 ^ k * (C0 * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + δ)) *
          (2 + |t.im|) ^ k := by
    refine norm_le_on_closed_strip_of_polynomial_boundary δ hδpos hδle k
      (C0 * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + δ))
      (by positivity) (nonprincipalHeckeEntireContinuation F 𝔪 χ D)
      hNdiff.diffContOnCl ?_ ?_
    · exact ⟨M, Bg, hM, hBg, fun t ht => hgr t (le_of_lt ht.1) (le_of_lt ht.2)⟩
    · intro t ht
      have hb := (hnb 𝔪 hm χ hprim hnp D).1 t ht
      simpa only [hk] using hb
  have hwpos : 0 < w.re := lt_of_lt_of_le ha hwlo
  rw [← hNeq w hwpos]
  rw [Real.rpow_natCast]
  by_cases hcase : w.re ≤ 1 + δ
  · have hPLs := hPL w ⟨by linarith [hδpos], hcase⟩
    have hCge : 6 ^ k * C0 ≤ C := by
      rw [hC]
      exact le_trans (le_max_left (6 ^ k * C0) (idealAbsoluteSum F (1 + δ)))
        (le_add_of_nonneg_right (by norm_num))
    have hmono : (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + δ) ≤
        (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hNm1 (by linarith)
    have hA : 6 ^ k * (C0 * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + δ)) ≤
        C * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + ε) := by
      calc 6 ^ k * (C0 * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + δ))
          = (6 ^ k * C0) * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + δ) := by
            ring
        _ ≤ (6 ^ k * C0) * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + ε) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ ≤ C * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + ε) :=
            mul_le_mul_of_nonneg_right hCge (Real.rpow_nonneg (by linarith) _)
    calc ‖nonprincipalHeckeEntireContinuation F 𝔪 χ D w‖
        ≤ 6 ^ k * (C0 * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + δ)) *
            (2 + |w.im|) ^ k := hPLs
      _ ≤ C * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + ε) *
            (2 + |w.im|) ^ k := mul_le_mul_of_nonneg_right hA (by positivity)
  · rw [not_le] at hcase

    have hright : ‖nonprincipalHeckeEntireContinuation F 𝔪 χ D w‖ ≤
        idealAbsoluteSum F (1 + δ) := by
      rw [nonprincipalHeckeEntireContinuation_eq F hF 𝔪 hm χ D w (by linarith)]
      exact heckeDirichlet_hasSum_norm_le F (1 + δ) (by linarith) 𝔪 hm χ w
        (by linarith) (D.L w) (D.series w (by linarith))
    have hCge : idealAbsoluteSum F (1 + δ) ≤ C := by
      rw [hC]
      exact le_trans (le_max_right (6 ^ k * C0) (idealAbsoluteSum F (1 + δ)))
        (le_add_of_nonneg_right (by norm_num))
    have h1 : (1 : ℝ) ≤ (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + ε) :=
      Real.one_le_rpow hNm1 (by positivity)
    have h2 : (1 : ℝ) ≤ (2 + |w.im|) ^ k :=
      one_le_pow₀ (by have h : (0 : ℝ) ≤ |w.im| := abs_nonneg _; linarith)
    have hXY : (1 : ℝ) ≤
        (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + ε) * (2 + |w.im|) ^ k := by
      simpa using mul_le_mul h1 h2 (by norm_num : (0 : ℝ) ≤ 1)
        (le_trans (by norm_num : (0 : ℝ) ≤ 1) h1)
    calc ‖nonprincipalHeckeEntireContinuation F 𝔪 χ D w‖
        ≤ idealAbsoluteSum F (1 + δ) := hright
      _ ≤ C := hCge
      _ ≤ C * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + ε) *
            (2 + |w.im|) ^ k := by
          have h := le_mul_of_one_le_right hCpos.le hXY
          calc C ≤ C * ((1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + ε) *
                (2 + |w.im|) ^ k) := h
            _ = C * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + ε) *
                (2 + |w.im|) ^ k := by ring

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound.ConductorEstimate

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound.ConductorEstimate
noncomputable section
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem raw_deletion_mask_subpower
    (R : PrincipalMellin.ActualRecipe S η)
    (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A)
    (hU : ∀ u : Frequency R, (U u).u = u.val.val)
    (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (u : Frequency R)
      (c : IsDedekindDomain.HeightOneSpectrum (𝓞 F) → ℂ) (w : ℂ),
      (∀ v ∈ RawHeckeRows.rawDeletionSet (U u), ‖c v‖ ≤ 1) →
      a ≤ w.re →
      ‖Detector.finiteEulerDeletionMask F
        (RawHeckeRows.rawDeletionSet (U u)) c w‖ ≤
        B * (frequencyNorm R u) ^ ε := by
  classical
  obtain ⟨C, hC, hb⟩ := Detector.frequency_finite_euler_masks_subpower F
    (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) R.A.Sf.finite_toSet
    a ε ha hε
  refine ⟨C, hC, ?_⟩
  intro u c w hc hw
  have hu : (U u).u ≠ 0 := (U u).generates.1

  have hsub : RawHeckeRows.rawDeletionSet (U u) ⊆
      (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) ∪
        Detector.exteriorFrequencyPrimeSupport F
          (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (U u).u := by
    intro v hv
    by_cases hvS : v ∈ R.A.Sf
    · exact Or.inl (Finset.mem_coe.mpr hvS)
    · have hv' : (U u).ideal.val ≤ v.asIdeal := by
        rcases hv with h | h
        · exact absurd (Finset.mem_coe.mp h) hvS
        · exact h
      refine Or.inr ⟨by simpa only [Finset.mem_coe] using hvS, ?_⟩

      let M : Ideal R.A.R :=
        { carrier := {x | v.valuation F (x : F) < 1}
          zero_mem' := by simp
          add_mem' := by
            intro x y hx hy
            refine lt_of_le_of_lt (by
              simpa only [Subalgebra.coe_add] using
                Valuation.map_add (v.valuation F) (x : F) (y : F)) (max_lt hx hy)
          smul_mem' := by
            intro x y hy
            show v.valuation F ((x * y : R.A.R) : F) < 1
            have hx : v.valuation F (x : F) ≤ 1 := x.property v hvS
            have hxy : v.valuation F ((x * y : R.A.R) : F) =
                v.valuation F (x : F) * v.valuation F (y : F) := by
              rw [show ((x * y : R.A.R) : F) = (x : F) * (y : F) from by
                simp only [Subalgebra.coe_mul], map_mul]
            rw [hxy]
            exact (mul_le_of_le_one_left' hx).trans_lt hy }
      have hmapM : Ideal.map (algebraMap (𝓞 F) R.A.R) v.asIdeal ≤ M := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        change v.valuation F (((algebraMap (𝓞 F) R.A.R) x : R.A.R) : F) < 1
        rw [show (((algebraMap (𝓞 F) R.A.R) x : R.A.R) : F) = (x : F) from by
          simp only [Subalgebra.coe_algebraMap]]
        exact (v.valuation_lt_one_iff_mem (K := F) x).mpr hx
      have hspan : (U u).u ∈ R.A.extendIdeal (U u).ideal := by
        rw [← (U u).generates.2]
        exact Ideal.mem_span_singleton_self _
      have hmem : (U u).u ∈ Ideal.map (algebraMap (𝓞 F) R.A.R) v.asIdeal :=
        Ideal.map_mono hv' (by simpa [SArithmeticData.extendIdeal] using hspan)
      exact hmapM hmem
  have hfreq : (Detector.frequencyNorm F
      (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (U u).u : ℝ) =
      frequencyNorm R u := by
    rw [frequencyNorm, Detector.frequencyNorm, hU u]
    rfl
  obtain ⟨-, hnorm, -⟩ := (hb ((U u).u) hu).2.2
    (RawHeckeRows.rawDeletionSet (U u)) hsub c w hc hw
  rw [hfreq] at hnorm
  exact hnorm

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound.ConductorEstimate

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound.ConductorEstimate
noncomputable section
open scoped NumberField
variable {F : Type} [Field F] [NumberField F]

theorem deleted_exterior_continuation_eq
    (A : SArithmeticData F) (ν : Detector.PrimitiveFrequencyCharacter F)
    (H : NonprincipalRayHeckeData F ν.conductor ν.character)
    (D : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hD : D.Finite)
    (hSD : (A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) ⊆ D)
    (c : A.Exterior → ℂ)
    (hc : ∀ I : A.Exterior,
      c I = Detector.deletedPrimitiveIdealCoefficient F ν D I.val)
    (l : ℂ → ℂ) (hl : DifferentiableOn ℂ l {s : ℂ | 0 < s.re})
    (hseries : ∀ s : ℂ, 1 < s.re →
      l s = InitialSeparatedEuler.dirichletSeries c s) :
    ∀ w : ℂ, 0 < w.re →
      l w = H.L w * Detector.finiteEulerDeletionMask F D
        (fun v => ν.character v.asIdeal) w := by
  classical
  let T : Set ℂ := {s : ℂ | 0 < s.re}
  have hT : IsOpen T := isOpen_lt continuous_const Complex.continuous_re
  have hLmero : MeromorphicOn H.L T := (H.L_holo.analyticOnNhd hT).meromorphicOn
  obtain ⟨hmaskdiff, -, hBs⟩ :=
    Detector.deleted_primitive_L_continuation F ν D hD T H.L hLmero H.series
  let g : ℂ → ℂ := fun s => H.L s *
    Detector.finiteEulerDeletionMask F D (fun v => ν.character v.asIdeal) s
  have hg : AnalyticOnNhd ℂ g T :=
    (H.L_holo.mul (hmaskdiff.differentiableOn.mono (Set.subset_univ T))).analyticOnNhd hT
  have hl' : AnalyticOnNhd ℂ l T := hl.analyticOnNhd hT
  have heq : ∀ s : ℂ, 1 < s.re → l s = g s := by
    intro s hs
    have hdir : InitialSeparatedEuler.dirichletSeries c s =
        ∑' I : Ideal (𝓞 F), Detector.deletedPrimitiveIdealCoefficient F ν D I *
          (Ideal.absNorm I : ℂ) ^ (-s) := by
      have hzero : ∀ I : Ideal (𝓞 F), ¬ (I ≠ ⊥ ∧ I ⊔ A.cS = ⊤) →
          Detector.deletedPrimitiveIdealCoefficient F ν D I *
            (Ideal.absNorm I : ℂ) ^ (-s) = 0 := by
        intro I hn
        have hc0 : Detector.deletedPrimitiveIdealCoefficient F ν D I = 0 := by
          by_cases hbot : I = ⊥
          · subst hbot
            simp only [Detector.deletedPrimitiveIdealCoefficient]
            by_cases hex : ∃ v ∈ D, (⊥ : Ideal (𝓞 F)) ≤ v.asIdeal
            · simp [hex]
            · simp only [hex, if_false]
              exact (ν.character.eq_zero_iff' ⊥).mpr (Or.inl rfl)
          · have hsup : I ⊔ A.cS ≠ ⊤ := fun h => hn ⟨hbot, h⟩
            have hex : ∃ v ∈ D, I ≤ v.asIdeal := by
              have hA : ¬ ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
                  v ∈ A.Sf → I ⊔ v.asIdeal = ⊤ := by
                intro hall
                exact hsup ((SArithmeticData.exterior_iff A ⟨I, hbot⟩).mpr hall)
              push Not at hA
              obtain ⟨v, hvS, hvv⟩ := hA
              have heqv : v.asIdeal = I ⊔ v.asIdeal :=
                v.isMaximal.eq_of_le hvv le_sup_right
              exact ⟨v, hSD (by simpa using hvS), le_sup_left.trans heqv.symm.le⟩
            simp only [Detector.deletedPrimitiveIdealCoefficient]
            simp [hex]
        rw [hc0, zero_mul]
      have hsupp : Function.support (fun I : Ideal (𝓞 F) =>
          Detector.deletedPrimitiveIdealCoefficient F ν D I *
            (Ideal.absNorm I : ℂ) ^ (-s)) ⊆
          {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I ⊔ A.cS = ⊤} := by
        intro I hI
        by_contra hn
        exact hI (hzero I hn)
      rw [InitialSeparatedEuler.dirichletSeries]
      rw [← tsum_subtype_eq_of_support_subset hsupp]
      apply tsum_congr
      intro I
      simp only [ExteriorIdealEuler.summand]
      rw [hc I]
    rw [hseries s hs, hdir, (hBs s hs).tsum_eq]
  have hEqOn : Set.EqOn l g T :=
    hl'.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt 0).isPreconnected
      (z₀ := (2 : ℂ)) (by norm_num [T])
      (by
        filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re)
          (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with s hs
        exact heq s hs)
  intro w hw
  have h := hEqOn (by simpa [T] using hw)
  simpa [g] using h

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound.ConductorEstimate

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound.ConductorEstimate.RawInducerArithmetic
noncomputable section
open scoped Classical NumberField
open IsDedekindDomain UniqueFactorizationMonoid

private theorem finite_principal_quotient
    (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (u : S.integer F) (hu : u ≠ 0) :
    Finite ((S.integer F) ⧸ Ideal.span ({u} : Set (S.integer F))) := by
  obtain ⟨Sf, hSf⟩ := hS.exists_finset_coe
  subst hSf
  exact (sProductModulus_eq_principalIdeal_index F Sf u hu).1

theorem integral_kummer_conductor_cost
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (σ : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F),
      ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S)
    [IsPrincipalIdealRing (S.integer F)] :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : S.integer F) (hu : u ≠ 0)
      (χ : Detector.PrimitiveFrequencyCharacter F),
      Detector.IsKummerFrequencyCharacter F ζ12 σ S
        (Units.mk0 (u : F) (by exact_mod_cast hu)) χ →
      (Ideal.absNorm χ.conductor : ℝ) ≤
        C * (Detector.frequencyNorm F S u : ℝ) := by
  classical
  obtain ⟨b, hb6, hb⟩ :=
    Detector.Conductor.LocalExponent.sextic_conductor_exponent_bounds F
  obtain ⟨C, hC, hnorm⟩ :=
    Detector.Conductor.NormFactorization.norm_le_exterior_prime_product F S hS b
  refine ⟨C, hC, ?_⟩
  intro u hu χ hχ
  have horder := Detector.Conductor.global_kummer_sixth_power F ζ12 hζ12 σ S hS
    (Units.mk0 (u : F) (by exact_mod_cast hu)) χ hχ
  have hExp : ∀ v : HeightOneSpectrum (𝓞 F),
      (normalizedFactors χ.conductor).count v.asIdeal ≤ b v := hb χ horder
  have hFinite : {v : HeightOneSpectrum (𝓞 F) | χ.conductor ≤ v.asIdeal}.Finite := by
    simpa only [Ideal.dvd_iff_le] using (Ideal.finite_factors χ.conductor_ne_zero)
  let T := hFinite.toFinset.filter (fun v => v ∉ S)
  have hTmem : ∀ v : HeightOneSpectrum (𝓞 F),
      v ∈ T ↔ χ.conductor ≤ v.asIdeal ∧ v ∉ S := by
    intro v
    simp only [T, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  have hTval : ∀ v ∈ T, v.valuation F (u : F) < 1 := by
    intro v hv
    obtain ⟨hIle, hvS⟩ := (hTmem v).mp hv
    refine lt_of_le_of_ne (u.property v hvS) ?_
    intro heq
    have hcop := (hχ v hvS (by simpa using heq)).1
    have htop : (⊤ : Ideal (𝓞 F)) ≤ v.asIdeal := by
      rw [← hcop]; exact sup_le le_rfl hIle
    exact v.isPrime.ne_top (top_unique htop)
  have h1 : (Ideal.absNorm χ.conductor : ℝ) ≤
      C * (∏ v ∈ T, (Ideal.absNorm v.asIdeal : ℝ)) := by
    refine hnorm χ.conductor χ.conductor_ne_zero T ?_ ?_ ?_
    · intro v _
      exact hExp v
    · intro v hvS
      have hcop : (Ideal.absNorm v.asIdeal).Coprime 6 := by
        by_contra h
        exact hvS (hSix v h)
      simpa [hb6 v hcop] using hExp v
    · intro v hvS hle
      exact (hTmem v).mpr ⟨hle, hvS⟩
  have h2 : (∏ v ∈ T, (Ideal.absNorm v.asIdeal : ℝ)) ≤
      (Nat.card ((S.integer F) ⧸ (Ideal.span {u}).radical) : ℝ) :=
    Detector.Conductor.RadicalQuotient.exterior_prime_product_le_radical_index
      F S hS u hu T (fun v hv => ⟨((hTmem v).mp hv).2, hTval v hv⟩)
  haveI : Finite ((S.integer F) ⧸ Ideal.span {u}) := finite_principal_quotient F S hS u hu
  have h3nat : Nat.card ((S.integer F) ⧸ (Ideal.span {u}).radical) ≤
      Nat.card ((S.integer F) ⧸ Ideal.span {u}) :=
    Nat.card_le_card_of_surjective _
      (Ideal.Quotient.factor_surjective (Ideal.le_radical (I := Ideal.span {u})))
  have h3 : (Nat.card ((S.integer F) ⧸ (Ideal.span {u}).radical) : ℝ) ≤
      (Detector.frequencyNorm F S u : ℝ) := by
    have hfn : (Detector.frequencyNorm F S u : ℝ) =
        (Nat.card ((S.integer F) ⧸ Ideal.span ({u} : Set (S.integer F))) : ℝ) := rfl
    rw [hfn]
    exact_mod_cast h3nat
  calc (Ideal.absNorm χ.conductor : ℝ)
      ≤ C * (∏ v ∈ T, (Ideal.absNorm v.asIdeal : ℝ)) := h1
    _ ≤ C * (Nat.card ((S.integer F) ⧸ (Ideal.span {u}).radical) : ℝ) :=
        mul_le_mul_of_nonneg_left h2 hC.le
    _ ≤ C * (Detector.frequencyNorm F S u : ℝ) := mul_le_mul_of_nonneg_left h3 hC.le

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound.ConductorEstimate.RawInducerArithmetic

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound.ConductorEstimate.RawInducerArithmetic
noncomputable section
open scoped Classical NumberField
open IsDedekindDomain LocalFiniteSums
variable {F : Type} [Field F] [NumberField F]

 def rawValuationIdeal (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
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

theorem raw_plus_inducer_isKummer
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (U : AllRowEuler.InitialSeparation.RawFrequency A)
    (χ : Detector.PrimitiveFrequencyCharacter F)
    (hχ : ∀ I : A.Exterior,
      AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U I =
        Detector.deletedPrimitiveIdealCoefficient F χ
          (RawHeckeRows.rawDeletionSet U) I.val) :
    Detector.IsKummerFrequencyCharacter F A.zeta12 σ
      (A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
      (Units.mk0 (U.u : F) (by exact_mod_cast U.generates.1)) χ := by
  classical
  intro v hv huval
  simp only [Units.val_mk0] at huval

  have hexterior : v.asIdeal ⊔ A.cS = ⊤ := by
    by_contra hn
    have he : v.asIdeal = v.asIdeal ⊔ A.cS := v.isMaximal.eq_of_le hn le_sup_left
    have hc : A.cS ≤ v.asIdeal := le_sup_right.trans_eq he.symm
    obtain ⟨w, hw, hwv⟩ := v.isPrime.prod_le.mp hc
    exact hv ((HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top hwv)) ▸ hw)
  let p : ExteriorPrime A := ⟨v, hexterior⟩
  have hIval : (primeIdeal p).val = v.asIdeal := rfl

  have hmap_extend_le : A.extendIdeal (primeIdeal p) ≤ rawValuationIdeal A v hv := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change v.valuation F (((algebraMap (𝓞 F) A.R) a : A.R) : F) < 1
    have hcoe : (((algebraMap (𝓞 F) A.R) a : A.R) : F) = algebraMap (𝓞 F) F a := rfl
    rw [hcoe]
    exact (v.valuation_lt_one_iff_mem (K := F) a).mpr (hIval ▸ ha)

  have hexp : idealPrimeExponent v.asIdeal U.ideal.val = 0 := by
    have h1 := ArithmeticContext.actual_generator_valuation A U.ideal U.u U.generates
      (Units.mk0 (U.u : F) (by exact_mod_cast U.generates.1)) rfl v hv
    simp only [Units.val_mk0] at h1
    have h2 : WithZero.exp (-(idealPrimeExponent v.asIdeal U.ideal.val : ℤ)) = 1 := by
      rw [← h1]; exact huval
    have hle : -(idealPrimeExponent v.asIdeal U.ideal.val : ℤ) ≤ 0 :=
      WithZero.exp_le_one_iff.mp h2.le
    have hge : 0 ≤ -(idealPrimeExponent v.asIdeal U.ideal.val : ℤ) :=
      WithZero.one_le_exp_iff.mp h2.ge
    have hez : (idealPrimeExponent v.asIdeal U.ideal.val : ℤ) = 0 := by omega
    exact_mod_cast hez
  have hnot : ¬ U.ideal.val ≤ v.asIdeal := by
    intro hle
    have hm := (Ideal.mem_normalizedFactors_iff U.ideal.property.1).mpr
      ⟨v.isPrime, hle⟩
    exact (Multiset.count_eq_zero.mp hexp) hm

  have hvD : v ∉ RawHeckeRows.rawDeletionSet U := by
    simp only [RawHeckeRows.rawDeletionSet, Set.mem_union, Set.mem_setOf_eq]
    exact fun h => h.elim hv hnot
  have hdel : Detector.deletedPrimitiveIdealCoefficient F χ
      (RawHeckeRows.rawDeletionSet U) v.asIdeal = χ.character v.asIdeal := by
    unfold Detector.deletedPrimitiveIdealCoefficient
    rw [if_neg]
    rintro ⟨w, hw, hle⟩
    have hwv : w = v := (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle)).symm
    rw [hwv] at hw
    exact hvD hw

  have hchi : χ.character v.asIdeal = σ (A.sexticResidue (primeIdeal p) U.u) := by
    rw [← hdel, ← hIval, ← hχ (primeIdeal p)]
    exact AllRowEuler.UnitCovariance.residueCoefficient_eq (primeIdeal p) U.u

  have hunit : IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) := by
    have hmax : (A.extendIdeal (primeIdeal p)).IsMaximal := by
      apply Ideal.Quotient.maximal_of_isField
      exact (A.exteriorLocalResidueEquiv (primeIdeal p) v rfl).toMulEquiv.isField
        (Field.toIsField (SArithmeticData.exteriorLocalResidue v))
    haveI := hmax
    rw [isUnit_iff_ne_zero]
    intro hz
    have hmem : U.u ∈ A.extendIdeal (primeIdeal p) := Ideal.Quotient.eq_zero_iff_mem.mp hz
    have hlt : v.valuation F (U.u : F) < 1 := hmap_extend_le hmem
    rw [huval] at hlt
    exact lt_irrefl 1 hlt
  let q : (A.R ⧸ A.extendIdeal (primeIdeal p))ˣ := hunit.unit
  have hqval : (q : A.R ⧸ A.extendIdeal (primeIdeal p)) =
      Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u := hunit.unit_spec
  obtain ⟨j, hj, hjchar, hjred⟩ :=
    A.sexticResidueFamily_normalized.2.1 (primeIdeal p) v hIval q

  have hchar : χ.character v.asIdeal = σ ((A.zeta12 ^ 2) ^ j) := by
    rw [hchi]
    have h1 : A.sexticResidue (primeIdeal p) U.u =
        ((A.sexticResidueFamily (primeIdeal p)) q : F) := by
      unfold SArithmeticData.sexticResidue SArithmeticData.residueValue
      rw [← hqval, MulChar.ofUnitHom_coe]
    rw [h1, hjchar, pow_mul]
  refine ⟨?_, ⟨⟨j, hj⟩, ?_, hchar⟩⟩
  ·
    by_contra hcop
    have hz : χ.character v.asIdeal = 0 := (χ.character.eq_zero_iff' v.asIdeal).mpr (Or.inr hcop)
    rw [hchar] at hz
    have h0 : (A.zeta12 ^ 2) ^ j = 0 := σ.injective (by rw [hz, map_zero])
    exact pow_ne_zero j (pow_ne_zero 2 (A.primitive_zeta12.ne_zero (by decide))) h0
  ·
    have hcard : Nat.card (A.R ⧸ A.extendIdeal (primeIdeal p)) = Ideal.absNorm v.asIdeal := by
      rw [A.exteriorResidue_card (primeIdeal p), hIval]
    rw [hcard] at hjred
    have hmk : Ideal.Quotient.mk (A.extendIdeal (primeIdeal p))
        (U.u ^ ((Ideal.absNorm v.asIdeal - 1) / 6)) =
        Ideal.Quotient.mk (A.extendIdeal (primeIdeal p))
          (algebraMap (𝓞 F) A.R (A.primitive_zeta12.toInteger ^ (2 * j))) := by
      calc Ideal.Quotient.mk (A.extendIdeal (primeIdeal p))
            (U.u ^ ((Ideal.absNorm v.asIdeal - 1) / 6))
          = (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) ^
              ((Ideal.absNorm v.asIdeal - 1) / 6) := by rw [map_pow]
        _ = (q : A.R ⧸ A.extendIdeal (primeIdeal p)) ^
              ((Ideal.absNorm v.asIdeal - 1) / 6) := by rw [← hqval]
        _ = _ := hjred.symm
    have hmem : U.u ^ ((Ideal.absNorm v.asIdeal - 1) / 6) -
        algebraMap (𝓞 F) A.R (A.primitive_zeta12.toInteger ^ (2 * j)) ∈
        A.extendIdeal (primeIdeal p) := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, hmk, sub_self]
    have hval2 : v.valuation F
        ((U.u ^ ((Ideal.absNorm v.asIdeal - 1) / 6) -
          algebraMap (𝓞 F) A.R (A.primitive_zeta12.toInteger ^ (2 * j)) : A.R) : F) < 1 :=
      hmap_extend_le hmem
    have hcoe2 : ((U.u ^ ((Ideal.absNorm v.asIdeal - 1) / 6) -
          algebraMap (𝓞 F) A.R (A.primitive_zeta12.toInteger ^ (2 * j)) : A.R) : F) =
        (U.u : F) ^ ((Ideal.absNorm v.asIdeal - 1) / 6) - (A.zeta12 ^ 2) ^ j := by
      simp only [Subalgebra.coe_sub, Subalgebra.coe_pow]
      congr 1
      push_cast
      rw [show (algebraMap (𝓞 F) F A.primitive_zeta12.toInteger) = A.zeta12 from
        A.primitive_zeta12.coe_toInteger, pow_mul]
    rw [hcoe2] at hval2
    exact hval2

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound.ConductorEstimate.RawInducerArithmetic

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound.ConductorEstimate
noncomputable section
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem raw_plus_inducer_conductor_bound
    (R : PrincipalMellin.ActualRecipe S η)
    (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A)
    (hU : ∀ u : Frequency R, (U u).u = u.val.val)
    (P : Frequency R → Detector.PrimitiveFrequencyCharacter F)
    (hP : ∀ (u : Frequency R) (I : R.A.Exterior),
      AllRowEuler.InitialSeparation.plusExteriorCoefficient R.σ (U u) I =
        Detector.deletedPrimitiveIdealCoefficient F (P u)
          (RawHeckeRows.rawDeletionSet (U u)) I.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Frequency R,
      1 + (Ideal.absNorm (P u).conductor : ℝ) ≤ C * frequencyNorm R u := by
  letI : IsPrincipalIdealRing R.A.R :=
    R.A.principalIdealRing_of_classGroup_subsingleton R.classKilled
  have hSix : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      ¬ (Ideal.absNorm v.asIdeal).Coprime 6 →
        v ∈ (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) := by
    intro v hv
    by_contra hn
    exact hv (ArithmeticContext.actual_outside_norm_coprime_six R.A v hn)
  obtain ⟨C, hC, hcost⟩ := RawInducerArithmetic.integral_kummer_conductor_cost F
    R.A.zeta12 R.A.primitive_zeta12 R.σ _ R.A.Sf.finite_toSet hSix
  refine ⟨1 + C, by positivity, ?_⟩
  intro u
  have hK := RawInducerArithmetic.raw_plus_inducer_isKummer R.A R.σ (U u) (P u) (hP u)
  have hbound := hcost (U u).u (U u).generates.1 (P u) hK
  have hnorm := RawInducerArithmetic.actual_frequency_norm_dictionary R u
  rw [hU u, ← hnorm.1] at hbound
  calc
    1 + (Ideal.absNorm (P u).conductor : ℝ) ≤
        frequencyNorm R u + C * frequencyNorm R u := add_le_add hnorm.2 hbound
    _ = (1 + C) * frequencyNorm R u := by ring

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound.ConductorEstimate

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem continued_plus_strip_bound
    (R : PrincipalMellin.ActualRecipe S η)
    (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A)
    (plus : Frequency R → ℂ → ℂ)
    (hU : ∀ u : Frequency R, (U u).u = u.val.val)
    (hplus : ∀ u : Frequency R, u ≠ principalFrequency R →
      DifferentiableOn ℂ (plus u) {s : ℂ | 0 < s.re})
    (hplusSeries : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
      plus u s = AllRowEuler.InitialSeparation.plusL R.σ (U u) s)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ ε : ℝ, 0 < ε →
      ∃ B : ℝ, 0 < B ∧ ∀ u : Frequency R, u ≠ principalFrequency R →
        1 ≤ frequencyNorm R u → ∀ w : ℂ,
        w ∈ comparisonClosedStrip a b →
        ‖plus u w‖ ≤ B * (frequencyNorm R u) ^ (1 / 2 + ε) *
          (2 + |w.im|) ^ d := by
  classical
  obtain ⟨C, U₀, hC, hU₀⟩ := RawHeckeRows.actual_context_and_raw_frequencies R
  obtain ⟨P, M, hfinite, hP, hM⟩ :=
    RawHeckeRows.actual_raw_masked_inducers R C hC U hU
  obtain ⟨Ccond, hCcond, hcond⟩ :=
    ConductorEstimate.raw_plus_inducer_conductor_bound R U hU P hP
  have hF : NumberField.IsTotallyComplex F :=
    primitive12_totallyComplex F R.A.zeta12 R.A.primitive_zeta12
  obtain ⟨d, hd, hHeckeBound⟩ :=
    ConductorEstimate.nonprincipal_hecke_positive_strip_bound F hF a b ha hab
  refine ⟨d, hd, ?_⟩
  intro ε hε
  have hεhalf : 0 < ε / 2 := by positivity
  obtain ⟨BH, hBH, hH⟩ := hHeckeBound (ε / 2) hεhalf
  obtain ⟨BM, hBM, hMask⟩ :=
    ConductorEstimate.raw_deletion_mask_subpower R U hU a (ε / 2) ha hεhalf
  let p : ℝ := 1 / 2 + ε / 2
  have hp : 0 ≤ p := by dsimp [p]; linarith
  refine ⟨BH * Ccond ^ p * BM, by positivity, ?_⟩
  intro u hu hNu w hw
  have hwlo : a ≤ w.re := hw.1
  have hwhi : w.re ≤ b := hw.2
  have hwpos : 0 < w.re := ha.trans_le hwlo
  have hnp : ¬ (P u).character.IsPrincipal :=
    (RawHeckeRows.actual_raw_inducers_nonprincipal
      R u (U u) (hU u) hu (P u) (M u) (hP u) (hM u)).1
  let H := nonprincipalRayHeckeData F hF (P u).conductor
    (P u).conductor_ne_zero (P u).character (P u).primitive hnp
  have heq : plus u w = H.L w * Detector.finiteEulerDeletionMask F
      (RawHeckeRows.rawDeletionSet (U u))
      (fun v => (P u).character v.asIdeal) w :=
    ConductorEstimate.deleted_exterior_continuation_eq R.A (P u) H
      (RawHeckeRows.rawDeletionSet (U u)) (hfinite u) Set.subset_union_left
      (AllRowEuler.InitialSeparation.plusExteriorCoefficient R.σ (U u)) (hP u)
      (plus u) (hplus u hu) (hplusSeries u) w hwpos
  have hL : ‖H.L w‖ ≤ BH * (1 + (Ideal.absNorm (P u).conductor : ℝ)) ^ p *
      (2 + |w.im|) ^ d := hH (P u).conductor (P u).conductor_ne_zero
        (P u).character (P u).primitive hnp w hwlo hwhi
  have hmask : ‖Detector.finiteEulerDeletionMask F
      (RawHeckeRows.rawDeletionSet (U u))
      (fun v => (P u).character v.asIdeal) w‖ ≤ BM * (frequencyNorm R u) ^ (ε / 2) :=
    hMask u (fun v => (P u).character v.asIdeal) w
      (fun v _ => RayUnitary.ray_character_norm_le_one F (P u).conductor
        (P u).conductor_ne_zero (P u).character v.asIdeal) hwlo
  have hNpos : 0 < frequencyNorm R u := zero_lt_one.trans_le hNu
  have hcpow : (1 + (Ideal.absNorm (P u).conductor : ℝ)) ^ p ≤
      Ccond ^ p * (frequencyNorm R u) ^ p := by
    calc
      _ ≤ (Ccond * frequencyNorm R u) ^ p :=
        Real.rpow_le_rpow (by positivity) (hcond u) hp
      _ = _ := Real.mul_rpow hCcond.le hNpos.le
  calc
    ‖plus u w‖ = ‖H.L w‖ * ‖Detector.finiteEulerDeletionMask F
        (RawHeckeRows.rawDeletionSet (U u))
        (fun v => (P u).character v.asIdeal) w‖ := by rw [heq, norm_mul]
    _ ≤ (BH * (1 + (Ideal.absNorm (P u).conductor : ℝ)) ^ p *
        (2 + |w.im|) ^ d) * (BM * (frequencyNorm R u) ^ (ε / 2)) :=
      mul_le_mul hL hmask (norm_nonneg _) (by positivity)
    _ ≤ (BH * (Ccond ^ p * (frequencyNorm R u) ^ p) *
        (2 + |w.im|) ^ d) * (BM * (frequencyNorm R u) ^ (ε / 2)) := by
      gcongr
    _ = (BH * Ccond ^ p * BM) * (frequencyNorm R u) ^ (1 / 2 + ε) *
        (2 + |w.im|) ^ d := by
      have hpow : (frequencyNorm R u) ^ p * (frequencyNorm R u) ^ (ε / 2) =
          (frequencyNorm R u) ^ (1 / 2 + ε) := by
        rw [← Real.rpow_add hNpos]
        congr 1
        dsimp [p]
        ring
      calc
        _ = (BH * Ccond ^ p * BM) *
            ((frequencyNorm R u) ^ p * (frequencyNorm R u) ^ (ε / 2)) *
            (2 + |w.im|) ^ d := by ring
        _ = _ := by rw [hpow]

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.DeletedPrimeCoefficients
section






namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic
noncomputable section
open scoped Classical NumberField
open IsDedekindDomain LocalFiniteSums
variable {F : Type} [Field F] [NumberField F]

 def rawValuationIdeal (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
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

theorem source_kummer_raw_prime_values
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (U : AllRowEuler.InitialSeparation.RawFrequency A)
    (χ : Detector.PrimitiveFrequencyCharacter F)
    (hχ : Detector.IsKummerFrequencyCharacter F A.zeta12 σ
      (A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
      (Units.mk0 (U.u : F) (by exact_mod_cast U.generates.1)) χ) :
    Detector.conductorSupportedOn F (RawHeckeRows.rawDeletionSet U) χ ∧
    ∀ p : LocalFiniteSums.ExteriorPrime A,
      AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U
        (LocalFiniteSums.primeIdeal p) =
      if U.ideal.val ≤ p.val.asIdeal then 0 else χ.character p.val.asIdeal := by
  classical
  constructor
  ·
    intro v hvle
    by_contra hvD
    simp only [RawHeckeRows.rawDeletionSet, Set.mem_union, Set.mem_setOf_eq, not_or] at hvD
    obtain ⟨hvSf, hnot⟩ := hvD
    have huval : v.valuation F (U.u : F) = 1 :=
      ArithmeticContext.actual_generator_valuation_unit A U.ideal U.u
        (Units.mk0 (U.u : F) (by exact_mod_cast U.generates.1)) U.generates rfl v hvSf hnot
    obtain ⟨hcop, _⟩ := hχ v hvSf huval
    have htop : (⊤ : Ideal (𝓞 F)) ≤ v.asIdeal := by rw [← hcop]; exact sup_le le_rfl hvle
    exact v.isPrime.ne_top (top_unique htop)
  ·
    intro p
    have hvSf : p.val ∉ A.Sf :=
      ArithmeticContext.actual_exterior_prime_outside A (primeIdeal p) p.val rfl
    by_cases hle : U.ideal.val ≤ p.val.asIdeal
    ·
      rw [if_pos hle]
      change AllRowEuler.UnitCovariance.residueCoefficient σ (primeIdeal p) U.u = 0
      have hu : Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u = 0 := by
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        have h1 : U.u ∈ Ideal.span {U.u} := Ideal.mem_span_singleton_self U.u
        rw [U.generates.2] at h1
        exact Ideal.map_mono hle h1
      have hres : A.sexticResidue (primeIdeal p) U.u = 0 := by
        unfold SArithmeticData.sexticResidue SArithmeticData.residueValue
        rw [hu, MulChar.map_zero]
      rw [AllRowEuler.UnitCovariance.residueCoefficient_eq, hres, map_zero]
    ·
      rw [if_neg hle]
      have huval : p.val.valuation F (U.u : F) = 1 :=
        ArithmeticContext.actual_generator_valuation_unit A U.ideal U.u
          (Units.mk0 (U.u : F) (by exact_mod_cast U.generates.1)) U.generates rfl p.val hvSf hle
      obtain ⟨hpc, j, hjval, hjchar⟩ := hχ p.val hvSf huval
      let z : A.R := algebraMap (𝓞 F) A.R A.primitive_zeta12.toInteger
      have hz : (z : F) = A.zeta12 := A.primitive_zeta12.coe_toInteger
      have hlt : p.val.valuation F
          ((U.u ^ ((Ideal.absNorm p.val.asIdeal - 1) / 6) - z ^ (2 * j.val) : A.R) : F) < 1 := by
        simpa only [Units.val_mk0, Subalgebra.coe_sub, Subalgebra.coe_pow, hz, pow_mul] using hjval
      let q := Ideal.Quotient.mk (A.extendIdeal (primeIdeal p))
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
      have hred : q (z ^ (2 * j.val)) = q U.u ^ ((Ideal.absNorm p.val.asIdeal - 1) / 6) := by
        rw [map_sub, map_pow] at hzero
        exact (sub_eq_zero.mp hzero).symm

      have hmap_extend_le : A.extendIdeal (primeIdeal p) ≤ rawValuationIdeal A p.val hvSf := by
        apply Ideal.map_le_iff_le_comap.mpr
        intro a ha
        change p.val.valuation F (((algebraMap (𝓞 F) A.R) a : A.R) : F) < 1
        have hcoe : (((algebraMap (𝓞 F) A.R) a : A.R) : F) = algebraMap (𝓞 F) F a := rfl
        rw [hcoe]
        exact (p.val.valuation_lt_one_iff_mem (K := F) a).mpr ha
      have hunit : IsUnit (q U.u) := by
        have hmax : (A.extendIdeal (primeIdeal p)).IsMaximal := by
          apply Ideal.Quotient.maximal_of_isField
          exact (A.exteriorLocalResidueEquiv (primeIdeal p) p.val rfl).toMulEquiv.isField
            (Field.toIsField (SArithmeticData.exteriorLocalResidue p.val))
        haveI := hmax
        rw [isUnit_iff_ne_zero]
        intro hz0
        have hmem : U.u ∈ A.extendIdeal (primeIdeal p) := Ideal.Quotient.eq_zero_iff_mem.mp hz0
        have hlt' : p.val.valuation F (U.u : F) < 1 := hmap_extend_le hmem
        rw [huval] at hlt'
        exact lt_irrefl 1 hlt'
      obtain ⟨u, hu⟩ := hunit
      obtain ⟨k, hk, hkchar, hkred⟩ :=
        A.sexticResidueFamily_normalized.2.1 (primeIdeal p) p.val rfl u
      rw [A.exteriorResidue_card (primeIdeal p), hu] at hkred
      have hkj : k = j.val :=
        (A.exterior_sextic_primitive (primeIdeal p) p.val.isPrime.ne_top).pow_inj hk j.isLt (by
          have hh := hkred.trans hred.symm
          simpa only [z, ← map_pow, pow_mul] using hh)
      have hres : A.sexticResidue (primeIdeal p) U.u = (A.zeta12 ^ 2) ^ j.val := by
        have h1 : A.sexticResidue (primeIdeal p) U.u =
            ((A.sexticResidueFamily (primeIdeal p)) u : F) := by
          unfold SArithmeticData.sexticResidue SArithmeticData.residueValue
          rw [← hu, MulChar.ofUnitHom_coe]
        rw [h1, hkchar, hkj, pow_mul]
      change AllRowEuler.UnitCovariance.residueCoefficient σ (primeIdeal p) U.u =
        χ.character p.val.asIdeal
      rw [AllRowEuler.UnitCovariance.residueCoefficient_eq, hres, ← hjchar]

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.PrimitiveInductionConductorSupport
section








namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic
noncomputable section
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem target_primitive_inducer
    (R : PrincipalMellin.ActualRecipe S η) :
    ∃ η0 : Detector.PrimitiveFrequencyCharacter F,
      Detector.conductorSupportedOn F
        (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) η0 ∧
      (∀ I : R.A.Exterior, η0.character I.val = R.target I.val) ∧
      ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
        I ⊔ (R.A.modulus * η0.conductor) = ⊤ → η0.character I = R.target I := by
  classical
  obtain ⟨χ, hχprinc, hχprim⟩ :=
    PrincipalMu12Pointwise.principal_primitive_top_character_exists F

  have hmod : ∀ I : R.A.Exterior, I.val ⊔ R.A.modulus = ⊤ := by
    intro I
    by_contra h
    obtain ⟨v, hv⟩ := (IsDedekindDomain.HeightOneSpectrum.ideal_ne_top_iff_exists
      (NumberField.RingOfIntegers.not_isField F) (I.val ⊔ R.A.modulus)).mp h
    have hvSf : v ∈ R.A.Sf := R.A.modulus_support v (le_sup_right.trans hv)
    have hI : I.val ⊔ v.asIdeal = ⊤ :=
      (R.A.exterior_iff ⟨I.val, I.property.1⟩).mp I.property.2 v hvSf
    have hIv : I.val ≤ v.asIdeal := le_sup_left.trans hv
    exact v.isPrime.ne_top (top_le_iff.mp (hI ▸ sup_le hIv le_rfl))
  refine ⟨⟨⊤, top_ne_bot, χ, hχprim⟩, ?_, ?_, ?_⟩
  · intro v hv
    exact absurd (top_le_iff.mp hv) v.isMaximal.ne_top
  · intro I
    rw [hχprinc I.val I.property.1 (by simp),
      R.probe.principal I.val I.property.1 (hmod I)]
  · intro I hI hsup
    have hsup' : I ⊔ R.A.modulus = ⊤ := by simpa using hsup
    rw [hχprinc I hI (by simp), R.probe.principal I hI hsup']

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.TwistedDeletedCoefficientInduction
section









section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic
noncomputable section
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]

private theorem exterior_prime (A : SArithmeticData F)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
    v.asIdeal ⊔ A.cS = ⊤ := by
  apply Ideal.sup_prod_eq_top
  intro w hw
  apply v.isMaximal.coprime_of_ne w.isMaximal
  intro he
  exact hv (IsDedekindDomain.HeightOneSpectrum.ext he ▸ hw)

theorem deleted_primitive_inducers_eq
    (A : SArithmeticData F)
    (D : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (hD : D.Finite)
    (hSf : (A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) ⊆ D)
    (ν ψ : Detector.PrimitiveFrequencyCharacter F)
    (h : ∀ I : A.Exterior,
      Detector.deletedPrimitiveIdealCoefficient F ν D I.val =
        Detector.deletedPrimitiveIdealCoefficient F ψ D I.val) :
    ν = ψ := by
  classical
  haveI htc : NumberField.IsTotallyComplex F :=
    primitive12_totallyComplex F A.zeta12 A.primitive_zeta12
  refine primitive_inducers_eq_of_cofinite_prime_values (F := F) ν ψ ?_
  rw [Filter.eventually_cofinite]
  refine hD.subset ?_
  intro v hv
  by_contra hvD
  have hvSf : v ∉ A.Sf := fun hmem => hvD (hSf (by simpa using hmem))
  have hcop : v.asIdeal ⊔ A.cS = ⊤ := exterior_prime A v hvSf

  have hnot : ¬ (∃ w ∈ D, v.asIdeal ≤ w.asIdeal) := by
    rintro ⟨w, hwD, hle⟩
    exact hvD (IsDedekindDomain.HeightOneSpectrum.ext
      (v.isMaximal.eq_of_le w.isMaximal.ne_top hle) ▸ hwD)
  have hν : Detector.deletedPrimitiveIdealCoefficient F ν D v.asIdeal =
      ν.character v.asIdeal := by
    unfold Detector.deletedPrimitiveIdealCoefficient
    rw [if_neg hnot]
  have hψ : Detector.deletedPrimitiveIdealCoefficient F ψ D v.asIdeal =
      ψ.character v.asIdeal := by
    unfold Detector.deletedPrimitiveIdealCoefficient
    rw [if_neg hnot]
  have hI := h ⟨v.asIdeal, v.ne_bot, hcop⟩
  exact hv (hν.symm.trans (hI.trans hψ))

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic.DeletedCoefficient
noncomputable section
open scoped Classical NumberField
open IsDedekindDomain LocalFiniteSums
variable {F : Type} [Field F] [NumberField F]

private theorem exterior_mul_iff (A : SArithmeticData F) (I J : Ideal (𝓞 F)) :
    (I * J ≠ ⊥ ∧ I * J ⊔ A.cS = ⊤) ↔
      (I ≠ ⊥ ∧ I ⊔ A.cS = ⊤) ∧ (J ≠ ⊥ ∧ J ⊔ A.cS = ⊤) := by
  constructor
  · intro h
    have hI : I ⊔ A.cS = ⊤ := top_unique (by
      rw [← h.2]; exact sup_le_sup_right Ideal.mul_le_left _)
    have hJ : J ⊔ A.cS = ⊤ := top_unique (by
      rw [← h.2]; exact sup_le_sup_right Ideal.mul_le_right _)
    exact ⟨⟨left_ne_zero_of_mul h.1, hI⟩, right_ne_zero_of_mul h.1, hJ⟩
  · rintro ⟨hI, hJ⟩
    refine ⟨mul_ne_zero hI.1 hJ.1, ?_⟩
    rw [Ideal.mul_sup_eq_of_coprime_left hI.2]
    exact hJ.2

 def plusCoeff (A : SArithmeticData F) (σ : F →+* ℂ)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) (I : Ideal (𝓞 F)) : ℂ :=
  if hI : I ≠ ⊥ ∧ I ⊔ A.cS = ⊤ then
    AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U ⟨I, hI⟩ else 0

private theorem plusCoeff_ext_mul (A : SArithmeticData F) (σ : F →+* ℂ)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) (I J : A.Exterior) :
    AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U (ExteriorIdealEuler.mul I J) =
      AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U I *
        AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U J := by
  have hb : ∀ K : A.Exterior,
      AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U K =
        σ (A.sexticResidue K U.u) := fun K =>
    AllRowEuler.UnitCovariance.residueCoefficient_eq (σ := σ) K U.u
  rw [hb, hb, hb,
    show A.sexticResidue (ExteriorIdealEuler.mul I J) U.u =
      A.sexticResidue I U.u * A.sexticResidue J U.u from
      A.sexticResidueFamily_normalized.2.2 I J _ rfl U.u,
    map_mul]

private theorem plusCoeff_mul (A : SArithmeticData F) (σ : F →+* ℂ)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) (I J : Ideal (𝓞 F)) :
    plusCoeff A σ U (I * J) = plusCoeff A σ U I * plusCoeff A σ U J := by
  have he := exterior_mul_iff A I J
  unfold plusCoeff
  by_cases hI : I ≠ ⊥ ∧ I ⊔ A.cS = ⊤
  · by_cases hJ : J ≠ ⊥ ∧ J ⊔ A.cS = ⊤
    · rw [dif_pos (he.mpr ⟨hI, hJ⟩), dif_pos hI, dif_pos hJ]
      exact plusCoeff_ext_mul A σ U ⟨I, hI⟩ ⟨J, hJ⟩
    · rw [dif_neg (fun h => hJ (he.mp h).2), dif_pos hI, dif_neg hJ, mul_zero]
  · rw [dif_neg (fun h => hI (he.mp h).1), dif_neg hI, zero_mul]

private theorem plusCoeff_one (A : SArithmeticData F) (σ : F →+* ℂ)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) : plusCoeff A σ U ⊤ = 1 := by
  have h := (AllRowEuler.InitialSeparation.raw_plus_isCoefficient (σ := σ) U).map_one
  simpa [plusCoeff, ExteriorIdealEuler.one] using h

private theorem plusCoeff_mask (A : SArithmeticData F) (σ : F →+* ℂ)
    (U : AllRowEuler.InitialSeparation.RawFrequency A)
    (χ : Detector.PrimitiveFrequencyCharacter F)
    (hprime : ∀ p : ExteriorPrime A,
      AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U (primeIdeal p) =
      if U.ideal.val ≤ p.val.asIdeal then 0 else χ.character p.val.asIdeal) :
    ∀ I : Ideal (𝓞 F), plusCoeff A σ U I =
      Detector.deletedPrimitiveIdealCoefficient F χ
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
  have hprimes (v : HeightOneSpectrum (𝓞 F)) : plusCoeff A σ U v.asIdeal = g v.asIdeal := by
    by_cases hv : v ∈ A.Sf
    · have hout : ¬ (v.asIdeal ≠ ⊥ ∧ v.asIdeal ⊔ A.cS = ⊤) := by
        simpa [v.ne_bot] using (hexterior v).not.mpr (by simpa using hv)
      rw [show plusCoeff A σ U v.asIdeal = 0 from by
        unfold plusCoeff
        exact dif_neg hout, hgprime]
      simp [D, hv]
    · let p : ExteriorPrime A := ⟨v, (hexterior v).mpr hv⟩
      have hbridge : plusCoeff A σ U v.asIdeal =
          AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U (primeIdeal p) := by
        unfold plusCoeff
        rw [dif_pos ⟨v.ne_bot, (hexterior v).mpr hv⟩]
        exact congrArg (AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U)
          (Subtype.ext rfl)
      have hpv : p.val.asIdeal = v.asIdeal := rfl
      have hmem : v ∈ D ↔ U.ideal.val ≤ v.asIdeal := by
        unfold D
        rw [Set.mem_union]
        simp [hv]
      rw [hbridge, hprime p, hgprime]
      by_cases hd : U.ideal.val ≤ v.asIdeal
      · rw [if_pos (by rwa [hpv]), if_pos (hmem.mpr hd)]
      · rw [if_neg (by rwa [hpv]), if_neg (fun h => hd (hmem.mp h))]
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
  change plusCoeff A σ U I = g I
  refine WfDvdMonoid.induction_on_irreducible (motive := fun I => plusCoeff A σ U I = g I)
    I ?_ ?_ ?_
  · have hf0 : plusCoeff A σ U ⊥ = 0 := by
      unfold plusCoeff
      exact dif_neg (by simp)
    change plusCoeff A σ U ⊥ = g ⊥
    rw [hf0]
    simp [g, Detector.deletedPrimitiveIdealCoefficient,
      (χ.character.eq_zero_iff' ⊥).mpr (Or.inl rfl)]
  · intro I hI
    have he : I = ⊤ := Ideal.isUnit_iff.mp hI
    subst I
    rw [plusCoeff_one A σ U]
    have hd : ¬ ∃ v ∈ D, (⊤ : Ideal (𝓞 F)) ≤ v.asIdeal := by
      rintro ⟨v, _, hv⟩
      exact v.isPrime.ne_top (top_le_iff.mp hv)
    simp only [g, Detector.deletedPrimitiveIdealCoefficient, if_neg hd,
      RayClassCharacter.map_top']
  · intro J p hJ hp hInd
    let v : HeightOneSpectrum (𝓞 F) :=
      ⟨p, Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp),
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp).ne_zero⟩
    change plusCoeff A σ U (p * J) = g (p * J)
    rw [plusCoeff_mul, hgmul, hInd, hprimes v]

theorem plus_coefficient_of_prime_values
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (U : AllRowEuler.InitialSeparation.RawFrequency A)
    (χ : Detector.PrimitiveFrequencyCharacter F)
    (hprime : ∀ p : LocalFiniteSums.ExteriorPrime A,
      AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U
        (LocalFiniteSums.primeIdeal p) =
      if U.ideal.val ≤ p.val.asIdeal then 0 else χ.character p.val.asIdeal)
    (I : A.Exterior)
    (hI : ¬ ∃ v ∈ RawHeckeRows.rawDeletionSet U, I.val ≤ v.asIdeal) :
    AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U I =
      χ.character I.val := by
  have hmask := plusCoeff_mask A σ U χ hprime I.val
  have hbridge : plusCoeff A σ U I.val =
      AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U I := by
    unfold plusCoeff
    rw [dif_pos I.property]
    exact congrArg (AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U)
      (Subtype.ext (rfl : (⟨I.val, I.property⟩ : A.Exterior).val = I.val))
  rw [← hbridge, hmask]
  unfold Detector.deletedPrimitiveIdealCoefficient
  rw [if_neg (by simpa [RawHeckeRows.rawDeletionSet] using hI)]

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic.DeletedCoefficient

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic.DeletedCoefficient
noncomputable section
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]

theorem twist_conductor_supported
    (D : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (η0 χ ψ : Detector.PrimitiveFrequencyCharacter F)
    (hη0 : Detector.conductorSupportedOn F D η0)
    (hχ : Detector.conductorSupportedOn F D χ)
    (htwist : Detector.IsPrimitiveFrequencyTwist F η0 χ ψ) :
    Detector.conductorSupportedOn F D ψ := by
  intro v hv
  have hprod : η0.conductor * χ.conductor ≤ ψ.conductor :=
    Detector.finite_mask_twist_conductor_le F η0 χ ψ htwist
  have hle : η0.conductor * χ.conductor ≤ v.asIdeal := le_trans hprod hv
  rcases (Ideal.IsPrime.mul_le v.isPrime).mp hle with h | h
  · exact hη0 v h
  · exact hχ v h

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic.DeletedCoefficient

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic
noncomputable section
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]

private theorem coprime_of_avoiding_support
    (D : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (I m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (hsupport : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      m ≤ v.asIdeal → v ∈ D)
    (havoid : ¬ ∃ v ∈ D, I ≤ v.asIdeal) : I ⊔ m = ⊤ := by
  by_contra hn
  obtain ⟨p, hp, hpm⟩ := Ideal.exists_le_maximal (I ⊔ m) hn
  have hp0 : p ≠ ⊥ := by
    intro he
    exact hm (le_bot_iff.mp (le_sup_right.trans (hpm.trans_eq he)))
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨p, hp.isPrime, hp0⟩
  exact havoid ⟨v, hsupport v (le_sup_right.trans hpm), le_sup_left.trans hpm⟩

private theorem plus_zero_at_common_frequency_prime
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) (I : A.Exterior)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (hIv : I.val ≤ v.asIdeal) (hUv : U.ideal.val ≤ v.asIdeal) :
    AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U I = 0 := by
  have hvS : v.asIdeal ⊔ A.cS = ⊤ :=
    top_unique (I.property.2 ▸ sup_le_sup_right hIv A.cS)
  let p : LocalFiniteSums.ExteriorPrime A := ⟨v, hvS⟩
  let P := LocalFiniteSums.primeIdeal p
  letI : Nontrivial (A.R ⧸ A.extendIdeal P) :=
    Ideal.Quotient.nontrivial_iff.mpr (A.residue_extendIdeal_ne_top P v.isPrime.ne_top)
  have hu : U.u ∈ A.extendIdeal P := by
    have hmem : U.u ∈ Ideal.span {U.u} := Ideal.mem_span_singleton_self _
    rw [U.generates.2] at hmem
    exact Ideal.map_mono hUv hmem
  have hz : Ideal.Quotient.mk (A.extendIdeal P) U.u = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hu
  have hnonunit : ¬ IsUnit (Ideal.Quotient.mk (A.extendIdeal I) U.u) := by
    intro hunit
    have hle : A.extendIdeal I ≤ A.extendIdeal P := Ideal.map_mono hIv
    have hu' := hunit.map (Ideal.Quotient.factor hle)
    rw [Ideal.Quotient.factor_mk, hz] at hu'
    exact not_isUnit_zero hu'
  exact MulChar.map_nonunit _ hnonunit

theorem deleted_raw_minus_of_prime_values
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus)
    (U : AllRowEuler.InitialSeparation.RawFrequency A)
    (η0 χ ψ : Detector.PrimitiveFrequencyCharacter F)
    (hη0 : Detector.conductorSupportedOn F
      (A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) η0)
    (htarget : ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
      I ⊔ (A.modulus * η0.conductor) = ⊤ → η0.character I = η I)
    (hχ : Detector.conductorSupportedOn F (RawHeckeRows.rawDeletionSet U) χ)
    (hprime : ∀ p : LocalFiniteSums.ExteriorPrime A,
      AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U
        (LocalFiniteSums.primeIdeal p) =
      if U.ideal.val ≤ p.val.asIdeal then 0 else χ.character p.val.asIdeal)
    (htwist : Detector.IsPrimitiveFrequencyTwist F η0 χ ψ) :
    ∀ I : A.Exterior,
      AllRowEuler.InitialSeparation.minusExteriorCoefficient σ η U I =
        Detector.deletedPrimitiveIdealCoefficient F ψ
          (RawHeckeRows.rawDeletionSet U) I.val := by
  have hηD : Detector.conductorSupportedOn F (RawHeckeRows.rawDeletionSet U) η0 :=
    fun v hv => Or.inl (hη0 v hv)
  have hψ := DeletedCoefficient.twist_conductor_supported
    (RawHeckeRows.rawDeletionSet U) η0 χ ψ hηD hχ htwist
  intro I
  unfold Detector.deletedPrimitiveIdealCoefficient
  by_cases hD : ∃ v ∈ RawHeckeRows.rawDeletionSet U, I.val ≤ v.asIdeal
  · rw [if_pos hD]
    obtain ⟨v, hv, hIv⟩ := hD
    rcases hv with hvS | hUv
    · have hcop := (A.exterior_iff ⟨I.val, I.property.1⟩).mp I.property.2 v hvS
      have htop : v.asIdeal = ⊤ := top_unique (hcop ▸ sup_le hIv le_rfl)
      exact (v.isPrime.ne_top htop).elim
    · rw [AllRowEuler.InitialSeparation.minusExteriorCoefficient,
        plus_zero_at_common_frequency_prime A σ U I v hIv hUv, star_zero, mul_zero]
  · rw [if_neg hD]
    have hm : I.val ⊔ A.modulus = ⊤ :=
      coprime_of_avoiding_support (RawHeckeRows.rawDeletionSet U)
        I.val A.modulus A.modulus_ne_zero (fun v hv => Or.inl (A.modulus_support v hv)) hD
    have hη : I.val ⊔ η0.conductor = ⊤ :=
      coprime_of_avoiding_support (RawHeckeRows.rawDeletionSet U)
        I.val η0.conductor η0.conductor_ne_zero hηD hD
    have hc : I.val ⊔ χ.conductor = ⊤ :=
      coprime_of_avoiding_support (RawHeckeRows.rawDeletionSet U)
        I.val χ.conductor χ.conductor_ne_zero hχ hD
    have hp : I.val ⊔ ψ.conductor = ⊤ :=
      coprime_of_avoiding_support (RawHeckeRows.rawDeletionSet U)
        I.val ψ.conductor ψ.conductor_ne_zero hψ hD
    have hηeq := htarget I.val I.property.1 (by
      rw [Ideal.sup_mul_eq_of_coprime_right hη, hm])
    have hψeq := htwist I.val I.property.1 (by
      rw [Ideal.sup_mul_eq_of_coprime_right hp,
        Ideal.sup_mul_eq_of_coprime_right hc, hη])
    rw [AllRowEuler.InitialSeparation.minusExteriorCoefficient,
      DeletedCoefficient.plus_coefficient_of_prime_values A σ U χ hprime I hD]
    simpa only [hηeq, starRingEnd_apply] using hψeq.symm

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic
noncomputable section
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem raw_minus_family_identification
    (R : PrincipalMellin.ActualRecipe S η)
    (V : Detector.FrequencyRepresentatives F
      (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))))
    (e : Frequency R ≃ V.carrier)
    (he : ∀ u : Frequency R, (e u).val = ThetaReflectionData.rowUnit R.A u.val)
    (K : Detector.KummerFrequencyFamily F R.A.zeta12 R.σ
      (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) V)
    (η0 : Detector.PrimitiveFrequencyCharacter F)
    (hη0 : Detector.conductorSupportedOn F
      (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) η0)
    (htarget : ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
      I ⊔ (R.A.modulus * η0.conductor) = ⊤ → η0.character I = R.target I) :
    ∃ T : Detector.TwistedFrequencyFamily F R.A.zeta12 R.σ
        (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) V K η0,
        ∀ (u : Frequency R) (U : AllRowEuler.InitialSeparation.RawFrequency R.A),
          U.u = u.val.val → ∀ I : R.A.Exterior,
            AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target U I =
              Detector.deletedPrimitiveIdealCoefficient F (T.denominator (e u))
                (RawHeckeRows.rawDeletionSet U) I.val := by
  classical
  letI : IsPrincipalIdealRing R.A.R :=
    R.A.principalIdealRing_of_classGroup_subsingleton R.classKilled
  have hSix : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      ¬ (Ideal.absNorm v.asIdeal).Coprime 6 →
        v ∈ (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) := by
    intro v hv
    by_contra hout
    exact hv (ArithmeticContext.actual_outside_norm_coprime_six R.A v hout)
  obtain ⟨T⟩ := Detector.twisted_frequency_family_exists F R.A.zeta12
    R.A.primitive_zeta12 R.σ (R.A.Sf : Set _) R.A.Sf.finite_toSet hSix V K η0
  refine ⟨T, ?_⟩
  intro u U hU
  have hunit : (e u).val =
      Units.mk0 (U.u : F) (by exact_mod_cast U.generates.1) := by
    rw [he u]
    apply Units.ext
    change (u.val.val : F) = (U.u : F)
    rw [hU]
  have hK : Detector.IsKummerFrequencyCharacter F R.A.zeta12 R.σ
      (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
      (Units.mk0 (U.u : F) (by exact_mod_cast U.generates.1))
      (K.numerator (e u)) := by
    rw [← hunit]
    exact K.kummer (e u)
  obtain ⟨hχ, hprime⟩ := source_kummer_raw_prime_values R.A R.σ U
    (K.numerator (e u)) hK
  exact deleted_raw_minus_of_prime_values R.A R.σ R.target U η0
    (K.numerator (e u)) (T.denominator (e u)) hη0 htarget hχ hprime
    (T.induces (e u))

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads
noncomputable section
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem actual_raw_minus_inducer_conductor_bound
    (R : PrincipalMellin.ActualRecipe S η) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (u : Frequency R) (U : AllRowEuler.InitialSeparation.RawFrequency R.A),
        U.u = u.val.val → ∀ ν : Detector.PrimitiveFrequencyCharacter F,
        (∀ I : R.A.Exterior,
          AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target U I =
            Detector.deletedPrimitiveIdealCoefficient F ν
              (RawHeckeRows.rawDeletionSet U) I.val) →
        (Ideal.absNorm ν.conductor : ℝ) ≤ c * frequencyNorm R u := by
  letI : IsPrincipalIdealRing R.A.R :=
    R.A.principalIdealRing_of_classGroup_subsingleton R.classKilled
  have hSix : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      ¬ (Ideal.absNorm v.asIdeal).Coprime 6 →
        v ∈ (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) := by
    intro v hv
    by_contra hout
    exact hv (ArithmeticContext.actual_outside_norm_coprime_six R.A v hout)
  obtain ⟨V, e, he, hnorm⟩ :=
    MinusArithmetic.actual_detector_frequency_representatives R
  obtain ⟨K⟩ := Detector.kummer_frequency_family_exists F R.A.zeta12
    R.A.primitive_zeta12 R.σ (R.A.Sf : Set _) R.A.Sf.finite_toSet hSix V
  obtain ⟨η0, hη0, _, htarget⟩ := MinusArithmetic.target_primitive_inducer R
  obtain ⟨T, hT⟩ :=
    MinusArithmetic.raw_minus_family_identification R V e he K η0 hη0 htarget
  obtain ⟨c, hc, hbound⟩ := Detector.frequency_denominator_conductor_bound F
    R.A.zeta12 R.A.primitive_zeta12 R.σ (R.A.Sf : Set _)
    R.A.Sf.finite_toSet hSix η0 hη0
  refine ⟨c, hc, ?_⟩
  intro u U hU ν hν
  have hD : (RawHeckeRows.rawDeletionSet U).Finite := by
    unfold RawHeckeRows.rawDeletionSet
    apply Set.Finite.union R.A.Sf.finite_toSet
    let s : Finset (Ideal (𝓞 F)) :=
      (UniqueFactorizationMonoid.normalizedFactors U.ideal.val).toFinset
    have hinj : Function.Injective
        (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal) :=
      IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
    have hsub : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | U.ideal.val ≤ v.asIdeal} ⊆
        (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal) ⁻¹'
          (↑s : Set (Ideal (𝓞 F))) := by
      intro v hv
      simp only [Set.mem_preimage, Finset.mem_coe]
      exact Multiset.mem_toFinset.mpr
        ((Ideal.mem_normalizedFactors_iff U.ideal.property.1).mpr ⟨v.isPrime, hv⟩)
    exact (s.finite_toSet.preimage hinj.injOn).subset hsub
  have hEq : ν = T.denominator (e u) :=
    MinusArithmetic.deleted_primitive_inducers_eq R.A
      (RawHeckeRows.rawDeletionSet U) hD Set.subset_union_left
      ν (T.denominator (e u)) (fun I => (hν I).symm.trans (hT u U hU I))
  rw [hEq, ← hnorm u]
  exact hbound V K T (e u)

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.FrobeniusOrderModuloInertia
section






namespace DedekindZetaZeroFree.AbelianQuotient

open scoped NumberField Pointwise

theorem frobeniusQuotientOrder
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (W : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (hw : W.asIdeal.LiesOver p.asIdeal) :
    orderOf
        ((QuotientGroup.mk' (Ideal.inertia (L ≃ₐ[K] L) W.asIdeal))
          (ClassFieldTheory.arithmeticFrobeniusAt (K := K) W)) =
        W.asIdeal.inertiaDeg (𝓞 K) ∧
      Nat.card ((L ≃ₐ[K] L) ⧸ Ideal.inertia (L ≃ₐ[K] L) W.asIdeal) =
        (IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L)).card *
          W.asIdeal.inertiaDeg (𝓞 K) := by
  classical
  let P := p.asIdeal
  let Q := W.asIdeal
  let G := L ≃ₐ[K] L
  let g : G := ClassFieldTheory.arithmeticFrobeniusAt (K := K) W
  letI : Q.LiesOver P := hw
  letI : Field ((𝓞 K) ⧸ P) := Ideal.Quotient.field P
  letI : Field ((𝓞 L) ⧸ Q) := Ideal.Quotient.field Q
  letI : Finite ((𝓞 K) ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  letI : Finite ((𝓞 L) ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient W.ne_bot
  letI : Fintype ((𝓞 K) ⧸ P) := Fintype.ofFinite _
  have hg : IsArithFrobAt (𝓞 K) g Q :=
    IsArithFrobAt.arithFrobAt (𝓞 K) G Q
  let d : MulAction.stabilizer G Q := ⟨g, hg.mem_stabilizer⟩
  let φ := Ideal.Quotient.stabilizerHom Q P G
  have hφ : φ d = FiniteField.frobeniusAlgEquivOfAlgebraic
      ((𝓞 K) ⧸ P) ((𝓞 L) ⧸ Q) := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk Q (g • a) =
      Ideal.Quotient.mk Q a ^ Fintype.card ((𝓞 K) ⧸ P)
    have hQP : Q.under (𝓞 K) = P := hw.over.symm
    have h := hg.mk_apply a
    rw [hQP, Nat.card_eq_fintype_card] at h
    exact h
  have horder : orderOf ((QuotientGroup.mk' (Ideal.inertia G Q)) g) =
      orderOf (φ d) := by
    apply orderOf_eq_orderOf_iff.mpr
    intro n
    rw [← map_pow, ← map_pow]
    change ((g ^ n : G) : G ⧸ Ideal.inertia G Q) = 1 ↔ φ (d ^ n) = 1
    rw [QuotientGroup.eq_one_iff]
    change g ^ n ∈ Ideal.inertia G Q ↔ d ^ n ∈ φ.ker
    rw [Ideal.Quotient.ker_stabilizerHom]
    exact Ideal.coe_mem_inertia (I := Q) (σ := d ^ n)
  constructor
  · change orderOf ((QuotientGroup.mk' (Ideal.inertia G Q)) g) = Q.inertiaDeg (𝓞 K)
    rw [horder, hφ, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
    exact (Ideal.inertiaDeg_eq_of_isMaximal P Q).symm
  · have hcount := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := G) P Q
    have hfinite : (P.primesOver (𝓞 L)).ncard =
        (IsDedekindDomain.primesOverFinset P (𝓞 L)).card := by
      rw [← IsDedekindDomain.coe_primesOverFinset p.ne_bot (𝓞 L), Set.ncard_coe_finset]
    rw [hfinite] at hcount
    have hindex := (Ideal.inertia G Q).card_mul_index
    rw [Subgroup.index_eq_card] at hindex
    change Nat.card (G ⧸ Ideal.inertia G Q) =
      (IsDedekindDomain.primesOverFinset P (𝓞 L)).card * Q.inertiaDeg (𝓞 K)
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Ideal.inertia G Q))
    calc
      Nat.card (Ideal.inertia G Q) * Nat.card (G ⧸ Ideal.inertia G Q) = Nat.card G := hindex
      _ = Nat.card (Ideal.inertia G Q) *
          ((IsDedekindDomain.primesOverFinset P (𝓞 L)).card * Q.inertiaDeg (𝓞 K)) := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using hcount.symm

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Dedekind.LocalEulerPolynomial
section







namespace DedekindZetaZeroFree.AbelianQuotient

open scoped NumberField BigOperators

local instance (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsAbelianGalois K L] : CommGroup (L ≃ₐ[K] L) :=
  { (inferInstance : Group (L ≃ₐ[K] L)) with
    mul_comm := fun σ τ => mul_comm' σ τ }

theorem localEulerPolynomial
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (W : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (hw : W.asIdeal.LiesOver p.asIdeal) (x : ℂ) :
    (∏ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L),
      (1 - x ^ Q.inertiaDeg (𝓞 K))) =
      ∏ ρ : ComplexDual (L ≃ₐ[K] L), (1 - primeArtinValue ρ W * x) := by
  classical
  letI : W.asIdeal.LiesOver p.asIdeal := hw
  have hf := frobeniusQuotientOrder K L p W hw
  have hdet := inertiaCharacterDeterminant
    (Ideal.inertia (L ≃ₐ[K] L) W.asIdeal)
    (ClassFieldTheory.arithmeticFrobeniusAt (K := K) W) x
  dsimp only at hdet
  rw [hf.1, hf.2] at hdet
  have hpos : 0 < W.asIdeal.inertiaDeg (𝓞 K) :=
    Ideal.inertiaDeg_pos W.asIdeal (𝓞 K)
  rw [Nat.mul_div_cancel _ hpos] at hdet
  rw [show (∏ ρ : ComplexDual (L ≃ₐ[K] L), (1 - primeArtinValue ρ W * x)) =
      (1 - x ^ W.asIdeal.inertiaDeg (𝓞 K)) ^
        (IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L)).card from hdet]
  calc
    _ = ∏ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L),
        (1 - x ^ W.asIdeal.inertiaDeg (𝓞 K)) := by
      apply Finset.prod_congr rfl
      intro Q hQ
      have hQ' := (IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (𝓞 L)).mp hQ
      letI : Q.IsPrime := hQ'.1
      letI : Q.LiesOver p.asIdeal := hQ'.2
      rw [Ideal.inertiaDeg_eq_of_isGaloisGroup p.asIdeal Q W.asIdeal (L ≃ₐ[K] L)]
    _ = _ := by rw [Finset.prod_const]

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.TrivialCharacter
section






namespace DedekindZetaZeroFree.AbelianQuotient

open scoped NumberField
open IsDedekindDomain

variable (K : Type) [Field K] [NumberField K]

noncomputable def trivialRayCharacter : RayClassCharacter K ⊤ := by
  classical
  refine { toFun := fun I => if I = ⊥ then 0 else 1
           map_mul' := ?_, map_top' := ?_, eq_zero_iff' := ?_, map_span' := ?_ }
  · intro I J
    simp only [Ideal.mul_eq_bot]
    split_ifs <;> simp_all
  · simp
  · intro I
    simp
  · intro α hα _ _
    simp [Ideal.span_singleton_eq_bot, hα]

theorem trivialRayCharacter_apply (I : Ideal (𝓞 K)) :
    trivialRayCharacter K I = if I = ⊥ then 0 else 1 := by
  classical
  rfl

theorem trivialRayCharacter_eq_primeArtinValue
    (L : Type) [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (p : HeightOneSpectrum (𝓞 K)) (W : HeightOneSpectrum (𝓞 L))
    (_hW : W.asIdeal.LiesOver p.asIdeal) :
    trivialRayCharacter K p.asIdeal =
      primeArtinValue (1 : ComplexDual (L ≃ₐ[K] L)) W := by
  classical
  simp [trivialRayCharacter, primeArtinValue, p.ne_bot]

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Reciprocity.GaloisCharacterRealization
section









noncomputable section

open scoped NumberField Classical
open IsDedekindDomain

namespace DedekindZetaZeroFree.AbelianQuotient

theorem singleCharacterExactRayRealization_normConductor
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L]
    (ρ : ComplexDual (L ≃ₐ[K] L)) (hρ : ρ ≠ 1) :
    let c := ClassFieldTheory.GlobalClassFieldComparison.normConductorRayClassModulus
      K (characterFixedField ρ)
    let m := finiteRayModulusIdeal K c.finitePart
    ∃ χ : DedekindZetaZeroFree.RayClassCharacter K m,
      m ≠ ⊥ ∧ ¬ χ.IsPrincipal ∧
      (∀ (p : HeightOneSpectrum (𝓞 K)) (W : HeightOneSpectrum (𝓞 L)),
        W.asIdeal.LiesOver p.asIdeal →
          (p.asIdeal ⊔ m = ⊤ ↔ Ideal.inertia (L ≃ₐ[K] L) W.asIdeal ≤ ρ.ker)) ∧
      (∀ (p : HeightOneSpectrum (𝓞 K)) (W : HeightOneSpectrum (𝓞 L)),
        W.asIdeal.LiesOver p.asIdeal → χ p.asIdeal = primeArtinValue ρ W) := by
  intro c m
  let E := characterFixedField ρ
  obtain ⟨χ, hχ, hprime⟩ := faithfulConductorRayCharacter K E
    (characterOnFixedField ρ) (characterOnFixedField_ne_one ρ hρ)
  have hsupport : ∀ (p : HeightOneSpectrum (𝓞 K)) (W : HeightOneSpectrum (𝓞 L)),
      W.asIdeal.LiesOver p.asIdeal →
      (p.asIdeal ⊔ m = ⊤ ↔ Ideal.inertia (L ≃ₐ[K] L) W.asIdeal ≤ ρ.ker) := by
    intro p W hW
    let wE : HeightOneSpectrum (𝓞 E) := W.under (𝓞 E)
    haveI : W.asIdeal.LiesOver p.asIdeal := hW
    haveI hwL : W.asIdeal.LiesOver wE.asIdeal := ⟨rfl⟩
    have hwE : wE.asIdeal.LiesOver p.asIdeal :=
      Ideal.LiesOver.tower_bot W.asIdeal wE.asIdeal p.asIdeal
    calc
      p.asIdeal ⊔ m = ⊤ ↔ Algebra.IsUnramifiedAt (𝓞 K) wE.asIdeal :=
        (normConductorIdeal_coprime K E p).trans
          (unramifiedAtAllPrimesAboveIff p wE hwE)
      _ ↔ Ideal.inertia (E ≃ₐ[K] E) wE.asIdeal = ⊥ :=
        unramifiedIffInertiaBot p wE hwE
      _ ↔ Ideal.inertia (L ≃ₐ[K] L) W.asIdeal ≤ ρ.ker := by
        rw [← inertiaRestrictIntermediate E wE W hwL, Subgroup.map_eq_bot_iff]
        change _ ≤ (characterFixedFieldRestriction ρ).ker ↔ _
        rw [characterFixedFieldRestriction_ker]
  refine ⟨χ, finiteRayModulusIdeal_ne_bot K c.finitePart, hχ, hsupport, ?_⟩
  intro p W hW
  by_cases hi : Ideal.inertia (L ≃ₐ[K] L) W.asIdeal ≤ ρ.ker
  · have hp : p.asIdeal ⊔ m = ⊤ := (hsupport p W hW).mpr hi
    let wE : HeightOneSpectrum (𝓞 E) := W.under (𝓞 E)
    haveI : W.asIdeal.LiesOver p.asIdeal := hW
    haveI hwL : W.asIdeal.LiesOver wE.asIdeal := ⟨rfl⟩
    have hwE : wE.asIdeal.LiesOver p.asIdeal :=
      Ideal.LiesOver.tower_bot W.asIdeal wE.asIdeal p.asIdeal
    have hu : Algebra.IsUnramifiedAt (𝓞 K) wE.asIdeal :=
      (normConductorIdeal_coprime K E p).mp hp wE hwE
    rw [primeArtinValue, ite_eq_left hi, hprime p wE hwE hp]
    have hf := arithmeticFrobeniusRestrictUnramifiedBottom E p wE W hwE hwL hu
    rw [← hf]
    exact congrArg (fun z : ℂˣ => (z : ℂ))
      (DFunLike.congr_fun (characterOnFixedField_comp_restriction ρ)
        (ClassFieldTheory.arithmeticFrobeniusAt (K := K) W))
  · rw [primeArtinValue, ite_eq_right hi]
    exact (χ.eq_zero_iff' p.asIdeal).mpr
      (Or.inr (fun hp => hi ((hsupport p W hW).mp hp)))

theorem singleCharacterExactRayRealization
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L]
    (ρ : ComplexDual (L ≃ₐ[K] L)) (hρ : ρ ≠ 1) :
    ∃ m : Ideal (𝓞 K), ∃ χ : DedekindZetaZeroFree.RayClassCharacter K m,
      m ≠ ⊥ ∧ ¬ χ.IsPrincipal ∧
      (∀ (p : HeightOneSpectrum (𝓞 K)) (W : HeightOneSpectrum (𝓞 L)),
        W.asIdeal.LiesOver p.asIdeal →
          (p.asIdeal ⊔ m = ⊤ ↔ Ideal.inertia (L ≃ₐ[K] L) W.asIdeal ≤ ρ.ker)) ∧
      (∀ (p : HeightOneSpectrum (𝓞 K)) (W : HeightOneSpectrum (𝓞 L)),
        W.asIdeal.LiesOver p.asIdeal → χ p.asIdeal = primeArtinValue ρ W) := by
  exact ⟨_, singleCharacterExactRayRealization_normConductor K L ρ hρ⟩

end DedekindZetaZeroFree.AbelianQuotient

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Reciprocity.ConductorRealization
section







namespace DedekindZetaZeroFree.AbelianQuotient

open scoped NumberField
open IsDedekindDomain

theorem conductorRayRealization
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] :
    ∃ m : ComplexDual (L ≃ₐ[K] L) → Ideal (𝓞 K),
    ∃ χ : (ρ : ComplexDual (L ≃ₐ[K] L)) → DedekindZetaZeroFree.RayClassCharacter K (m ρ),
      (∀ ρ, m ρ ≠ ⊥) ∧
      m 1 = ⊤ ∧
      (∀ I : Ideal (𝓞 K), χ 1 I = if I = ⊥ then 0 else 1) ∧
      (∀ ρ, ρ ≠ 1 → ¬ (χ ρ).IsPrincipal) ∧
      (∀ (ρ : ComplexDual (L ≃ₐ[K] L))
        (p : HeightOneSpectrum (𝓞 K)) (W : HeightOneSpectrum (𝓞 L)),
        W.asIdeal.LiesOver p.asIdeal → χ ρ p.asIdeal = primeArtinValue ρ W) := by
  classical
  let F : ComplexDual (L ≃ₐ[K] L) → Σ m : Ideal (𝓞 K), RayClassCharacter K m :=
    fun ρ =>
      if h : ρ = 1 then ⟨⊤, trivialRayCharacter K⟩
      else
        let m := Classical.choose (singleCharacterExactRayRealization K L ρ h)
        ⟨m, Classical.choose
          (Classical.choose_spec (singleCharacterExactRayRealization K L ρ h))⟩
  have hF1 : F 1 = ⟨⊤, trivialRayCharacter K⟩ := dif_pos rfl
  refine ⟨fun ρ => (F ρ).1, fun ρ => (F ρ).2, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ
    change (F ρ).1 ≠ ⊥
    by_cases h : ρ = 1
    · subst h
      rw [hF1]
      exact top_ne_bot
    · have hF : F ρ = ⟨Classical.choose (singleCharacterExactRayRealization K L ρ h),
          Classical.choose (Classical.choose_spec (singleCharacterExactRayRealization K L ρ h))⟩ :=
        dif_neg h
      rw [hF]
      exact (Classical.choose_spec
        (Classical.choose_spec (singleCharacterExactRayRealization K L ρ h))).1
  · change (F 1).1 = ⊤
    rw [hF1]
  · intro I
    change (F 1).2 I = if I = ⊥ then 0 else 1
    rw [hF1]
    exact trivialRayCharacter_apply K I
  · intro ρ hρ
    change ¬ (F ρ).2.IsPrincipal
    have hF : F ρ = ⟨Classical.choose (singleCharacterExactRayRealization K L ρ hρ),
        Classical.choose (Classical.choose_spec (singleCharacterExactRayRealization K L ρ hρ))⟩ :=
      dif_neg hρ
    rw [hF]
    exact (Classical.choose_spec
      (Classical.choose_spec (singleCharacterExactRayRealization K L ρ hρ))).2.1
  · intro ρ p W hW
    change (F ρ).2 p.asIdeal = primeArtinValue ρ W
    by_cases h : ρ = 1
    · subst h
      rw [hF1]
      exact trivialRayCharacter_eq_primeArtinValue K L p W hW
    · have hF : F ρ = ⟨Classical.choose (singleCharacterExactRayRealization K L ρ h),
          Classical.choose (Classical.choose_spec (singleCharacterExactRayRealization K L ρ h))⟩ :=
        dif_neg h
      rw [hF]
      exact (Classical.choose_spec
        (Classical.choose_spec (singleCharacterExactRayRealization K L ρ h))).2.2.2 p W hW

end DedekindZetaZeroFree.AbelianQuotient

end
