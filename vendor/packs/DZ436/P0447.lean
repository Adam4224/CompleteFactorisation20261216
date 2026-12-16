-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0228
public import DZ436.P0443
public import DZ436.P0247
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import DZ436.P0434
public import DZ436.P0460
public import DZ436.P0429
public import Mathlib
public import DZ436.P0442

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.BetaEulerSeries
section






namespace DedekindZetaZeroFree
noncomputable section
open scoped NumberField Classical

def betaLocalTerm (Q σ : ℝ) (e : ℕ) : ℝ :=
  betaLocal Q e * Real.rpow Q (-σ * (e : ℝ))

theorem betaLocalTerm_nonneg (Q σ : ℝ) (hQ : 2 ≤ Q) (hσ : 0 ≤ σ) (e : ℕ) :
    0 ≤ betaLocalTerm Q σ e := by
  unfold betaLocalTerm
  exact mul_nonneg (betaLocal_nonneg Q hQ e) (Real.rpow_nonneg (by linarith) _)

private theorem betaLocalTerm_one (Q σ : ℝ) (hQ : 2 ≤ Q) (k : ℕ) :
    betaLocalTerm Q σ (1 + 3 * k) =
      Real.rpow Q (-σ) * Real.rpow Q (-1 - 3 * σ) ^ k := by
  have hQ0 : 0 < Q := by linarith
  simp only [betaLocalTerm, betaLocal_one_add_three_mul Q hQ, Real.rpow_eq_pow]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le, ← Real.rpow_add hQ0,
    ← Real.rpow_add hQ0]
  congr 1
  push_cast
  ring

private theorem betaLocalTerm_three (Q σ : ℝ) (hQ : 2 ≤ Q) (k : ℕ) :
    betaLocalTerm Q σ (3 * (k + 1)) =
      Real.rpow Q (-(1 / 2 : ℝ) - 3 * σ) * Real.rpow Q (-1 - 3 * σ) ^ k := by
  have hQ0 : 0 < Q := by linarith
  simp only [betaLocalTerm, betaLocal_three_mul Q hQ (k + 1) (by omega), Real.rpow_eq_pow]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le, ← Real.rpow_add hQ0,
    ← Real.rpow_add hQ0]
  congr 1
  push_cast
  ring

private theorem betaLocalTerm_two (Q σ : ℝ) (hQ : 2 ≤ Q) (k : ℕ) :
    betaLocalTerm Q σ (2 + 3 * k) = 0 := by
  simp [betaLocalTerm, betaLocal_two_add_three_mul Q hQ]

private theorem betaLocalTerm_residue_hasSum (Q σ : ℝ) (hQ : 2 ≤ Q) (hσ : 0 ≤ σ) :
    HasSum (fun k => betaLocalTerm Q σ (3 * k))
      (1 + Real.rpow Q (-(1 / 2 : ℝ) - 3 * σ) / (1 - Real.rpow Q (-1 - 3 * σ))) ∧
    HasSum (fun k => betaLocalTerm Q σ (1 + 3 * k))
      (Real.rpow Q (-σ) / (1 - Real.rpow Q (-1 - 3 * σ))) ∧
    HasSum (fun k => betaLocalTerm Q σ (2 + 3 * k)) 0 := by
  have hQ0 : 0 ≤ Q := by linarith
  have hr := hasSum_geometric_of_lt_one (Real.rpow_nonneg hQ0 (-1 - 3 * σ))
    (Real.rpow_lt_one_of_one_lt_of_neg (by linarith : 1 < Q)
      (by linarith : -1 - 3 * σ < 0))
  constructor
  · have h : HasSum (fun k => betaLocalTerm Q σ (3 * (k + 1)))
        (Real.rpow Q (-(1 / 2 : ℝ) - 3 * σ) / (1 - Real.rpow Q (-1 - 3 * σ))) := by
      convert hr.mul_left (Real.rpow Q (-(1 / 2 : ℝ) - 3 * σ)) using 1
      · ext k
        exact betaLocalTerm_three Q σ hQ k
      · exact div_eq_mul_inv _ _
    have h' := (hasSum_nat_add_iff (f := fun k => betaLocalTerm Q σ (3 * k)) 1).mp h
    simpa [betaLocalTerm, betaLocal_zero, add_comm] using h'
  constructor
  · convert hr.mul_left (Real.rpow Q (-σ)) using 1
    · ext k
      exact betaLocalTerm_one Q σ hQ k
    · exact div_eq_mul_inv _ _
  · simp only [betaLocalTerm_two Q σ hQ]
    exact hasSum_zero

theorem betaLocalTerm_summable (Q σ : ℝ) (hQ : 2 ≤ Q) (hσ : 0 ≤ σ) :
    Summable (betaLocalTerm Q σ) := by
  obtain ⟨h0, h1, h2⟩ := betaLocalTerm_residue_hasSum Q σ hQ hσ
  let g : Fin 3 × ℕ → ℝ := fun p => betaLocalTerm Q σ (p.2 * 3 + p.1)
  have hg : Summable g := by
    apply (summable_prod_of_nonneg (fun p => betaLocalTerm_nonneg Q σ hQ hσ _)).2
    constructor
    · intro j
      fin_cases j
      · simpa [g, mul_comm] using h0.summable
      · simpa [g, mul_comm, add_comm] using h1.summable
      · simpa [g, mul_comm, add_comm] using h2.summable
    · exact (hasSum_fintype _).summable
  exact ((Nat.divModEquiv 3).symm.summable_iff).mp
    (by simpa [g, Function.comp_def] using hg.prod_symm)

theorem betaLocalTerm_tsum (Q σ : ℝ) (hQ : 2 ≤ Q) (hσ : 0 ≤ σ) :
    ∑' e : ℕ, betaLocalTerm Q σ e = eulerLocal Q σ := by
  obtain ⟨h0, h1, h2⟩ := betaLocalTerm_residue_hasSum Q σ hQ hσ
  have hs := (betaLocalTerm_summable Q σ hQ hσ).comp_injective
    (Nat.divModEquiv 3).symm.injective
  rw [← (Nat.divModEquiv 3).symm.tsum_eq (betaLocalTerm Q σ)]
  rw [← (Equiv.prodComm (Fin 3) ℕ).tsum_eq
    (fun p : ℕ × Fin 3 => betaLocalTerm Q σ ((Nat.divModEquiv 3).symm p))]
  change (∑' c : Fin 3 × ℕ, (betaLocalTerm Q σ ∘ (Nat.divModEquiv 3).symm) c.swap) = _
  rw [Summable.tsum_prod hs.prod_symm, tsum_fintype, Fin.sum_univ_three]
  simp only [Function.comp_def, Nat.divModEquiv_symm_apply, Prod.swap, Fin.val_zero,
    Fin.val_one, Fin.val_two, add_zero]
  have h0' : ∑' k, betaLocalTerm Q σ (k * 3) =
      1 + Real.rpow Q (-(1 / 2 : ℝ) - 3 * σ) / (1 - Real.rpow Q (-1 - 3 * σ)) := by
    simpa only [mul_comm] using h0.tsum_eq
  have h1' : ∑' k, betaLocalTerm Q σ (k * 3 + 1) =
      Real.rpow Q (-σ) / (1 - Real.rpow Q (-1 - 3 * σ)) := by
    simpa only [mul_comm, add_comm] using h1.tsum_eq
  have h2' : ∑' k, betaLocalTerm Q σ (k * 3 + 2) = 0 := by
    simpa only [mul_comm, add_comm] using h2.tsum_eq
  rw [h0', h1', h2']
  unfold eulerLocal
  ring

theorem eulerLocal_bounds (Q σ : ℝ) (hQ : 2 ≤ Q) (hσ : 0 ≤ σ) :
    1 ≤ eulerLocal Q σ ∧ eulerLocal Q σ ≤ 3 + Real.sqrt 2 := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hr0 : 0 ≤ Real.rpow Q (-1 - 3 * σ) := Real.rpow_nonneg hQ0.le _
  have hr : Real.rpow Q (-1 - 3 * σ) ≤ (1 / 2 : ℝ) := by
    calc
      Real.rpow Q (-1 - 3 * σ) ≤ Real.rpow Q (-1) :=
        Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      _ ≤ Real.rpow 2 (-1) := Real.rpow_le_rpow_of_nonpos (by norm_num) hQ (by norm_num)
      _ = 1 / 2 := by norm_num [Real.rpow_neg_one]
  have ha0 : 0 ≤ Real.rpow Q (-σ) := Real.rpow_nonneg hQ0.le _
  have ha : Real.rpow Q (-σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith)
  have hb0 : 0 ≤ Real.rpow Q (-(1 / 2 : ℝ) - 3 * σ) := Real.rpow_nonneg hQ0.le _
  have hb : Real.rpow Q (-(1 / 2 : ℝ) - 3 * σ) ≤ Real.sqrt 2 / 2 := by
    calc
      Real.rpow Q (-(1 / 2 : ℝ) - 3 * σ) ≤ Real.rpow Q (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      _ ≤ Real.rpow 2 (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hQ (by norm_num)
      _ = Real.sqrt 2 / 2 := by
        simp only [Real.rpow_eq_pow]
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
        have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        have hp := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
        field_simp
        nlinarith
  unfold eulerLocal
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (add_nonneg ha0 hb0) (by linarith))
  · have hfrac : (Real.rpow Q (-σ) + Real.rpow Q (-(1 / 2 : ℝ) - 3 * σ)) /
        (1 - Real.rpow Q (-1 - 3 * σ)) ≤ 2 + Real.sqrt 2 := by
      apply (div_le_iff₀ (by linarith : 0 < 1 - Real.rpow Q (-1 - 3 * σ))).2
      have hs0 := Real.sqrt_nonneg (2 : ℝ)
      nlinarith
    linarith

variable {F : Type} [Field F] [NumberField F] {cS : Ideal (𝓞 F)}

def supportedExteriorIdeals (f : ExteriorSquarefreeIdeal cS) : Set (ExteriorIdeal cS) :=
  { a | IdealSupportedOn a.val f.val.val }

def betaIdealTerm (f : ExteriorSquarefreeIdeal cS) (σ : ℝ)
    (a : ↥(supportedExteriorIdeals f)) : ℝ :=
  betaIdeal f a.val.val * Real.rpow (idealNorm a.val.val) (-σ)

theorem betaIdealTerm_nonneg (f : ExteriorSquarefreeIdeal cS) (σ : ℝ) (hσ : 0 ≤ σ)
    (a : ↥(supportedExteriorIdeals f)) : 0 ≤ betaIdealTerm f σ a := by
  unfold betaIdealTerm
  apply mul_nonneg _ (Real.rpow_nonneg (by unfold idealNorm; positivity) _)
  unfold betaIdeal
  split_ifs
  · apply Finset.prod_nonneg
    intro p hp
    have hp' : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p
      (Multiset.mem_toFinset.mp hp)
    exact betaLocal_nonneg _ (idealNorm_prime_ge_two p hp') _
  · exact le_rfl

private theorem supportedIdeal_factorization_raw (f a : Ideal (𝓞 F)) (ha : a ≠ ⊥)
    (hs : IdealSupportedOn a f) :
    (∏ p ∈ idealPrimeSupport f, p ^ idealPrimeExponent p a) = a := by
  calc
    (∏ p ∈ idealPrimeSupport f, p ^ idealPrimeExponent p a) =
        ∏ p ∈ idealPrimeSupport a, p ^ idealPrimeExponent p a := by
      symm
      apply Finset.prod_subset hs
      intro p hp hpa
      have hcount : idealPrimeExponent p a = 0 :=
        Multiset.count_eq_zero.mpr (by simpa only [idealPrimeSupport, Multiset.mem_toFinset] using hpa)
      simp [hcount]
    _ = a := by
      change (∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors a).toFinset,
        p ^ (UniqueFactorizationMonoid.normalizedFactors a).count p) = _
      have h := Finset.prod_multiset_map_count (UniqueFactorizationMonoid.normalizedFactors a) id
      simp only [id_eq, Multiset.map_id'] at h
      exact h.symm.trans (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors ha))

private theorem supportedIdeal_factorization (f : ExteriorSquarefreeIdeal cS)
    (a : ↥(supportedExteriorIdeals f)) :
    (∏ p : ↥(idealPrimeSupport f.val.val), p.val ^ idealPrimeExponent p.val a.val.val) = a.val.val := by
  exact ((idealPrimeSupport f.val.val).prod_coe_sort
    (fun p => p ^ idealPrimeExponent p a.val.val)).trans
      (supportedIdeal_factorization_raw f.val.val a.val.val a.val.property.1 a.property)

private theorem betaIdealTerm_eq_prod (f : ExteriorSquarefreeIdeal cS) (σ : ℝ)
    (a : ↥(supportedExteriorIdeals f)) :
    betaIdealTerm f σ a = ∏ p : ↥(idealPrimeSupport f.val.val),
      betaLocalTerm (idealNorm p.val) σ (idealPrimeExponent p.val a.val.val) := by
  have hnorm : idealNorm a.val.val = ∏ p : ↥(idealPrimeSupport f.val.val),
      idealNorm p.val ^ idealPrimeExponent p.val a.val.val := by
    conv_lhs => rw [← supportedIdeal_factorization f a]
    simp [idealNorm, map_prod, map_pow]
  unfold betaIdealTerm betaIdeal
  rw [if_pos ⟨a.val.property.1, a.val.property.2, a.property⟩, hnorm]
  have hpow := Real.finsetProd_rpow Finset.univ
    (fun p : ↥(idealPrimeSupport f.val.val) => idealNorm p.val ^ idealPrimeExponent p.val a.val.val)
    (fun p _ => by unfold idealNorm; positivity) (-σ)
  simp only [← Real.rpow_eq_pow] at hpow
  rw [← hpow]
  have hb := (idealPrimeSupport f.val.val).prod_coe_sort
    (fun p => betaLocal (idealNorm p) (idealPrimeExponent p a.val.val))
  rw [← hb, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  unfold betaLocalTerm
  congr 1
  simp only [Real.rpow_eq_pow]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by unfold idealNorm; positivity)]
  congr 1
  ring

private theorem supportedExponent_injective (f : ExteriorSquarefreeIdeal cS) :
    Function.Injective (fun a : ↥(supportedExteriorIdeals f) =>
      fun p : ↥(idealPrimeSupport f.val.val) => idealPrimeExponent p.val a.val.val) := by
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  apply associated_iff_eq.mp
  apply (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors
    a.val.property.1 b.val.property.1).2
  apply Multiset.ext.mpr
  intro p
  by_cases hp : p ∈ idealPrimeSupport f.val.val
  · exact congrFun hab ⟨p, hp⟩
  · have ha : p ∉ idealPrimeSupport a.val.val := fun h => hp (a.property h)
    have hb : p ∉ idealPrimeSupport b.val.val := fun h => hp (b.property h)
    simp only [idealPrimeSupport, Multiset.mem_toFinset] at ha hb
    simp [Multiset.count_eq_zero.mpr ha, Multiset.count_eq_zero.mpr hb]

private theorem summable_finite_products {ι : Type*} [Fintype ι]
    (g : ι → ℕ → ℝ) (hg : ∀ i n, 0 ≤ g i n) (hs : ∀ i, Summable (g i)) :
    Summable (fun x : ι → ℕ => ∏ i, g i (x i)) := by
  classical
  apply summable_of_sum_le (fun x => Finset.prod_nonneg (fun i _ => hg i _))
  intro s
  let t : Finset (ι → ℕ) := Fintype.piFinset (fun i => s.image (fun x => x i))
  have hst : s ⊆ t := by
    intro x hx
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image_of_mem _ hx)
  calc
    (∑ x ∈ s, ∏ i, g i (x i)) ≤ ∑ x ∈ t, ∏ i, g i (x i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hst (fun x _ _ => Finset.prod_nonneg (fun i _ => hg i _))
    _ = ∏ i, ∑ n ∈ s.image (fun x => x i), g i n := by
      exact (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ i, ∑' n, g i n := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact Finset.sum_nonneg (fun n _ => hg i n)
      · intro i hi
        exact (hs i).sum_le_tsum _ (fun n _ => hg i n)

theorem betaIdealTerm_summable (f : ExteriorSquarefreeIdeal cS) (σ : ℝ) (hσ : 0 ≤ σ) :
    Summable (betaIdealTerm f σ) := by
  let g : ↥(idealPrimeSupport f.val.val) → ℕ → ℝ :=
    fun p => betaLocalTerm (idealNorm p.val) σ
  have hQ : ∀ p : ↥(idealPrimeSupport f.val.val), 2 ≤ idealNorm p.val := by
    intro p
    exact idealNorm_prime_ge_two _
      (UniqueFactorizationMonoid.prime_of_normalized_factor _ (Multiset.mem_toFinset.mp p.property))
  have hs := summable_finite_products g
    (fun p n => betaLocalTerm_nonneg _ σ (hQ p) hσ n)
    (fun p => betaLocalTerm_summable _ σ (hQ p) hσ)
  have hc := hs.comp_injective (supportedExponent_injective f)
  simpa only [Function.comp_def, g, ← betaIdealTerm_eq_prod] using hc

private theorem finite_products_hasSum {ι : Type*} [Fintype ι]
    (g : ι → ℕ → ℝ) (hg : ∀ i n, 0 ≤ g i n) (hs : ∀ i, Summable (g i)) :
    HasSum (fun x : ι → ℕ => ∏ i, g i (x i)) (∏ i, ∑' n, g i n) := by
  classical
  let t : Finset ℕ → Finset (ι → ℕ) := fun s => Fintype.piFinset (fun _ => s)
  have ht : Filter.Tendsto t Filter.atTop Filter.atTop := by
    apply Monotone.tendsto_atTop_atTop
    · intro s u hsu x hx
      exact Fintype.mem_piFinset.mpr (fun i => hsu (Fintype.mem_piFinset.mp hx i))
    · intro s
      refine ⟨s.biUnion (fun x => Finset.univ.image x), ?_⟩
      intro x hx
      apply Fintype.mem_piFinset.mpr
      intro i
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  refine hasSum_of_subseq_of_summable ?_ ht ?_
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg (fun i _ => hg i _))]
      using summable_finite_products g hg hs
  · simp only [t, Finset.sum_prod_piFinset]
    exact tendsto_finsetProd _ (fun i _ => (hs i).hasSum)

private theorem primeExponent_prod (s : Finset (Ideal (𝓞 F)))
    (e : Ideal (𝓞 F) → ℕ) (hprime : ∀ q ∈ s, Prime q) (p : Ideal (𝓞 F)) :
    idealPrimeExponent p (∏ q ∈ s, q ^ e q) = ∑ q ∈ s, if q = p then e q else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change idealPrimeExponent p (1 : Ideal (𝓞 F)) = _
    simp only [idealPrimeExponent, UniqueFactorizationMonoid.normalizedFactors_one,
      Multiset.count_zero, Finset.sum_empty]
  | @insert q s hq ih =>
    have hpq := hprime q (Finset.mem_insert_self q s)
    have hps : ∀ r ∈ s, Prime r := fun r hr => hprime r (Finset.mem_insert_of_mem hr)
    have hne : (∏ r ∈ s, r ^ e r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun r hr => pow_ne_zero _ (hps r hr).ne_zero)
    rw [Finset.prod_insert hq, Finset.sum_insert hq]
    unfold idealPrimeExponent
    rw [UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ hpq.ne_zero) hne,
      Multiset.count_add, hpq.irreducible.normalizedFactors_pow]
    simp only [normalize_eq, Multiset.count_replicate]
    exact congrArg (fun n => (if q = p then e q else 0) + n) (ih hps)

private theorem supportedExponent_surjective (f : ExteriorSquarefreeIdeal cS) :
    Function.Surjective (fun a : ↥(supportedExteriorIdeals f) =>
      fun p : ↥(idealPrimeSupport f.val.val) => idealPrimeExponent p.val a.val.val) := by
  classical
  intro x
  let s := idealPrimeSupport f.val.val
  let e : Ideal (𝓞 F) → ℕ := fun p => if hp : p ∈ s then x ⟨p, hp⟩ else 0
  let a : Ideal (𝓞 F) := ∏ p ∈ s, p ^ e p
  have hp : ∀ p ∈ s, Prime p := fun p h =>
    UniqueFactorizationMonoid.prime_of_normalized_factor p (Multiset.mem_toFinset.mp h)
  have ha : a ≠ ⊥ := Finset.prod_ne_zero_iff.mpr (fun p h => pow_ne_zero _ (hp p h).ne_zero)
  have hex : a ⊔ cS = ⊤ := by
    apply Ideal.prod_sup_eq_top
    intro p h
    apply Ideal.pow_sup_eq_top
    apply top_unique
    calc
      ⊤ = f.val.val ⊔ cS := f.val.property.2.symm
      _ ≤ p ⊔ cS := sup_le_sup_right
        (Ideal.dvd_iff_le.mp (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
          (Multiset.mem_toFinset.mp h))) _
  have hv : ∀ p, idealPrimeExponent p a = if p ∈ s then e p else 0 := by
    intro p
    rw [primeExponent_prod s e hp p]
    simp
  have hsup : IdealSupportedOn a f.val.val := by
    intro p h
    by_contra hn
    have hz : idealPrimeExponent p a = 0 := by rw [hv]; simp [s, hn]
    exact (Multiset.count_ne_zero.mpr (Multiset.mem_toFinset.mp h)) hz
  refine ⟨⟨⟨a, ha, hex⟩, hsup⟩, ?_⟩
  funext p
  change idealPrimeExponent p.val a = x p
  rw [hv]
  simp [e, p.property]

theorem betaIdealTerm_tsum (f : ExteriorSquarefreeIdeal cS) (σ : ℝ) (hσ : 0 ≤ σ) :
    ∑' a : ↥(supportedExteriorIdeals f), betaIdealTerm f σ a = eulerIdeal f σ := by
  classical
  let g : ↥(idealPrimeSupport f.val.val) → ℕ → ℝ :=
    fun p => betaLocalTerm (idealNorm p.val) σ
  have hQ : ∀ p : ↥(idealPrimeSupport f.val.val), 2 ≤ idealNorm p.val := by
    intro p
    exact idealNorm_prime_ge_two _
      (UniqueFactorizationMonoid.prime_of_normalized_factor _ (Multiset.mem_toFinset.mp p.property))
  let e : ↥(supportedExteriorIdeals f) ≃ (↥(idealPrimeSupport f.val.val) → ℕ) :=
    Equiv.ofBijective (fun a p => idealPrimeExponent p.val a.val.val)
      ⟨supportedExponent_injective f, supportedExponent_surjective f⟩
  have hs := finite_products_hasSum g
    (fun p n => betaLocalTerm_nonneg _ σ (hQ p) hσ n)
    (fun p => betaLocalTerm_summable _ σ (hQ p) hσ)
  have ht := e.hasSum_iff.mpr hs
  have hb : HasSum (betaIdealTerm f σ) (∏ p : ↥(idealPrimeSupport f.val.val),
      ∑' n, betaLocalTerm (idealNorm p.val) σ n) := by
    convert ht using 1
    funext a
    exact betaIdealTerm_eq_prod f σ a
  rw [hb.tsum_eq]
  unfold eulerIdeal
  rw [← (idealPrimeSupport f.val.val).prod_coe_sort (fun p => eulerLocal (idealNorm p) σ)]
  apply Finset.prod_congr rfl
  intro p hp
  exact betaLocalTerm_tsum _ σ (hQ p) hσ

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.ActivePrimeSubpowerMass
section







namespace DedekindZetaZeroFree
noncomputable section
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
open UniqueFactorizationMonoid

private theorem support_prod (s : Finset (Ideal (𝓞 F)))
    (hs : ∀ p ∈ s, Prime p) : idealPrimeSupport (∏ p ∈ s, p) = s := by
  unfold idealPrimeSupport
  have H : normalizedFactors s.val.prod = s.val :=
    normalizedFactors_prod_of_prime (by simpa using hs)
  simpa using congrArg Multiset.toFinset H

private theorem prod_ne_bot (s : Finset (Ideal (𝓞 F)))
    (hs : ∀ p ∈ s, Prime p) : (∏ p ∈ s, p) ≠ ⊥ := by
  exact Finset.prod_ne_zero_iff.mpr (fun p hp => (hs p hp).ne_zero)

private theorem prime_of_support (h : Ideal (𝓞 F)) {p : Ideal (𝓞 F)}
    (hp : p ∈ idealPrimeSupport h) : Prime p :=
  prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)

def activeSquarefreeDivisors (h : Ideal (𝓞 F)) : Finset (Ideal (𝓞 F)) :=
  (idealPrimeSupport h).powerset.image (fun s => ∏ p ∈ s, p)

theorem mem_activeSquarefreeDivisors_iff (h : Ideal (𝓞 F)) (hh : h ≠ ⊥)
    (f : Ideal (𝓞 F)) :
    f ∈ activeSquarefreeDivisors h ↔
      f ≠ ⊥ ∧ Squarefree f ∧ f ∣ idealRadical h := by
  have hp : ∀ p ∈ idealPrimeSupport h, Prime p := fun p hp => prime_of_support h hp
  have hr := (idealRadical_squarefree_nonzero h hh).2
  have hrad : normalizedFactors (idealRadical h) = (idealPrimeSupport h).val :=
    by simpa only [idealRadical, Finset.prod_eq_multiset_prod, Multiset.map_id'] using
      (normalizedFactors_prod_of_prime (m := (idealPrimeSupport h).val)
        (fun p hp' => hp p hp'))
  constructor
  · intro hf
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hf
    have hs' := Finset.mem_powerset.mp hs
    have hp' : ∀ p ∈ s, Prime p := fun p hps => hp p (hs' hps)
    have hn := prod_ne_bot s hp'
    refine ⟨hn, ?_, ?_⟩
    · apply (squarefree_iff_nodup_normalizedFactors hn).mpr
      have H : normalizedFactors s.val.prod = s.val :=
        normalizedFactors_prod_of_prime (by simpa using hp')
      simpa only [Finset.prod_eq_multiset_prod, Multiset.map_id', H] using s.nodup
    · apply (dvd_iff_normalizedFactors_le_normalizedFactors hn hr).mpr
      rw [hrad]
      have H : normalizedFactors s.val.prod = s.val :=
        normalizedFactors_prod_of_prime (by simpa using hp')
      simpa only [Finset.prod_eq_multiset_prod, Multiset.map_id', H] using
        (Finset.val_le_iff.mpr hs')
  · rintro ⟨hf, hsf, hdiv⟩
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hf hr).mp hdiv
    have hsub : idealPrimeSupport f ⊆ idealPrimeSupport h := by
      intro p hp
      have := Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hp)
      simpa [hrad] using this
    apply Finset.mem_image.mpr
    refine ⟨idealPrimeSupport f, Finset.mem_powerset.mpr hsub, ?_⟩
    have hn := (squarefree_iff_nodup_normalizedFactors hf).mp hsf
    have H : (normalizedFactors f).prod = f :=
      by simpa only [associated_eq_eq] using (prod_normalizedFactors hf)
    simpa only [idealPrimeSupport, Finset.prod_eq_multiset_prod, Multiset.map_id',
      Multiset.toFinset_val, hn.dedup] using H

def activeEulerFactor (f : Ideal (𝓞 F)) (σ : ℝ) : ℝ :=
  ∏ p ∈ idealPrimeSupport f, eulerLocal (idealNorm p) σ

def activeEulerSum (h : Ideal (𝓞 F)) (σ : ℝ) : ℝ :=
  ∑ f ∈ activeSquarefreeDivisors h, activeEulerFactor f σ

theorem activeEulerFactor_eq_eulerIdeal {cS : Ideal (𝓞 F)}
    (f : ExteriorSquarefreeIdeal cS) (σ : ℝ) :
    activeEulerFactor f.val.val σ = eulerIdeal f σ := by
  rfl

theorem activeEulerSum_eq_prod (h : Ideal (𝓞 F)) (hh : h ≠ ⊥) (σ : ℝ) :
    activeEulerSum h σ =
      ∏ p ∈ idealPrimeSupport h, (1 + eulerLocal (idealNorm p) σ) := by
  unfold activeEulerSum activeSquarefreeDivisors
  rw [Finset.sum_image]
  · rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro s hs
    unfold activeEulerFactor
    rw [support_prod s (fun p hp => prime_of_support h (Finset.mem_powerset.mp hs hp))]
  · intro s hs t ht hst
    have Hs := support_prod s (fun p hp => prime_of_support h (Finset.mem_powerset.mp hs hp))
    have Ht := support_prod t (fun p hp => prime_of_support h (Finset.mem_powerset.mp ht hp))
    exact Hs.symm.trans ((congrArg idealPrimeSupport hst).trans Ht)

theorem activeEulerFactor_nonneg (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (σ : ℝ) (hσ : 0 ≤ σ) :
    0 ≤ activeEulerFactor f σ := by
  apply Finset.prod_nonneg
  intro p hp
  exact le_trans zero_le_one
    (eulerLocal_bounds _ σ (idealNorm_prime_ge_two p (prime_of_support f hp)) hσ).1

theorem activeEulerSum_subset_le (h : Ideal (𝓞 F)) (hh : h ≠ ⊥)
    (σ : ℝ) (hσ : 0 ≤ σ) (t : Finset (Ideal (𝓞 F)))
    (ht : t ⊆ activeSquarefreeDivisors h) :
    (∑ f ∈ t, activeEulerFactor f σ) ≤ activeEulerSum h σ := by
  apply Finset.sum_le_sum_of_subset_of_nonneg ht
  intro f hf _
  exact activeEulerFactor_nonneg f ((mem_activeSquarefreeDivisors_iff h hh f).mp hf).1 σ hσ

private theorem support_norm_prod_le (h : Ideal (𝓞 F)) (hh : h ≠ ⊥) :
    (∏ p ∈ idealPrimeSupport h, idealNorm p) ≤ idealNorm h := by
  have hd : idealRadical h ∣ h := by
    have H := Multiset.prod_dvd_prod_of_le (Multiset.dedup_le (normalizedFactors h))
    have Heq : (normalizedFactors h).prod = h := by
      simpa only [associated_eq_eq] using prod_normalizedFactors hh
    simpa only [idealRadical, idealPrimeSupport, Finset.prod_eq_multiset_prod,
      Multiset.map_id', Multiset.toFinset_val, Heq] using H
  have hnorm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hd)
  have hpos : 0 < Ideal.absNorm h :=
    Nat.pos_of_ne_zero (fun hz => hh (Ideal.absNorm_eq_zero_iff.mp hz))
  have H : idealNorm (idealRadical h) ≤ idealNorm h := by
    unfold idealNorm
    exact_mod_cast Nat.le_of_dvd hpos hnorm
  simpa only [idealNorm, idealRadical, map_prod, Nat.cast_prod] using H

theorem active_subpower (b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (h : Ideal (𝓞 F)), h ≠ ⊥ →
        ∀ (σ : ℝ), 0 ≤ σ →
          activeEulerSum h σ ≤ K * Real.rpow (idealNorm h) b ∧
          ∀ t : Finset (Ideal (𝓞 F)), t ⊆ activeSquarefreeDivisors h →
            (∑ f ∈ t, activeEulerFactor f σ) ≤ K * Real.rpow (idealNorm h) b := by
  let C : ℝ := 4 + Real.sqrt 2
  have hC : 1 ≤ C := by dsimp [C]; have := Real.sqrt_nonneg 2; linarith
  let X : ℝ := Real.rpow C b⁻¹
  have hefin : (Subtype.val '' normBoundedIdeals F X).Finite :=
    (normBoundedIdeals_finite F X).image Subtype.val
  let e : Finset (Ideal (𝓞 F)) := hefin.toFinset
  refine ⟨C ^ e.card, pow_pos (lt_of_lt_of_le zero_lt_one hC) _, ?_⟩
  intro h hh σ hσ
  have hp : ∀ p ∈ idealPrimeSupport h, Prime p := fun p hp => prime_of_support h hp
  have hn : ∀ p ∈ idealPrimeSupport h, 1 ≤ idealNorm p :=
    fun p hps => le_trans (by norm_num) (idealNorm_prime_ge_two p (hp p hps))
  have hpow : ∀ p ∈ idealPrimeSupport h, 1 ≤ Real.rpow (idealNorm p) b :=
    fun p hps => Real.one_le_rpow (hn p hps) hb.le
  have hlocal : ∀ p ∈ idealPrimeSupport h,
      1 + eulerLocal (idealNorm p) σ ≤
        (if p ∈ e then C else 1) * Real.rpow (idealNorm p) b := by
    intro p hps
    have hbound : 1 + eulerLocal (idealNorm p) σ ≤ C := by
      have H := (eulerLocal_bounds _ σ (idealNorm_prime_ge_two p (hp p hps)) hσ).2
      dsimp [C]; linarith
    split_ifs with hpe
    · exact hbound.trans (le_mul_of_one_le_right (le_trans zero_le_one hC) (hpow p hps))
    · have hX : X ≤ idealNorm p := by
        by_contra H
        have hmem : p ∈ e := by
          apply hefin.mem_toFinset.mpr
          refine ⟨⟨p, (hp p hps).ne_zero⟩, ?_, rfl⟩
          exact le_of_lt (lt_of_not_ge H)
        exact hpe hmem
      have HC : Real.rpow X b = C := Real.rpow_inv_rpow (le_trans zero_le_one hC) hb.ne'
      have hx0 : 0 ≤ X := Real.rpow_nonneg (le_trans zero_le_one hC) _
      have H := Real.rpow_le_rpow hx0 hX hb.le
      change Real.rpow X b ≤ Real.rpow (idealNorm p) b at H
      rw [HC] at H
      simpa only [one_mul] using hbound.trans H
  have hconst : (∏ p ∈ idealPrimeSupport h, (if p ∈ e then C else 1)) ≤ C ^ e.card := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    apply pow_le_pow_right₀ hC
    apply Finset.card_le_card
    intro p hps
    exact (Finset.mem_filter.mp hps).2
  have hprod : activeEulerSum h σ ≤ C ^ e.card * Real.rpow (idealNorm h) b := by
    rw [activeEulerSum_eq_prod h hh σ]
    calc
      _ ≤ ∏ p ∈ idealPrimeSupport h,
          (if p ∈ e then C else 1) * Real.rpow (idealNorm p) b := by
        apply Finset.prod_le_prod₀ _ hlocal
        intro p hps
        have H := (eulerLocal_bounds _ σ (idealNorm_prime_ge_two p (hp p hps)) hσ).1
        linarith
      _ = (∏ p ∈ idealPrimeSupport h, (if p ∈ e then C else 1)) *
          Real.rpow (∏ p ∈ idealPrimeSupport h, idealNorm p) b := by
        rw [Finset.prod_mul_distrib]
        congr 1
        exact Real.finsetProd_rpow (idealPrimeSupport h) idealNorm
          (fun p hps => le_trans zero_le_one (hn p hps)) b
      _ ≤ C ^ e.card * Real.rpow (idealNorm h) b := by
        apply mul_le_mul hconst
          (Real.rpow_le_rpow (Finset.prod_nonneg (fun p hps => le_trans zero_le_one (hn p hps)))
            (support_norm_prod_le h hh) hb.le)
        · exact Real.rpow_nonneg (Finset.prod_nonneg
            (fun p hps => le_trans zero_le_one (hn p hps))) _
        · exact pow_nonneg (le_trans zero_le_one hC) _
  refine ⟨hprod, ?_⟩
  intro t ht
  exact (activeEulerSum_subset_le h hh σ hσ t ht).trans hprod

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.PositiveRowMajorants
section







namespace DedekindZetaZeroFree
noncomputable section
open scoped NumberField Classical

set_option maxHeartbeats 800000

variable {F : Type} [Field F] [NumberField F]

def exteriorNormZeta (cS : Ideal (𝓞 F)) (t : ℝ) : ℝ :=
  ∑' I : ExteriorIdeal cS, (idealNorm I.val).rpow (-t)

def PositiveRowIndex {cS : Ideal (𝓞 F)} (f : ExteriorSquarefreeIdeal cS) :=
  {a : ExteriorIdeal cS // IdealSupportedOn a.val f.val.val} ×
    ExteriorSquarefreeIdeal cS × ExteriorIdeal cS

def positiveRowWeight {cS : Ideal (𝓞 F)} (f : ExteriorSquarefreeIdeal cS)
    (σ : ℝ) (x : PositiveRowIndex f) : ℝ :=
  betaIdeal f x.1.val.val * (rowNorm x.1.val x.2.1.val x.2.2).rpow (-σ) /
    (Real.sqrt (idealNorm x.2.1.val.val) * idealNorm x.2.2.val)

private theorem exterior_norm_summable (cS : Ideal (𝓞 F)) (t : ℝ) (ht : 1 < t) :
    Summable (fun I : ExteriorIdeal cS => (idealNorm I.val).rpow (-t)) := by
  let e : ExteriorIdeal cS → NonzeroIdeal F := fun I => ⟨I.val, I.property.1⟩
  have he : Function.Injective e := by
    intro I J h
    apply Subtype.ext
    exact congrArg (fun I : NonzeroIdeal F => I.val) h
  have H := (ideal_norm_rpow_summable F t ht).comp_injective he
  exact H

private theorem real_weight_factor (a c n b σ : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hn : 0 < n) :
    b * (a * c * n ^ 3).rpow (-σ) / (Real.sqrt c * n) =
      (b * a.rpow (-σ)) * (c.rpow (-(σ + 1 / 2)) * n.rpow (-(3 * σ + 1))) := by
  change b * (a * c * n ^ (3 : ℕ)) ^ (-σ) / (Real.sqrt c * n) =
    (b * a ^ (-σ)) * (c ^ (-(σ + 1 / 2)) * n ^ (-(3 * σ + 1)))
  have ec : -(σ + 1 / 2) = -σ - 1 / 2 := by ring
  have en : -(3 * σ + 1) = 3 * (-σ) - 1 := by ring
  rw [Real.mul_rpow (mul_nonneg ha.le hc.le) (pow_nonneg hn.le _),
    Real.mul_rpow ha.le hc.le, ← Real.rpow_natCast_mul hn.le,
    ec, en, Real.rpow_sub hc, Real.rpow_sub hn,
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  norm_num
  ring

private theorem positiveRowWeight_factor {cS : Ideal (𝓞 F)}
    (f : ExteriorSquarefreeIdeal cS) (σ : ℝ) (x : PositiveRowIndex f) :
    positiveRowWeight f σ x = betaIdealTerm f σ x.1 *
      ((idealNorm x.2.1.val.val).rpow (-(σ + 1 / 2)) *
       (idealNorm x.2.2.val).rpow (-(3 * σ + 1))) := by
  have ha : 0 < idealNorm x.1.val.val := lt_of_lt_of_le zero_lt_one
    (idealNorm_ge_one _ x.1.val.property.1)
  have hc : 0 < idealNorm x.2.1.val.val := lt_of_lt_of_le zero_lt_one
    (idealNorm_ge_one _ x.2.1.val.property.1)
  have hn : 0 < idealNorm x.2.2.val := lt_of_lt_of_le zero_lt_one
    (idealNorm_ge_one _ x.2.2.property.1)
  exact real_weight_factor _ _ _ _ σ ha hc hn

theorem positiveRowWeight_summable_le {cS : Ideal (𝓞 F)}
    (f : ExteriorSquarefreeIdeal cS) (σ : ℝ) (hσ : 1 / 2 < σ) :
    Summable (positiveRowWeight f σ) ∧
      (∑' x : PositiveRowIndex f, positiveRowWeight f σ x) ≤
        eulerIdeal f σ * exteriorNormZeta cS (σ + 1 / 2) *
          exteriorNormZeta cS (3 * σ + 1) := by
  have hs : 0 ≤ σ := by linarith
  let C : ExteriorIdeal cS → ℝ := fun c => (idealNorm c.val).rpow (-(σ + 1 / 2))
  let N : ExteriorIdeal cS → ℝ := fun n => (idealNorm n.val).rpow (-(3 * σ + 1))
  have hC : Summable C := exterior_norm_summable cS _ (by linarith)
  have hN : Summable N := exterior_norm_summable cS _ (by linarith)
  have hCs : Summable (fun c : ExteriorSquarefreeIdeal cS => C c.val) :=
    hC.subtype (fun c => Squarefree c.val)
  have hCN : Summable (fun p : ExteriorSquarefreeIdeal cS × ExteriorIdeal cS =>
      C p.1.val * N p.2) := summable_mul_of_summable_norm hCs.norm hN.norm
  have hA := betaIdealTerm_summable f σ hs
  have hprod : Summable (fun x : PositiveRowIndex f =>
      betaIdealTerm f σ x.1 * (C x.2.1.val * N x.2.2)) :=
    summable_mul_of_summable_norm hA.norm hCN.norm
  have hW : Summable (positiveRowWeight f σ) :=
    hprod.congr (fun x => (positiveRowWeight_factor f σ x).symm)
  refine ⟨hW, ?_⟩
  have hcol : (∑' c : ExteriorSquarefreeIdeal cS, C c.val) ≤ exteriorNormZeta cS (σ + 1 / 2) := by
    exact Summable.tsum_subtype_le C {c | Squarefree c.val}
      (fun c => Real.rpow_nonneg (le_trans zero_le_one (idealNorm_ge_one _ c.property.1)) _)
      hC
  have heuler : 0 ≤ eulerIdeal f σ := by
    rw [← betaIdealTerm_tsum f σ hs]
    exact tsum_nonneg (betaIdealTerm_nonneg f σ hs)
  have hn : 0 ≤ exteriorNormZeta cS (3 * σ + 1) :=
    tsum_nonneg (fun n => Real.rpow_nonneg
      (le_trans zero_le_one (idealNorm_ge_one _ n.property.1)) _)
  have heq : (∑' x : PositiveRowIndex f, positiveRowWeight f σ x) =
      eulerIdeal f σ * (∑' c : ExteriorSquarefreeIdeal cS, C c.val) *
        exteriorNormZeta cS (3 * σ + 1) := by
    calc
      _ = ∑' x : PositiveRowIndex f, betaIdealTerm f σ x.1 * (C x.2.1.val * N x.2.2) :=
        tsum_congr (positiveRowWeight_factor f σ)
      _ = (∑' a, betaIdealTerm f σ a) *
          (∑' p : ExteriorSquarefreeIdeal cS × ExteriorIdeal cS, C p.1.val * N p.2) :=
        (hA.tsum_mul_tsum hCN hprod).symm
      _ = eulerIdeal f σ *
          ((∑' c : ExteriorSquarefreeIdeal cS, C c.val) * ∑' n, N n) := by
        rw [betaIdealTerm_tsum f σ hs, ← hCs.tsum_mul_tsum hN hCN]
      _ = _ := (mul_assoc _ _ _).symm
  rw [heq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcol heuler) hn

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.PowerfulSquarefreeTailBounds
section










namespace DedekindZetaZeroFree.RMTailCutoff
noncomputable section
open scoped NumberField BigOperators Classical
open ThetaBranch ThetaPhaseSeparation RMSeparatedExpansion

variable {F : Type} [Field F] [NumberField F]

def length (Z P D : ℝ) : ℝ := 8 * D ^ 2 * P / Z

def threshold (Z P D θ : ℝ) : ℝ := Z ^ θ * length Z P D

def gain (Z P D θ : ℝ) : ℝ := max (Z ^ θ) (length Z P D)⁻¹

def frozenNorm (A : SArithmeticData F) (T : Frozen A)
    (c : ExteriorSquarefreeIdeal A.cS) : ℝ :=
  rowNorm T.a c.val T.n

def retained (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ)
    (h d : A.Exterior) (Z P D θ : ℝ) : ℂ :=
  ∑' i : Index A h,
    if frozenNorm A i.1.val i.2 ≤ threshold Z P D θ then
      summand A G U σ ψ L H i.1.val d i.2 Z else 0

def tail (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ)
    (h d : A.Exterior) (Z P D θ : ℝ) : ℂ :=
  ∑' i : Index A h,
    if threshold Z P D θ < frozenNorm A i.1.val i.2 then
      summand A G U σ ψ L H i.1.val d i.2 Z else 0

def rowDyad (A : SArithmeticData F) (h : A.Exterior) (D : ℝ) :
    Set (ExteriorSquarefreeIdeal A.cS) :=
  {d | D ≤ A.exteriorNorm d.val ∧ A.exteriorNorm d.val < 2 * D ∧
    d.val.val ⊔ h.val = ⊤}

theorem frozenNorm_ge_one (A : SArithmeticData F) (T : Frozen A)
    (c : ExteriorSquarefreeIdeal A.cS) : 1 ≤ frozenNorm A T c := by
  have ha := idealNorm_ge_one T.a.val T.a.property.1
  have hc := idealNorm_ge_one c.val.val c.val.property.1
  have hn := idealNorm_ge_one T.n.val T.n.property.1
  unfold frozenNorm rowNorm
  calc
    (1 : ℝ) = 1 * 1 * 1 ^ 3 := by norm_num
    _ ≤ idealNorm T.a.val * idealNorm c.val.val * idealNorm T.n.val ^ 3 := by gcongr

private theorem profileArgument_cutoff (A : SArithmeticData F) (T : Frozen A)
    (c : ExteriorSquarefreeIdeal A.cS) (h : A.Exterior) (d : ExteriorSquarefreeIdeal A.cS)
    (Z P D θ : ℝ) (hZ : 2 ≤ Z) (hP : 1 ≤ P) (hD : 1 ≤ D)
    (hT : T.h = h) (hh : h ∈ exteriorPowerfulDyad A.cS P)
    (hd : d ∈ rowDyad A h D) (hcut : threshold Z P D θ < frozenNorm A T c) :
    0 < profileArgument A T d.val c.val Z ∧
      (profileArgument A T d.val c.val Z)⁻¹ ≤ length Z P D / frozenNorm A T c ∧
      gain Z P D θ ≤ profileArgument A T d.val c.val Z := by
  have hZ0 : 0 < Z := by linarith
  have hn := idealNorm_ge_one T.f.val T.f.property.1
  have hdn := idealNorm_ge_one d.val.val d.val.property.1
  have hQ := frozenNorm_ge_one A T c
  have hQ0 : 0 < frozenNorm A T c := by linarith
  have hf : A.exteriorNorm T.f ^ 2 ≤ A.exteriorNorm h := by
    have := (squarefree_radical_divisor_pow_two_le_powerful T.h.val T.h.property.1
      T.powerful T.f.val T.f_squarefree T.f_divides_radical).2
    simpa only [hT] using this
  have hfp : A.exteriorNorm T.f ^ 2 < 2 * P := hf.trans_lt hh.2.2
  have hdD : A.exteriorNorm d.val < 2 * D := hd.2.1
  have hnum : A.exteriorNorm d.val ^ 2 * A.exteriorNorm T.f ^ 2 ≤ 8 * D ^ 2 * P := by
    have hd2 : A.exteriorNorm d.val ^ 2 ≤ (2 * D) ^ 2 := by
      gcongr
    have := mul_le_mul hd2 hfp.le (sq_nonneg _) (sq_nonneg _)
    nlinarith
  let t := (A.exteriorNorm d.val ^ 2 * A.exteriorNorm T.f ^ 2) / Z
  have ht : 0 < t := by dsimp [t]; positivity
  have htL : t ≤ length Z P D := by
    exact div_le_div_of_nonneg_right hnum hZ0.le
  have hx : profileArgument A T d.val c.val Z = frozenNorm A T c / t := by
    dsimp [profileArgument, frozenNorm, rowNorm, t]
    field_simp
  have hl : 0 < length Z P D := ht.trans_le htL
  rw [hx]
  refine ⟨div_pos hQ0 ht, ?_, ?_⟩
  · rw [inv_div]
    exact div_le_div_of_nonneg_right htL hQ0.le
  · apply max_le
    · apply (le_div_iff₀ ht).mpr
      have hzθ := Real.rpow_pos_of_pos hZ0 θ
      exact (mul_le_mul_of_nonneg_left htL hzθ.le).trans hcut.le
    · apply (le_div_iff₀ ht).mpr
      have hi : (length Z P D)⁻¹ * t ≤ 1 := by
        calc
          _ ≤ (length Z P D)⁻¹ * length Z P D :=
            mul_le_mul_of_nonneg_left htL (inv_nonneg.mpr hl.le)
          _ = 1 := inv_mul_cancel₀ hl.ne'
      exact hi.trans hQ

private theorem profileFamily_decay (A : SArithmeticData F)
    (H : A.UnitQuotient → A.V → ℝ → ℂ) (hH : FiniteProfileFamily A H)
    (B : ℝ) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ u v x, 0 < x → ‖H u v x‖ ≤ K * x ^ (-B) := by
  obtain ⟨I, P, hP, _, hbound⟩ := hH
  obtain ⟨K, hK, hk⟩ := hbound B hB
  refine ⟨K, hK, ?_⟩
  intro u v x hx
  obtain ⟨i, hi⟩ := hP u v
  rw [hi]
  have hh := hk i 0 (by norm_num) x hx
  simp only [iteratedDeriv_zero, logProfile, Real.exp_log hx] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le)

private theorem profile_tail_decay (A : SArithmeticData F) (T : Frozen A)
    (c : ExteriorSquarefreeIdeal A.cS) (h : A.Exterior) (d : ExteriorSquarefreeIdeal A.cS)
    (Z P D θ B : ℝ) (hZ : 2 ≤ Z) (hP : 1 ≤ P) (hD : 1 ≤ D) (hB : 1 < B)
    (hT : T.h = h) (hh : h ∈ exteriorPowerfulDyad A.cS P)
    (hd : d ∈ rowDyad A h D) (hcut : threshold Z P D θ < frozenNorm A T c) :
    (profileArgument A T d.val c.val Z) ^ (-B) ≤
      (length Z P D / frozenNorm A T c) * gain Z P D θ ^ (-(B - 1)) := by
  obtain ⟨hx, hi, hj⟩ := profileArgument_cutoff A T c h d Z P D θ hZ hP hD hT hh hd hcut
  have hZ0 : 0 < Z := by linarith
  have hg : 0 < gain Z P D θ :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hZ0 θ) (le_max_left _ _)
  have he : -B = -1 + -(B - 1) := by ring
  rw [he, Real.rpow_add hx, Real.rpow_neg_one]
  apply mul_le_mul hi (Real.rpow_le_rpow_of_nonpos hg hj (by linarith))
    (Real.rpow_nonneg hx.le _) _
  have hl : 0 < length Z P D := by unfold length; positivity
  exact div_nonneg hl.le (zero_le_one.trans (frozenNorm_ge_one A T c))

private theorem mulChar_norm_le_one {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (x : k) : ‖χ x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx, MulChar.map_zero]
  · let u := (isUnit_iff_ne_zero.mpr hx).unit
    have hn := Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)
    have hn' : ‖χ x‖ = 1 := by
      simpa [MulChar.coe_equivToUnitHom, u] using hn
    exact hn'.le

private theorem summand_norm_le (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : Fˣ →* ℂ) (hL : ∀ x : Fˣ, ‖L x‖ = 1)
    (H : A.V → ℝ → ℂ) (T : Frozen A) (d : A.Exterior)
    (c : ExteriorSquarefreeIdeal A.cS) (Z : ℝ) :
    ‖summand A G U σ ψ L H T d c Z‖ ≤
      betaIdeal (activeSupport A T) T.a.val /
        (Real.sqrt (A.exteriorNorm c.val) * A.exteriorNorm T.n) *
        ‖H (termClass A G U T d c.val) (profileArgument A T d c.val Z)‖ := by
  obtain ⟨hw, hr, hl⟩ := factors_norm_le_betaIdeal A G U σ ψ hψ L hL T d c.val
  have hb : 0 ≤ betaIdeal (activeSupport A T) T.a.val := (norm_nonneg _).trans hw
  have hc : 0 ≤ A.exteriorNorm c.val :=
    zero_le_one.trans (idealNorm_ge_one c.val.val c.val.property.1)
  have hn : 0 ≤ A.exteriorNorm T.n :=
    zero_le_one.trans (idealNorm_ge_one T.n.val T.n.property.1)
  have hs : ‖idealSymbol A σ d (G.generator c.val)‖ ≤ 1 := by
    unfold idealSymbol
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun p _ => mulChar_norm_le_one (residueCharacter A σ (supportPrime A d p)) _)
  unfold summand
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [separatedCoefficient_support]
  split_ifs
  · simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc, abs_of_nonneg hn, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply div_le_div_of_nonneg_right _ (mul_nonneg (Real.sqrt_nonneg _) hn)
    calc
      _ ≤ betaIdeal (activeSupport A T) T.a.val * 1 * 1 * 1 ^ 3 := by gcongr
      _ = _ := by ring
  · simp only [norm_zero]
    positivity

private theorem tail_summand_majorant (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : Fˣ →* ℂ) (hL : ∀ x : Fˣ, ‖L x‖ = 1)
    (H : A.V → ℝ → ℂ) (K B : ℝ) (hK : 0 < K) (hB : 1 < B)
    (hH : ∀ v x, 0 < x → ‖H v x‖ ≤ K * x ^ (-B))
    (h : A.Exterior) (d : ExteriorSquarefreeIdeal A.cS) (Z P D θ : ℝ)
    (hZ : 2 ≤ Z) (hP : 1 ≤ P) (hD : 1 ≤ D)
    (hh : h ∈ exteriorPowerfulDyad A.cS P) (hd : d ∈ rowDyad A h D)
    (i : Index A h) :
    ‖(if threshold Z P D θ < frozenNorm A i.1.val i.2 then
        summand A G U σ ψ L H i.1.val d.val i.2 Z else 0)‖ ≤
      (K * length Z P D * gain Z P D θ ^ (-(B - 1))) *
        positiveRowWeight (activeSupport A i.1.val) 1
          (⟨i.1.val.a, i.1.val.a_supported⟩, i.2, i.1.val.n) := by
  have hn := summand_norm_le A G U σ ψ hψ L hL H i.1.val d.val i.2 Z
  have hb : 0 ≤ betaIdeal (activeSupport A i.1.val) i.1.val.a.val := by
    have hw := (factors_norm_le_betaIdeal A G U σ ψ hψ L hL i.1.val d.val i.2.val).1
    exact (norm_nonneg _).trans hw
  have hQ := frozenNorm_ge_one A i.1.val i.2
  have hQ0 : 0 < frozenNorm A i.1.val i.2 := by linarith
  have hc := idealNorm_ge_one i.2.val.val i.2.val.property.1
  have hn' := idealNorm_ge_one i.1.val.n.val i.1.val.n.property.1
  have hl : 0 < length Z P D := by unfold length; positivity
  have hZ0 : 0 < Z := by linarith
  have hg : 0 < gain Z P D θ :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hZ0 θ) (le_max_left _ _)
  split_ifs with hi
  · have hx := (profileArgument_cutoff A i.1.val i.2 h d Z P D θ hZ hP hD
      i.1.property hh hd hi).1
    have hp := hH (termClass A G U i.1.val d.val i.2.val) _ hx
    have hdcy := profile_tail_decay A i.1.val i.2 h d Z P D θ B hZ hP hD hB
      i.1.property hh hd hi
    calc
      _ ≤ betaIdeal (activeSupport A i.1.val) i.1.val.a.val /
          (Real.sqrt (A.exteriorNorm i.2.val) * A.exteriorNorm i.1.val.n) *
          (K * (length Z P D / frozenNorm A i.1.val i.2) *
            gain Z P D θ ^ (-(B - 1))) := by
        apply hn.trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hp.trans (by calc
          _ ≤ K * ((length Z P D / frozenNorm A i.1.val i.2) *
              gain Z P D θ ^ (-(B - 1))) := mul_le_mul_of_nonneg_left hdcy hK.le
          _ = _ := by ring)
      _ = _ := by
        unfold positiveRowWeight frozenNorm
        dsimp only [Prod.fst, Prod.snd, Subtype.coe_mk]
        change _ = (K * length Z P D * gain Z P D θ ^ (-(B - 1))) *
          (betaIdeal (activeSupport A i.1.val) i.1.val.a.val *
            (rowNorm i.1.val.a i.2.val i.1.val.n) ^ (-1 : ℝ) /
              (Real.sqrt (A.exteriorNorm i.2.val) * A.exteriorNorm i.1.val.n))
        rw [Real.rpow_neg_one]
        change _ = (K * length Z P D * gain Z P D θ ^ (-(B - 1))) *
          (betaIdeal (activeSupport A i.1.val) i.1.val.a.val *
            (rowNorm i.1.val.a i.2.val i.1.val.n)⁻¹ /
              (Real.sqrt (A.exteriorNorm i.2.val) * A.exteriorNorm i.1.val.n))
        ring
  · simp only [norm_zero]
    change 0 ≤ (K * length Z P D * gain Z P D θ ^ (-(B - 1))) *
      (betaIdeal (activeSupport A i.1.val) i.1.val.a.val *
        (rowNorm i.1.val.a i.2.val i.1.val.n) ^ (-1 : ℝ) /
          (Real.sqrt (A.exteriorNorm i.2.val) * A.exteriorNorm i.1.val.n))
    have hrow : 0 < rowNorm i.1.val.a i.2.val i.1.val.n := hQ0
    have hden : 0 ≤ A.exteriorNorm i.1.val.n := zero_le_one.trans hn'
    exact mul_nonneg (mul_nonneg (mul_nonneg hK.le hl.le) (Real.rpow_nonneg hg.le _))
      (div_nonneg (mul_nonneg hb (Real.rpow_nonneg hrow.le _))
        (mul_nonneg (Real.sqrt_nonneg _) hden))

theorem numerical_tail_from_joint_majorant (A : SArithmeticData F)
    (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : A.UnitQuotient → Fˣ →* ℂ)
    (hL : ∀ u : A.UnitQuotient, ∀ x : Fˣ, ‖L u x‖ = 1)
    (H : A.UnitQuotient → A.V → ℝ → ℂ)
    (hH : FiniteProfileFamily A H)
    (B b : ℝ) (hB : 1 < B) (Kj : ℝ) (hKj : 0 < Kj)
    (hmajor : ∀ h : A.Exterior, Powerful h.val →
      (Summable fun i : Index A h => positiveRowWeight (activeSupport A i.1.val) 1
        (⟨i.1.val.a, i.1.val.a_supported⟩, i.2, i.1.val.n)) ∧
      (∑' i : Index A h, positiveRowWeight (activeSupport A i.1.val) 1
        (⟨i.1.val.a, i.1.val.a_supported⟩, i.2, i.1.val.n)) ≤
        Kj * A.exteriorNorm h ^ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Z P D θ : ℝ), 2 ≤ Z → 1 ≤ P → 1 ≤ D → 0 < θ →
      ∀ (h : A.Exterior), h ∈ exteriorPowerfulDyad A.cS P →
      ∀ (d : ExteriorSquarefreeIdeal A.cS), d ∈ rowDyad A h D →
      ∀ (u : A.UnitQuotient),
        ‖tail A G U σ ψ (L u) (H u) h d.val Z P D θ‖ ≤
          K * (A.exteriorNorm h) ^ b * length Z P D *
            (gain Z P D θ) ^ (-(B - 1)) := by
  obtain ⟨Kp, hKp, hprof⟩ := profileFamily_decay A H hH B (by linarith)
  refine ⟨Kp * Kj, mul_pos hKp hKj, ?_⟩
  intro Z P D θ hZ hP hD hθ h hh d hd u
  obtain ⟨hs, hsum⟩ := hmajor h hh.1
  let W : Index A h → ℝ := fun i => positiveRowWeight (activeSupport A i.1.val) 1
    (⟨i.1.val.a, i.1.val.a_supported⟩, i.2, i.1.val.n)
  let k := Kp * length Z P D * gain Z P D θ ^ (-(B - 1))
  have hZ0 : 0 < Z := by linarith
  have hl : 0 < length Z P D := by unfold length; positivity
  have hg : 0 < gain Z P D θ :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hZ0 θ) (le_max_left _ _)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hkn : Summable (fun i => k * W i) := hs.mul_left k
  have ht : ∀ i : Index A h,
      ‖(if threshold Z P D θ < frozenNorm A i.1.val i.2 then
        summand A G U σ ψ (L u) (H u) i.1.val d.val i.2 Z else 0)‖ ≤ k * W i := by
    intro i
    exact tail_summand_majorant A G U σ ψ hψ (L u) (hL u) (H u) Kp B hKp hB
      (hprof u) h d Z P D θ hZ hP hD hh hd i
  have htn := Summable.of_nonneg_of_le (fun i => norm_nonneg _) ht hkn
  unfold tail
  calc
    _ ≤ ∑' i : Index A h, ‖(if threshold Z P D θ < frozenNorm A i.1.val i.2 then
        summand A G U σ ψ (L u) (H u) i.1.val d.val i.2 Z else 0)‖ :=
      norm_tsum_le_tsum_norm htn
    _ ≤ ∑' i : Index A h, k * W i := Summable.tsum_le_tsum ht htn hkn
    _ = k * ∑' i : Index A h, W i := tsum_mul_left
    _ ≤ k * (Kj * A.exteriorNorm h ^ b) := mul_le_mul_of_nonneg_left hsum hk
    _ = _ := by dsimp [k]; ring

namespace Reindex
set_option maxHeartbeats 1000000

theorem unit_finite (A : SArithmeticData F) : Finite A.UnitQuotient := by
  letI := SArithmeticData.sunitSixthPowerQuotient_finite F A
  exact Finite.of_equiv (PowerQuotient A.Rˣ 6)
    (LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv A.U A.Rˣ 6 A.unitEquiv).symm.toEquiv

abbrev ActiveIndex (A : SArithmeticData F) (h : A.Exterior) :=
  {f : ExteriorSquarefreeIdeal A.cS // f.val.val ∈ activeSquarefreeDivisors h.val}

abbrev MajorantIndex (A : SArithmeticData F) (h : A.Exterior) :=
  Σ f : ActiveIndex A h, PositiveRowIndex f.val × A.UnitQuotient

def encode (A : SArithmeticData F) (h : A.Exterior) (i : Index A h) : MajorantIndex A h :=
  ⟨⟨activeSupport A i.1.val, (mem_activeSquarefreeDivisors_iff h.val h.property.1 _).mpr
    ⟨i.1.val.f.property.1, i.1.val.f_squarefree, by simpa only [activeSupport, i.1.property] using i.1.val.f_divides_radical⟩⟩,
    (⟨⟨i.1.val.a, i.1.val.a_supported⟩, i.2, i.1.val.n⟩, i.1.val.epsilon)⟩

private theorem frozen_ext (A : SArithmeticData F) (T S : Frozen A)
    (hh : T.h = S.h) (hf : T.f = S.f) (ha : T.a = S.a)
    (hn : T.n = S.n) (he : T.epsilon = S.epsilon) : T = S := by
  cases T
  cases S
  simp_all

theorem encode_injective (A : SArithmeticData F) (h : A.Exterior) : Function.Injective (encode A h) := by
  intro i j hij
  have hf : i.1.val.f = j.1.val.f := congrArg (fun x : MajorantIndex A h => x.1.val.val) hij
  have ha : i.1.val.a = j.1.val.a := congrArg (fun x : MajorantIndex A h => x.2.1.1.val) hij
  have hc : i.2 = j.2 := congrArg (fun x : MajorantIndex A h => x.2.1.2.1) hij
  have hn : i.1.val.n = j.1.val.n := congrArg (fun x : MajorantIndex A h => x.2.1.2.2) hij
  have he : i.1.val.epsilon = j.1.val.epsilon := congrArg (fun x : MajorantIndex A h => x.2.2) hij
  have hh : i.1.val.h = j.1.val.h := i.1.property.trans j.1.property.symm
  have ht : i.1.val = j.1.val := frozen_ext A _ _ hh hf ha hn he
  exact Prod.ext (Subtype.ext ht) hc

theorem active_finite (A : SArithmeticData F) (h : A.Exterior) : Finite (ActiveIndex A h) := by
  let f : ActiveIndex A h → {f // f ∈ activeSquarefreeDivisors h.val} := fun f => ⟨f.val.val.val, f.property⟩
  apply Finite.of_injective f
  intro i j hij
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun f : {f // f ∈ activeSquarefreeDivisors h.val} => f.val) hij

def weight (A : SArithmeticData F) (h : A.Exterior) (i : MajorantIndex A h) : ℝ :=
  positiveRowWeight i.1.val 1 i.2.1

theorem rowWeight_nonneg {cS : Ideal (𝓞 F)} (f : ExteriorSquarefreeIdeal cS)
    (x : PositiveRowIndex f) : 0 ≤ positiveRowWeight f 1 x := by
  have hb := betaIdealTerm_nonneg f 0 (by norm_num) x.1
  simp only [betaIdealTerm, neg_zero, Real.rpow_zero, mul_one] at hb
  change 0 ≤ betaIdeal f x.1.val.val * (idealNorm x.1.val.val) ^ (0 : ℝ) at hb
  rw [Real.rpow_zero, mul_one] at hb
  unfold positiveRowWeight
  apply div_nonneg
  · exact mul_nonneg hb (Real.rpow_nonneg (by unfold rowNorm idealNorm; positivity) _)
  · unfold idealNorm
    positivity

theorem weight_summable (A : SArithmeticData F) (h : A.Exterior) : Summable (weight A h) := by
  letI := unit_finite A
  letI := active_finite A h
  apply (summable_sigma_of_nonneg (f := weight A h) (fun x => rowWeight_nonneg x.1.val x.2.1)).mpr
  refine ⟨?_, Summable.of_finite⟩
  intro f
  apply (summable_prod_of_nonneg (fun x => rowWeight_nonneg f.val x.1)).mpr
  refine ⟨fun _ => Summable.of_finite, ?_⟩
  simp only [weight, tsum_const, nsmul_eq_mul]
  exact (positiveRowWeight_summable_le f.val 1 (by norm_num)).1.mul_left _

theorem weight_tsum_le (A : SArithmeticData F) (h : A.Exterior) :
    (∑' i : MajorantIndex A h, weight A h i) ≤
      (Nat.card A.UnitQuotient : ℝ) * exteriorNormZeta A.cS (3 / 2) *
        exteriorNormZeta A.cS 4 * activeEulerSum h.val 1 := by
  letI := unit_finite A
  letI := active_finite A h
  have hw := weight_summable A h
  rw [hw.tsum_sigma]
  have he : ∀ f : ActiveIndex A h,
      (∑' i : PositiveRowIndex f.val × A.UnitQuotient, weight A h ⟨f, i⟩) =
        (Nat.card A.UnitQuotient : ℝ) * ∑' i : PositiveRowIndex f.val, positiveRowWeight f.val 1 i := by
    intro f
    have hs := hw.sigma_factor f
    rw [hs.tsum_prod]
    simp only [weight, tsum_const, nsmul_eq_mul, tsum_mul_left]
  simp_rw [he]
  have hnonneg : 0 ≤ (Nat.card A.UnitQuotient : ℝ) * exteriorNormZeta A.cS (3 / 2) * exteriorNormZeta A.cS 4 := by
    have hz : ∀ s : ℝ, 0 ≤ exteriorNormZeta A.cS s := by
      intro s
      exact tsum_nonneg (fun i => Real.rpow_nonneg
        (zero_le_one.trans (idealNorm_ge_one i.val i.property.1)) _)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hz _)) (hz _)
  calc
    _ ≤ ∑' f : ActiveIndex A h,
      (Nat.card A.UnitQuotient : ℝ) * (eulerIdeal f.val 1 * exteriorNormZeta A.cS (3 / 2) * exteriorNormZeta A.cS 4) := by
      apply Summable.tsum_le_tsum _ (Summable.of_finite) (Summable.of_finite)
      intro f
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      convert (positiveRowWeight_summable_le f.val 1 (by norm_num)).2 using 1 <;> norm_num
    _ = ((Nat.card A.UnitQuotient : ℝ) * exteriorNormZeta A.cS (3 / 2) * exteriorNormZeta A.cS 4) *
      ∑' f : ActiveIndex A h, activeEulerFactor f.val.val.val 1 := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro f
      rw [activeEulerFactor_eq_eulerIdeal]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hnonneg
      let e : ActiveIndex A h → {f // f ∈ activeSquarefreeDivisors h.val} := fun f => ⟨f.val.val.val, f.property⟩
      have he : Function.Injective e := by
        intro i j hij
        apply Subtype.ext
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun f : {f // f ∈ activeSquarefreeDivisors h.val} => f.val) hij
      have hh : ∀ f : {f // f ∈ activeSquarefreeDivisors h.val}, 0 ≤ activeEulerFactor f.val 1 := by
        intro f
        apply activeEulerFactor_nonneg _ _ _ (by norm_num)
        exact ((mem_activeSquarefreeDivisors_iff h.val h.property.1 f.val).mp f.property).1
      have ht := Summable.tsum_le_tsum_of_inj e he (fun f _ => hh f)
        (fun _ => le_rfl : ∀ f : ActiveIndex A h, activeEulerFactor f.val.val.val 1 ≤ activeEulerFactor (e f).val 1)
        Summable.of_finite Summable.of_finite
      convert ht using 1
      simp only [activeEulerSum, tsum_fintype]
      exact (Finset.sum_attach _ _).symm

theorem jointWeight_summable_le (A : SArithmeticData F) (h : A.Exterior) :
    Summable (fun i : Index A h => positiveRowWeight (activeSupport A i.1.val) 1
      (⟨i.1.val.a, i.1.val.a_supported⟩, i.2, i.1.val.n)) ∧
    (∑' i : Index A h, positiveRowWeight (activeSupport A i.1.val) 1
      (⟨i.1.val.a, i.1.val.a_supported⟩, i.2, i.1.val.n)) ≤
      (Nat.card A.UnitQuotient : ℝ) * exteriorNormZeta A.cS (3 / 2) *
        exteriorNormZeta A.cS 4 * activeEulerSum h.val 1 := by
  have hs := (weight_summable A h).comp_injective (encode_injective A h)
  refine ⟨hs, ?_⟩
  apply le_trans _ (weight_tsum_le A h)
  exact Summable.tsum_le_tsum_of_inj (encode A h) (encode_injective A h)
    (fun i _ => rowWeight_nonneg i.1.val i.2.1) (fun _ => le_rfl) hs (weight_summable A h)

theorem jointWeight_subpower (A : SArithmeticData F) (b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : A.Exterior,
      (Summable fun i : Index A h => positiveRowWeight (activeSupport A i.1.val) 1
        (⟨i.1.val.a, i.1.val.a_supported⟩, i.2, i.1.val.n)) ∧
      (∑' i : Index A h, positiveRowWeight (activeSupport A i.1.val) 1
        (⟨i.1.val.a, i.1.val.a_supported⟩, i.2, i.1.val.n)) ≤
        K * A.exteriorNorm h ^ b := by
  obtain ⟨Ka, hKa, ha⟩ := active_subpower (F := F) b hb
  let C := (Nat.card A.UnitQuotient : ℝ) * exteriorNormZeta A.cS (3 / 2) * exteriorNormZeta A.cS 4
  have hz : ∀ s : ℝ, 0 ≤ exteriorNormZeta A.cS s := by
    intro s
    exact tsum_nonneg (fun i => Real.rpow_nonneg
      (zero_le_one.trans (idealNorm_ge_one i.val i.property.1)) _)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hz _)) (hz _)
  refine ⟨(C + 1) * Ka, mul_pos (by linarith) hKa, ?_⟩
  intro h
  obtain ⟨hs, hsum⟩ := jointWeight_summable_le A h
  refine ⟨hs, ?_⟩
  calc
    _ ≤ C * activeEulerSum h.val 1 := hsum
    _ ≤ C * (Ka * A.exteriorNorm h ^ b) :=
      mul_le_mul_of_nonneg_left (ha h.val h.property.1 1 (by norm_num)).1 hC
    _ ≤ (C + 1) * (Ka * A.exteriorNorm h ^ b) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hKa.le (Real.rpow_nonneg (zero_le_one.trans (idealNorm_ge_one h.val h.property.1)) _))
    _ = _ := by ring

end Reindex

end
end DedekindZetaZeroFree.RMTailCutoff

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.DyadicSquareSum
section






namespace DedekindZetaZeroFree.RepresentationTheory.RMParameterAbsorption
noncomputable section
open scoped NumberField BigOperators Classical

variable {F : Type} [Field F] [NumberField F]

private theorem rowDyad_finite (A : SArithmeticData F) (h : A.Exterior) (D : ℝ) :
    (RMTailCutoff.rowDyad A h D).Finite := by
  let f : ExteriorSquarefreeIdeal A.cS → NonzeroIdeal F :=
    fun d => ⟨d.val.val, d.val.property.1⟩
  apply Set.Finite.of_injOn (f := f) (t := normBoundedIdeals F (2 * D))
  · intro d hd
    exact hd.2.1.le
  · intro d _ e _ he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : NonzeroIdeal F => x.val) he
  · exact normBoundedIdeals_finite F (2 * D)

private theorem rowDyad_count (A : SArithmeticData F) (h : A.Exterior) (D C : ℝ)
    (hc : ∀ X : ℝ, 1 ≤ X → ((normBoundedIdeals F X).ncard : ℝ) ≤ C * X)
    (hD : 1 ≤ D) : ((RMTailCutoff.rowDyad A h D).ncard : ℝ) ≤ 2 * C * D := by
  let f : ExteriorSquarefreeIdeal A.cS → NonzeroIdeal F :=
    fun d => ⟨d.val.val, d.val.property.1⟩
  have hn : (RMTailCutoff.rowDyad A h D).ncard ≤ (normBoundedIdeals F (2 * D)).ncard := by
    apply Set.ncard_le_ncard_of_injOn f (ht := normBoundedIdeals_finite F (2 * D))
    · intro d hd
      exact hd.2.1.le
    · intro d _ e _ he
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun x : NonzeroIdeal F => x.val) he
  calc
    _ ≤ ((normBoundedIdeals F (2 * D)).ncard : ℝ) := by exact_mod_cast hn
    _ ≤ C * (2 * D) := hc _ (by linarith)
    _ = _ := by ring

theorem bounded_dyad_square_sum (A : SArithmeticData F) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P D : ℝ), 1 ≤ P → 1 ≤ D →
      ∀ (b : (h : {h : A.Exterior // h ∈ exteriorPowerfulDyad A.cS P}) →
          {d : ExteriorSquarefreeIdeal A.cS //
            d ∈ RMTailCutoff.rowDyad A h.val D} → ℂ)
        (B : ℝ), 0 ≤ B → (∀ h d, ‖b h d‖ ≤ B) →
        (∑' h : {h : A.Exterior // h ∈ exteriorPowerfulDyad A.cS P},
          ∑' d : {d : ExteriorSquarefreeIdeal A.cS //
            d ∈ RMTailCutoff.rowDyad A h.val D}, ‖b h d‖ ^ 2) ≤
          (K * B ^ 2) * Real.sqrt P * D := by
  obtain ⟨Cp, hCp, hp⟩ := exterior_powerful_dyad_count_bound F
  obtain ⟨Cd, _, hCd, _, hc⟩ := ideal_counting_harmonic_bounds F
  have hc' : ∀ X : ℝ, 1 ≤ X → ((normBoundedIdeals F X).ncard : ℝ) ≤ Cd * X := by
    simpa using (hc Set.univ).1
  refine ⟨Cp * (2 * Cd), by positivity, ?_⟩
  intro P D hP hD b B hB hb
  have hV : 0 ≤ B ^ 2 := sq_nonneg B
  have hterm : ∀ h : {h : A.Exterior // h ∈ exteriorPowerfulDyad A.cS P},
      ∀ d : {d : ExteriorSquarefreeIdeal A.cS // d ∈ RMTailCutoff.rowDyad A h.val D},
      ‖b h d‖ ^ 2 ≤ B ^ 2 := by
    intro h d
    exact pow_le_pow_left₀ (norm_nonneg _) (hb h d) 2
  letI := (exteriorPowerfulDyad_finite A.cS P).fintype
  have hrow : ∀ h : {h : A.Exterior // h ∈ exteriorPowerfulDyad A.cS P},
      (∑' d : {d : ExteriorSquarefreeIdeal A.cS // d ∈ RMTailCutoff.rowDyad A h.val D},
        ‖b h d‖ ^ 2) ≤ (2 * Cd * D) * B ^ 2 := by
    intro h
    letI := (rowDyad_finite A h.val D).fintype
    calc
      _ ≤ ∑' d : {d : ExteriorSquarefreeIdeal A.cS //
            d ∈ RMTailCutoff.rowDyad A h.val D}, B ^ 2 :=
        Summable.tsum_le_tsum (hterm h) (Summable.of_finite) (Summable.of_finite)
      _ = ((RMTailCutoff.rowDyad A h.val D).ncard : ℝ) * B ^ 2 := by
        rw [tsum_const, nsmul_eq_mul, Nat.card_coe_set_eq]
      _ ≤ _ := mul_le_mul_of_nonneg_right (rowDyad_count A h.val D Cd hc' hD) hV
  calc
    _ ≤ ∑' h : {h : A.Exterior // h ∈ exteriorPowerfulDyad A.cS P},
        (2 * Cd * D) * B ^ 2 :=
      Summable.tsum_le_tsum hrow (Summable.of_finite) (Summable.of_finite)
    _ = ((exteriorPowerfulDyad A.cS P).ncard : ℝ) * ((2 * Cd * D) * B ^ 2) := by
      rw [tsum_const, nsmul_eq_mul, Nat.card_coe_set_eq]
    _ ≤ (Cp * Real.sqrt P) * ((2 * Cd * D) * B ^ 2) :=
      mul_le_mul_of_nonneg_right (hp A.cS A.cS_ne_zero P hP)
        (mul_nonneg (by positivity) hV)
    _ = _ := by ring

end
end DedekindZetaZeroFree.RepresentationTheory.RMParameterAbsorption

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.BalancedThetaRowFiniteFibers
section






namespace DedekindZetaZeroFree
noncomputable section
open scoped Classical

theorem balancedRow_finiteFiber_mass_le
    {Row Index : Type*} (rows : Multiset Row) (indices : Finset Index)
    (index : Row → Index) (mass : Index → ℝ) (k₀ : ℕ)
    (hindex : ∀ x ∈ rows, index x ∈ indices)
    (hfiber : ∀ i ∈ indices, (rows.filter (fun x => index x = i)).card ≤ k₀)
    (hmass : ∀ i ∈ indices, 0 ≤ mass i) :
    (rows.map (fun x => mass (index x))).sum ≤ (k₀ : ℝ) * ∑ i ∈ indices, mass i := by
  classical
  let mapped := rows.map index
  have hmapped : ∀ i ∈ mapped, i ∈ indices := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hi
    exact hindex x hx
  have hsub : mapped.toFinset ⊆ indices := by
    intro i hi
    exact hmapped i (Multiset.mem_toFinset.mp hi)
  have hcount : ∀ i ∈ indices, mapped.count i ≤ k₀ := by
    intro i hi
    simpa [mapped, Multiset.count_map, eq_comm] using hfiber i hi
  calc
    (rows.map (fun x => mass (index x))).sum = (mapped.map mass).sum := by
      simp [mapped, Multiset.map_map, Function.comp_def]
    _ = ∑ i ∈ mapped.toFinset, mapped.count i • mass i :=
      Finset.sum_multiset_map_count mapped mass
    _ ≤ ∑ i ∈ mapped.toFinset, (k₀ : ℝ) * mass i := by
      apply Finset.sum_le_sum
      intro i hi
      have him := hsub hi
      simpa only [nsmul_eq_mul] using
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcount i him)) (hmass i him)
    _ ≤ ∑ i ∈ indices, (k₀ : ℝ) * mass i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro i hi _
      exact mul_nonneg (Nat.cast_nonneg _) (hmass i hi)
    _ = (k₀ : ℝ) * ∑ i ∈ indices, mass i := by rw [Finset.mul_sum]

theorem balancedRow_finiteFiber_norm_sq_le
    {Row Index : Type*} (rows : Multiset Row) (indices : Finset Index)
    (index : Row → Index) (B : Row → ℂ) (canonicalB : Index → ℂ) (k₀ : ℕ)
    (hindex : ∀ x ∈ rows, index x ∈ indices)
    (hfiber : ∀ i ∈ indices, (rows.filter (fun x => index x = i)).card ≤ k₀)
    (hdescend : ∀ x ∈ rows, B x = canonicalB (index x)) :
    (rows.map (fun x => ‖B x‖ ^ 2)).sum ≤
      (k₀ : ℝ) * ∑ i ∈ indices, ‖canonicalB i‖ ^ 2 := by
  have heq : rows.map (fun x => ‖B x‖ ^ 2) =
      rows.map (fun x => ‖canonicalB (index x)‖ ^ 2) := by
    apply Multiset.map_congr rfl
    intro x hx
    rw [hdescend x hx]
  rw [heq]
  exact balancedRow_finiteFiber_mass_le rows indices index
    (fun i => ‖canonicalB i‖ ^ 2) k₀ hindex hfiber (fun i _ => sq_nonneg _)

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.BalancedDyadicRowTransfer
section









namespace DedekindZetaZeroFree
noncomputable section
open scoped NumberField Classical Pointwise

namespace ActualRowTransfer
variable {F : Type} [Field F] [NumberField F]

def rowIdeal (A : SArithmeticData F) (m : ThetaReflectionData.Row A) : A.Exterior :=
  A.exteriorIdealEquiv.symm ⟨Ideal.span {m.val}, by
    exact fun h => m.property (Ideal.span_singleton_eq_bot.mp h)⟩

def canonicalRow (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (u : A.Rˣ) (I : A.Exterior) : ThetaReflectionData.Row A :=
  ⟨(u : A.R) * D.generator I, mul_ne_zero u.ne_zero (D.generates I).1⟩

theorem span_rowIdeal (A : SArithmeticData F) (m : ThetaReflectionData.Row A) :
    Ideal.span {m.val} = A.extendIdeal (rowIdeal A m) := by
  have h : A.exteriorIdealEquiv (rowIdeal A m) =
      ⟨Ideal.span {m.val}, fun hh => m.property (Ideal.span_singleton_eq_bot.mp hh)⟩ := by
    rw [rowIdeal]
    exact Equiv.apply_symm_apply A.exteriorIdealEquiv _
  have h' : A.extendIdeal (rowIdeal A m) = Ideal.span {m.val} := by
    rw [← A.exteriorIdealEquiv_apply (rowIdeal A m)]
    exact congrArg Subtype.val h
  exact h'.symm

theorem exists_unit_mul_generator (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (m : ThetaReflectionData.Row A) :
    ∃ ε : A.Rˣ, m.val = (ε : A.R) * D.generator (rowIdeal A m) := by
  have hspan : Ideal.span {m.val} = Ideal.span {D.generator (rowIdeal A m)} := by
    rw [span_rowIdeal A m, (D.generates (rowIdeal A m)).2]
  obtain ⟨ε, hε⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  have hε' : (↑ε : A.R) * m.val = D.generator (rowIdeal A m) := by rw [mul_comm, hε]
  refine ⟨ε⁻¹, ?_⟩
  rw [← hε', ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

def dyadicRow (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (u : A.Rˣ) (h d : A.Exterior) : ThetaReflectionData.Row A :=
  ⟨(u : A.R) * D.generator h * D.generator d,
    mul_ne_zero (mul_ne_zero u.ne_zero (D.generates h).1) (D.generates d).1⟩

def UnitRepresentatives (A : SArithmeticData F) (U : Finset A.Rˣ) : Prop :=
  ∀ v : A.Rˣ, ∃! u : {u : A.Rˣ // u ∈ U}, ∃ w : A.Rˣ, v = u.val * w ^ 6

def AllowedSection (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (L : Subgroup A.V) : Prop :=
  ∀ I, A.IsAllowed L (ThetaReflectionData.rowUnit A
    ⟨D.generator I, (D.generates I).1⟩)

def idealUnitMass (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (U : Finset A.Rˣ) (X Z : ℝ) : ℝ :=
  ∑ u ∈ U, ∑' I : A.Exterior,
    if A.exteriorNorm I ≤ X then
      ‖ThetaReflectionData.forwardB A D (canonicalRow A D u I) Z‖ ^ 2 else 0

def DyadicBound (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (U : Finset A.Rˣ) (M Cstar : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
    ∀ Z P Q : ℝ, 1 ≤ Z → 1 ≤ P → 1 ≤ Q → P * Q ≤ Cstar * Z ^ M →
      ∀ u ∈ U,
        (∑' h : A.Exterior, ∑' d : A.Exterior,
          if Powerful h.val ∧ Squarefree d.val ∧ h.val ⊔ d.val = ⊤ ∧
              P ≤ A.exteriorNorm h ∧ A.exteriorNorm h < 2 * P ∧
              Q ≤ A.exteriorNorm d ∧ A.exteriorNorm d < 2 * Q then
            ‖ThetaReflectionData.forwardB A D (dyadicRow A D u h d) Z‖ ^ 2 else 0) ≤
          K * Z ^ δ * Real.sqrt P * (Q + Q ^ 2 * P / Z)

def rowShape (A : SArithmeticData F) (m : ThetaReflectionData.Row A) : A.G :=
  A.diagonal (ThetaReflectionData.rowUnit A m) /
    A.radialSection (A.exteriorNorm (rowIdeal A m))
      (A.exteriorNorm_pos (rowIdeal A m))

private theorem additive_continuous (A : SArithmeticData F) : Continuous A.localToAdditive := by
  unfold SArithmeticData.localToAdditive
  apply Continuous.prodMk <;> apply continuous_pi
  · intro w
    exact Units.continuous_val.comp ((continuous_apply w).comp continuous_fst)
  · intro v
    exact Units.continuous_val.comp ((continuous_apply v).comp continuous_snd)
private theorem additive_diag (A : SArithmeticData F) (u : Fˣ) :
    A.localToAdditive (A.diagonal u) = sLocalDiagonal F A.Sf (u : F) := by
  ext w <;> rfl
private theorem same_ideal_unit (A : SArithmeticData F) (m n : ThetaReflectionData.Row A)
    (he : rowIdeal A m = rowIdeal A n) : ∃ v : A.Rˣ, m.val = v * n.val := by
  have hspan : Ideal.span {m.val} = Ideal.span {n.val} := by
    have h := congrArg (fun I => (A.exteriorIdealEquiv I).val) he
    simpa [rowIdeal] using h
  obtain ⟨v, hv⟩ := (Ideal.span_singleton_eq_span_singleton.mp hspan).symm
  exact ⟨v, by simpa only [mul_comm] using hv.symm⟩

set_option synthInstance.maxHeartbeats 160000 in
theorem compactShape_idealFiber_bound (A : SArithmeticData F)
    (K : Set A.G) (hK : IsCompact K) :
    ∃ k₀ : ℕ, ∀ (rows : Finset (ThetaReflectionData.Row A)),
      (∀ m ∈ rows, rowShape A m ∈ K) → ∀ I : A.Exterior,
        (rows.filter (fun m => rowIdeal A m = I)).card ≤ k₀ := by
  classical
  let T := A.localToAdditive '' (K / K)
  have hKK : IsCompact (K / K) := by
    rw [← Set.image_div_prod]
    exact (hK.prod hK).image (continuous_fst.div' continuous_snd)
  have hT : IsCompact T := hKK.image (additive_continuous A)
  have hd : ProbeAdditive.balancedDilation F A.Sf 1 = 1 := by
    rw [← A.localToAdditive_radialSection 1 (by norm_num), A.radialSection_one]
    rfl
  have hf : {v : A.R | sLocalDiagonal F A.Sf (v : F) ∈ T}.Finite := by
    have h := probe_additive_box_rows_finite F A.Sf 1 T hT
    simpa only [ProbeAdditive.boxRows, hd, one_mul, Set.image_id'] using h
  let candidates := hf.toFinset
  refine ⟨candidates.card, ?_⟩
  intro rows hrows I
  let fs := rows.filter (fun m => rowIdeal A m = I)
  by_cases hn : fs.Nonempty
  · obtain ⟨n, hn⟩ := hn
    have hunit (m : fs) : ∃ v : A.Rˣ, m.val.val = v * n.val := by
      apply same_ideal_unit A
      exact (Finset.mem_filter.mp m.property).2.trans (Finset.mem_filter.mp hn).2.symm
    let v : fs → A.Rˣ := fun m => (hunit m).choose
    have hv (m : fs) : m.val.val = v m * n.val := (hunit m).choose_spec
    have hnorm (m : fs) : rowIdeal A m.val = rowIdeal A n :=
      (Finset.mem_filter.mp m.property).2.trans (Finset.mem_filter.mp hn).2.symm
    have hshape (m : fs) : A.diagonal (ThetaReflectionData.rowUnit A m.val) /
        A.diagonal (ThetaReflectionData.rowUnit A n) ∈ K / K := by
      have he : rowShape A m.val / rowShape A n =
          A.diagonal (ThetaReflectionData.rowUnit A m.val) /
            A.diagonal (ThetaReflectionData.rowUnit A n) := by
        unfold rowShape
        simp only [hnorm]
        exact div_div_div_cancel_right _ _ _
      rw [← he]
      exact Set.div_mem_div (hrows _ (Finset.mem_filter.mp m.property).1)
        (hrows _ (Finset.mem_filter.mp hn).1)
    have hc (m : fs) : (v m : A.R) ∈ candidates := by
      apply hf.mem_toFinset.mpr
      change sLocalDiagonal F A.Sf (((v m : A.R) : F)) ∈ T
      have he : ThetaReflectionData.rowUnit A m.val /
          ThetaReflectionData.rowUnit A n = Units.map (algebraMap A.R F).toMonoidHom (v m) := by
        apply Units.ext
        simp only [Units.val_div_eq_div_val, Units.coe_map, MonoidHom.coe_coe,
          ThetaReflectionData.rowUnit, Units.val_mk0]
        change (m.val.val : F) / (n.val : F) = (((v m : A.R) : F))
        have h := congrArg (fun r : A.R => (r : F)) (hv m)
        change (m.val.val : F) = (((v m : A.R) : F)) * (n.val : F) at h
        rw [h]
        exact mul_div_cancel_right₀ _ (ThetaReflectionData.rowUnit A n).ne_zero
      refine ⟨A.diagonal (ThetaReflectionData.rowUnit A m.val) /
        A.diagonal (ThetaReflectionData.rowUnit A n), hshape m, ?_⟩
      rw [← map_div, he, additive_diag]
      rfl
    let f : fs → candidates := fun m => ⟨(v m : A.R), hc m⟩
    have hinj : Function.Injective f := by
      intro m₁ m₂ he
      have he' : (v m₁ : A.R) = (v m₂ : A.R) := congrArg Subtype.val he
      apply Subtype.ext
      apply Subtype.ext
      rw [hv m₁, hv m₂, he']
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  · change fs.card ≤ candidates.card
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    exact Nat.zero_le _

def InCanonicalFiber (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (u : A.Rˣ) (I : A.Exterior) (m : ThetaReflectionData.Row A) : Prop :=
  ∃ w : A.Rˣ, m = ThetaReflectionData.sixthTranslate A w (canonicalRow A D u I)

private theorem rowIdeal_canonical (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (u : A.Rˣ) (I : A.Exterior) :
    rowIdeal A (canonicalRow A D u I) = I := by
  apply A.exteriorIdealEquiv.injective
  apply Subtype.ext
  simp only [rowIdeal, Equiv.apply_symm_apply, canonicalRow]
  rw [Ideal.span_singleton_mul_left_unit u.isUnit, A.exteriorIdealEquiv_apply]
  exact (D.generates I).2

private theorem rowIdeal_sixth (A : SArithmeticData F) (w : A.Rˣ)
    (m : ThetaReflectionData.Row A) :
    rowIdeal A (ThetaReflectionData.sixthTranslate A w m) = rowIdeal A m := by
  unfold rowIdeal
  congr 1
  apply Subtype.ext
  exact Ideal.span_singleton_mul_left_unit (w.isUnit.pow 6) m.val

private theorem fiber_ideal (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (u : A.Rˣ) (I : A.Exterior)
    (m : ThetaReflectionData.Row A) (hm : InCanonicalFiber A D u I m) :
    rowIdeal A m = I := by
  obtain ⟨w, rfl⟩ := hm
  rw [rowIdeal_sixth, rowIdeal_canonical]

private theorem exists_fiber (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (U : Finset A.Rˣ)
    (hU : UnitRepresentatives A U) (m : ThetaReflectionData.Row A) :
    ∃ u ∈ U, InCanonicalFiber A D u (rowIdeal A m) m := by
  have hspan : Ideal.span {m.val} = Ideal.span {D.generator (rowIdeal A m)} := by
    rw [(D.generates _).2, ← A.exteriorIdealEquiv_apply]
    simp [rowIdeal]
  obtain ⟨v, hv⟩ := (Ideal.span_singleton_eq_span_singleton.mp hspan).symm
  obtain ⟨u, ⟨w, hw⟩, _⟩ := hU v
  refine ⟨u.val, u.property, w, ?_⟩
  apply Subtype.ext
  change m.val = (w : A.R) ^ 6 * ((u.val : A.R) * D.generator (rowIdeal A m))
  rw [← hv, hw]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  ring

private theorem boundedIdeals_finite (A : SArithmeticData F) (X : ℝ) :
    {I : A.Exterior | A.exteriorNorm I ≤ X}.Finite := by
  exact ((normBoundedIdeals_finite F X).preimage
    (f := fun I : A.Exterior => (⟨I.val, I.property.1⟩ : NonzeroIdeal F))
    (by intro I _ J _ h; apply Subtype.ext; exact congrArg (fun x : NonzeroIdeal F => x.val) h)).subset
    (by intro I hI; exact hI)

theorem multisetMass_le_idealUnitMass
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (hchar : ThetaReflectionData.SixthUnitCharacterCompatibility A D)
    (U : Finset A.Rˣ) (hU : UnitRepresentatives A U)
    (rows : Multiset (ThetaReflectionData.Row A)) (X Z : ℝ) (k₀ : ℕ)
    (hrows : ∀ m ∈ rows, A.exteriorNorm (rowIdeal A m) ≤ X)
    (hfiber : ∀ u ∈ U, ∀ I : A.Exterior,
      (rows.filter (InCanonicalFiber A D u I)).card ≤ k₀) :
    (rows.map (fun m => ‖ThetaReflectionData.forwardB A D m Z‖ ^ 2)).sum ≤
      (k₀ : ℝ) * idealUnitMass A D U X Z := by
  classical
  let ideals := (boundedIdeals_finite A X).toFinset
  let index : ThetaReflectionData.Row A → A.Rˣ × A.Exterior :=
    fun m => ((exists_fiber A D U hU m).choose, rowIdeal A m)
  have hidx (m : ThetaReflectionData.Row A) :
      (index m).1 ∈ U ∧ InCanonicalFiber A D (index m).1 (index m).2 m :=
    (exists_fiber A D U hU m).choose_spec
  have hm := balancedRow_finiteFiber_norm_sq_le rows (U ×ˢ ideals) index
    (fun m => ThetaReflectionData.forwardB A D m Z)
    (fun i => ThetaReflectionData.forwardB A D (canonicalRow A D i.1 i.2) Z)
    k₀ (by
      intro m hm
      exact Finset.mem_product.mpr ⟨(hidx m).1, by
        simpa [ideals, index] using hrows m hm⟩) (by
      intro i hi
      apply le_trans (Multiset.card_le_card ?_) (hfiber i.1 (Finset.mem_product.mp hi).1 i.2)
      letI : DecidablePred (fun x => index x = i) := fun _ => Classical.propDecidable _
      exact Multiset.monotone_filter_right rows
        (p := fun x => index x = i) (q := InCanonicalFiber A D i.1 i.2)
        (fun m he => by simpa [he] using (hidx m).2)) (by
      intro m _
      obtain ⟨w, hw⟩ := (hidx m).2
      exact (congrArg (fun r => ThetaReflectionData.forwardB A D r Z) hw).trans
        (ThetaReflectionData.forwardB_sixthTranslate A D hchar w _ Z))
  convert hm using 1
  congr 1
  unfold idealUnitMass
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u hu
  rw [tsum_eq_sum (s := ideals)]
  · apply Finset.sum_congr rfl
    intro I hI
    simp only [ideals, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hI
    simp [hI]
  · intro I hI
    have hnot : ¬ A.exteriorNorm I ≤ X := by
      simpa [ideals] using hI
    simp [hnot]

theorem idealUnitMass_bound_of_dyadic
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (hCl : Subsingleton (ClassGroup A.R)) (H : A.V → A.V → Fˣ)
    (L : Subgroup A.V) (hL : A.IsSUnitIsotropicComplement H L)
    (hgen : AllowedSection A D L)
    (hchar : ThetaReflectionData.SixthUnitCharacterCompatibility A D)
    (U : Finset A.Rˣ) (hU : UnitRepresentatives A U)
    (M Cstar ε : ℝ) (hM : 1 < M) (hCstar : 0 < Cstar) (hε : 0 < ε)
    (hdyadic : DyadicBound A D U M Cstar) :
    ∃ K : ℝ, 0 < K ∧ ∀ Z : ℝ, 1 ≤ Z →
      idealUnitMass A D U (Cstar * Z ^ M) Z ≤ K * Z ^ (2 * M - 1 + ε) := by
  classical
  obtain ⟨B, hB, hBdyad⟩ := hdyadic (ε / 2) (by positivity)
  obtain ⟨T, hT, hweights⟩ := RepresentationTheory.ActualRowTransfer.sum_dyad_weights_bound
    M Cstar hM.le hCstar
  obtain ⟨C, hC, hlog⟩ := RepresentationTheory.ActualRowTransfer.log_square_le_rpow
    (ε / 2) (by positivity)
  refine ⟨((U.card : ℝ) + 1) * B * T * C, by positivity, ?_⟩
  intro Z hZ
  have hZpos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  let indices := RepresentationTheory.ActualRowTransfer.dyadIndices (Cstar * Z ^ M)
  let weight : ℕ × ℕ → ℝ := fun pq => Real.sqrt ((2 : ℝ) ^ pq.1) *
    ((2 : ℝ) ^ pq.2 + ((2 : ℝ) ^ pq.2) ^ 2 * (2 : ℝ) ^ pq.1 / Z)
  have hlocal (u : A.Rˣ) (hu : u ∈ U) :
      (∑ pq ∈ indices, RepresentationTheory.ActualRowTransfer.rawDyadMass A D u Z pq.1 pq.2) ≤
        B * Z ^ (ε / 2) * (T * Z ^ (2 * M - 1) * (1 + Real.log Z) ^ 2) := by
    calc
      _ ≤ ∑ pq ∈ indices, B * Z ^ (ε / 2) * weight pq := by
        apply Finset.sum_le_sum
        intro pq hpq
        have hrange : (2 : ℝ) ^ pq.1 * (2 : ℝ) ^ pq.2 ≤ Cstar * Z ^ M :=
          (Finset.mem_filter.mp hpq).2
        simpa [RepresentationTheory.ActualRowTransfer.rawDyadMass, dyadicRow, weight, mul_assoc]
          using hBdyad Z ((2 : ℝ) ^ pq.1) ((2 : ℝ) ^ pq.2) hZ
            (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) hrange u hu
      _ = B * Z ^ (ε / 2) * (∑ pq ∈ indices, weight pq) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ B * Z ^ (ε / 2) *
          (T * Z ^ (2 * M - 1) * (1 + Real.log Z) ^ 2) := by
        apply mul_le_mul_of_nonneg_left (hweights Z hZ)
        positivity
  have hcover := RepresentationTheory.ActualRowTransfer.canonical_mass_le_sum_dyads
    A D hCl H L hL hgen hchar U (Cstar * Z ^ M) Z (by positivity)
  change idealUnitMass A D U (Cstar * Z ^ M) Z ≤
    ∑ u ∈ U, ∑ pq ∈ indices, RepresentationTheory.ActualRowTransfer.rawDyadMass A D u Z pq.1 pq.2
    at hcover
  calc
    idealUnitMass A D U (Cstar * Z ^ M) Z ≤
        ∑ u ∈ U, ∑ pq ∈ indices,
          RepresentationTheory.ActualRowTransfer.rawDyadMass A D u Z pq.1 pq.2 := hcover
    _ ≤ ∑ u ∈ U, B * Z ^ (ε / 2) *
        (T * Z ^ (2 * M - 1) * (1 + Real.log Z) ^ 2) :=
      Finset.sum_le_sum hlocal
    _ = (U.card : ℝ) * B * Z ^ (ε / 2) * T * Z ^ (2 * M - 1) *
        (1 + Real.log Z) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (U.card : ℝ) * B * Z ^ (ε / 2) * T * Z ^ (2 * M - 1) *
        (C * Z ^ (ε / 2)) := by
      apply mul_le_mul_of_nonneg_left (hlog Z hZ)
      positivity
    _ = (U.card : ℝ) * B * T * C * Z ^ (2 * M - 1 + ε) := by
      rw [show 2 * M - 1 + ε = ε / 2 + (2 * M - 1) + ε / 2 by ring,
        Real.rpow_add hZpos, Real.rpow_add hZpos]
      ring
    _ ≤ ((U.card : ℝ) + 1) * B * T * C * Z ^ (2 * M - 1 + ε) := by
      gcongr
      exact le_add_of_nonneg_right zero_le_one

theorem balancedRowMass_bound_of_dyadic
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (hCl : Subsingleton (ClassGroup A.R)) (H : A.V → A.V → Fˣ)
    (L : Subgroup A.V) (hL : A.IsSUnitIsotropicComplement H L)
    (hgen : AllowedSection A D L)
    (hchar : ThetaReflectionData.SixthUnitCharacterCompatibility A D)
    (U : Finset A.Rˣ) (hU : UnitRepresentatives A U)
    (Kshape : Set A.G) (hKshape : IsCompact Kshape)
    (M Cstar ε : ℝ) (hM : 1 < M) (hCstar : 0 < Cstar) (hε : 0 < ε)
    (hdyadic : DyadicBound A D U M Cstar) :
    ∃ K : ℝ, 0 < K ∧ ∀ Z : ℝ, 1 ≤ Z →
      ∀ rows : Finset (ThetaReflectionData.Row A),
        (∀ m ∈ rows, rowShape A m ∈ Kshape ∧
          A.exteriorNorm (rowIdeal A m) ≤ Cstar * Z ^ M) →
        (∑ m ∈ rows, ‖ThetaReflectionData.forwardB A D m Z‖ ^ 2) ≤
          K * Z ^ (2 * M - 1 + ε) := by
  classical
  obtain ⟨k₀, hk₀⟩ := compactShape_idealFiber_bound A Kshape hKshape
  obtain ⟨C, hC, hbound⟩ := idealUnitMass_bound_of_dyadic A D hCl H L hL
    hgen hchar U hU M Cstar ε hM hCstar hε hdyadic
  refine ⟨((k₀ : ℝ) + 1) * C, by positivity, ?_⟩
  intro Z hZ rows hrows
  have hfiber : ∀ u ∈ U, ∀ I : A.Exterior,
      (rows.val.filter (InCanonicalFiber A D u I)).card ≤ k₀ + 1 := by
    intro u _ I
    apply le_trans (Multiset.card_le_card ?_) ((hk₀ rows
      (fun m hm => (hrows m hm).1) I).trans (Nat.le_succ k₀))
    change rows.val.filter (InCanonicalFiber A D u I) ≤
      rows.val.filter (fun m => rowIdeal A m = I)
    exact Multiset.monotone_filter_right rows.val
      (fun m hm => fiber_ideal A D u I m hm)
  have hmass := multisetMass_le_idealUnitMass A D hchar U hU rows.val
    (Cstar * Z ^ M) Z (k₀ + 1)
    (fun m hm => (hrows m hm).2) hfiber
  have hmul := mul_le_mul_of_nonneg_left (hbound Z hZ)
    (Nat.cast_nonneg (α := ℝ) (k₀ + 1))
  calc
    (∑ m ∈ rows, ‖ThetaReflectionData.forwardB A D m Z‖ ^ 2) =
        (rows.val.map (fun m => ‖ThetaReflectionData.forwardB A D m Z‖ ^ 2)).sum := rfl
    _ ≤ ((k₀ + 1 : ℕ) : ℝ) * idealUnitMass A D U (Cstar * Z ^ M) Z := hmass
    _ ≤ ((k₀ + 1 : ℕ) : ℝ) * (C * Z ^ (2 * M - 1 + ε)) := hmul
    _ = ((k₀ : ℝ) + 1) * C * Z ^ (2 * M - 1 + ε) := by
      push_cast
      ring

end ActualRowTransfer
end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.SixthPowerRepresentatives
section







namespace DedekindZetaZeroFree.PrincipalMellinGrowth

open scoped Classical

variable {F : Type} [Field F] [NumberField F]

theorem exists_sixth_unit_representatives (A : SArithmeticData F) :
    ∃ U : Finset A.Rˣ, ActualRowTransfer.UnitRepresentatives A U := by

  haveI : Group.FG A.Rˣ := (isMulFG_congr A.unitStructure).mpr inferInstance

  let H : Subgroup A.Rˣ := (powMonoidHom (α := A.Rˣ) 6).range
  have hfin : H.FiniteIndex :=
    Subgroup.finiteIndex_range_powMonoidHom_of_fg A.Rˣ (by norm_num)
  haveI : Finite (A.Rˣ ⧸ H) := Subgroup.finiteIndex_iff_finite_quotient.mp hfin
  letI : Fintype (A.Rˣ ⧸ H) := Fintype.ofFinite _

  refine ⟨Finset.univ.image (fun q : A.Rˣ ⧸ H => Quotient.out q), ?_⟩
  intro v
  refine ⟨⟨Quotient.out (Quotient.mk'' v), Finset.mem_image.mpr
      ⟨Quotient.mk'' v, Finset.mem_univ _, rfl⟩⟩, ?_, ?_⟩
  ·
    have hrel : (QuotientGroup.leftRel H) (Quotient.out (Quotient.mk'' v)) v :=
      Quotient.mk_out v
    rw [QuotientGroup.leftRel_apply] at hrel
    obtain ⟨w, hw⟩ := hrel
    refine ⟨w, ?_⟩
    rw [powMonoidHom_apply] at hw
    rw [hw]; group
  ·
    rintro ⟨u, hu⟩ ⟨w, hw⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu
    obtain ⟨q, rfl⟩ := hu
    apply Subtype.ext
    have hw' : v = Quotient.out q * w ^ 6 := hw
    have hw6 : (Quotient.out q)⁻¹ * v = w ^ 6 := by rw [hw']; group
    have hrel : (QuotientGroup.leftRel H) (Quotient.out q) v := by
      rw [QuotientGroup.leftRel_apply]
      exact ⟨w, by rw [powMonoidHom_apply]; exact hw6.symm⟩
    have h1 : q = Quotient.mk'' v := (Quotient.out_eq q).symm.trans (Quotient.sound hrel)
    exact congrArg Quotient.out h1

end DedekindZetaZeroFree.PrincipalMellinGrowth

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerCorrectionAlgebra
section






namespace DedekindZetaZeroFree.Audit.Euler

noncomputable section

def principalFactor (r D E : ℂ) : ℂ :=
  (1 + r) / (1 - r) + (1 + r) * (E - D) / (1 - E)

def principalCorrection (r D E : ℂ) : ℂ :=
  (1 - r ^ 2) * (1 - (1 - r) * D - r * E) / ((1 - E) * (1 - D))

theorem principalCorrection_identity (r D E : ℂ) (hr : 1 - r ≠ 0)
    (hD : 1 - D ≠ 0) (hE : 1 - E ≠ 0) :
    (1 - r) ^ 2 * principalFactor r D E / (1 - D) = principalCorrection r D E := by
  unfold principalFactor principalCorrection
  field_simp
  <;> ring

theorem principalCorrection_numerator_subtraction (r D E : ℂ) :
    (1 - r ^ 2) * (1 - (1 - r) * D - r * E) - (1 - E) * (1 - D) =
      -r ^ 2 + (r + r ^ 2 - r ^ 3) * D + (1 - r + r ^ 3) * E - E * D := by
  ring

theorem principalCorrection_ne_zero (r : ℝ) (D E : ℂ)
    (hr0 : 0 < r) (hr1 : r < 1) (hD : ‖D‖ < 1) (hE : ‖E‖ < 1) :
    principalCorrection (r : ℂ) D E ≠ 0 := by
  have hweight : ‖(1 - (r : ℂ)) * D + (r : ℂ) * E‖ < 1 := by
    calc
      ‖(1 - (r : ℂ)) * D + (r : ℂ) * E‖ ≤
          ‖(1 - (r : ℂ)) * D‖ + ‖(r : ℂ) * E‖ := norm_add_le _ _
      _ = (1 - r) * ‖D‖ + r * ‖E‖ := by
        have hcast : (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) := by push_cast; ring
        rw [norm_mul, norm_mul, hcast]
        simp only [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hr1.le), abs_of_nonneg hr0.le]
      _ < (1 - r) * 1 + r * 1 :=
        add_lt_add (mul_lt_mul_of_pos_left hD (sub_pos.mpr hr1))
          (mul_lt_mul_of_pos_left hE hr0)
      _ = 1 := by ring
  have hnum : 1 - (1 - (r : ℂ)) * D - (r : ℂ) * E ≠ 0 := by
    intro hz
    have heq : (1 - (r : ℂ)) * D + (r : ℂ) * E = 1 := by
      linear_combination -hz
    rw [heq, norm_one] at hweight
    exact (lt_irrefl 1) hweight
  have hDne : 1 - D ≠ 0 := by
    intro hz
    have : D = 1 := (sub_eq_zero.mp hz).symm
    simp [this] at hD
  have hEne : 1 - E ≠ 0 := by
    intro hz
    have : E = 1 := (sub_eq_zero.mp hz).symm
    simp [this] at hE
  have hn : 1 - r ^ 2 ≠ 0 := by nlinarith [sq_nonneg r]
  unfold principalCorrection
  exact div_ne_zero (mul_ne_zero (by exact_mod_cast hn) hnum) (mul_ne_zero hEne hDne)

end
end DedekindZetaZeroFree.Audit.Euler

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Corrections.SmallPrimeSubpowerBounds
section






namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField Classical
open UniqueFactorizationMonoid Filter

private theorem pcSmall_support_norm_le {F : Type} [Field F] [NumberField F]
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    (∏ p ∈ idealPrimeSupport I, idealNorm p) ≤ idealNorm I := by
  have hd : (∏ p ∈ idealPrimeSupport I, p) ∣ I := by
    have hd' : (normalizedFactors I).dedup.prod ∣ (normalizedFactors I).prod :=
      Multiset.prod_dvd_prod_of_le (Multiset.dedup_le _)
    simpa only [idealPrimeSupport, Finset.prod_eq_multiset_prod, Multiset.map_id',
      Multiset.toFinset_val, Ideal.prod_normalizedFactors_eq_self hI] using hd'
  have hn := Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI))
    (map_dvd Ideal.absNorm hd)
  simpa [idealNorm, map_prod, Nat.cast_prod] using (show
    ((Ideal.absNorm (∏ p ∈ idealPrimeSupport I, p) : ℕ) : ℝ) ≤ (Ideal.absNorm I : ℝ) by exact_mod_cast hn)

private theorem pcSmall_local_bound (C δ ε : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ Q : ℝ, B ≤ Q → 1 ≤ Q → 1 + C * Q ^ (-δ) ≤ Q ^ ε := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hε).eventually
    (eventually_ge_atTop (1 + C)))
  refine ⟨B, fun Q hBQ hQ => ?_⟩
  have hp := Real.rpow_le_one_of_one_le_of_nonpos hQ (by linarith : -δ ≤ 0)
  nlinarith [hB Q hBQ]

theorem fixed_small_prime_subpower
    (F : Type) [Field F] [NumberField F]
    (cS : Ideal (𝓞 F)) (C δ ε : ℝ)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ I : ExteriorIdeal cS,
      (∏ p ∈ idealPrimeSupport I.val,
        (1 + C * (idealNorm p) ^ (-δ))) ≤ K * (idealNorm I.val) ^ ε := by
  obtain ⟨B, hB⟩ := pcSmall_local_bound C δ ε hC hδ hε
  let s : Finset (Ideal (𝓞 F)) := (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌈B⌉₊).toFinset
  let f : Ideal (𝓞 F) → ℝ := fun p => 1 + C * idealNorm p ^ (-δ)
  have hf : ∀ p, 1 ≤ f p := by
    intro p
    dsimp [f]
    have hn : 0 ≤ idealNorm p := by unfold idealNorm; positivity
    have := Real.rpow_nonneg hn (-δ)
    nlinarith
  let K := ∏ p ∈ s, f p
  refine ⟨K, ?_, ?_⟩
  · exact Finset.prod_pos (fun p _ => lt_of_lt_of_le zero_lt_one (hf p))
  · intro I
    have hp : ∀ p ∈ idealPrimeSupport I.val, Prime p := by
      intro p hp
      exact prime_of_normalized_factor p (by
        simpa only [idealPrimeSupport, Multiset.mem_toFinset] using hp)
    have hq : ∀ p ∈ idealPrimeSupport I.val, 1 ≤ idealNorm p := by
      intro p h
      exact le_trans (by norm_num) (idealNorm_prime_ge_two p (hp p h))
    have hs : ∀ p, p ∉ s → B ≤ idealNorm p := by
      intro p h
      have hn : ¬ Ideal.absNorm p ≤ ⌈B⌉₊ := by simpa [s] using h
      have hn' : (⌈B⌉₊ : ℝ) < idealNorm p := by
        unfold idealNorm
        exact_mod_cast (lt_of_not_ge hn)
      exact (Nat.le_ceil B).trans hn'.le
    have hloc : ∀ p ∈ idealPrimeSupport I.val,
        f p ≤ (if p ∈ s then f p else 1) * idealNorm p ^ ε := by
      intro p h
      split_ifs with hh
      · exact le_mul_of_one_le_right (le_trans zero_le_one (hf p))
          (Real.one_le_rpow (hq p h) hε.le)
      · simpa [f] using hB (idealNorm p) (hs p hh) (hq p h)
    have hsmall : (∏ p ∈ idealPrimeSupport I.val, if p ∈ s then f p else 1) ≤ K := by
      rw [Finset.prod_ite]
      simp only [Finset.prod_const_one, mul_one]
      apply Finset.prod_le_prod_of_subset_of_one_le₀
      · intro p h
        exact (Finset.mem_filter.mp h).2
      · intro p _
        exact le_trans zero_le_one (hf p)
      · intro p _ _
        exact hf p
    calc
      (∏ p ∈ idealPrimeSupport I.val, f p) ≤
          ∏ p ∈ idealPrimeSupport I.val, (if p ∈ s then f p else 1) * idealNorm p ^ ε :=
        Finset.prod_le_prod₀ (fun p _ => (le_trans zero_le_one (hf p))) hloc
      _ = (∏ p ∈ idealPrimeSupport I.val, if p ∈ s then f p else 1) *
          (∏ p ∈ idealPrimeSupport I.val, idealNorm p ^ ε) := Finset.prod_mul_distrib
      _ ≤ K * (∏ p ∈ idealPrimeSupport I.val, idealNorm p ^ ε) :=
        mul_le_mul_of_nonneg_right hsmall (Finset.prod_nonneg (fun p h =>
          Real.rpow_nonneg (le_trans zero_le_one (hq p h)) ε))
      _ ≤ K * idealNorm I.val ^ ε := by
        apply mul_le_mul_of_nonneg_left _
          (Finset.prod_nonneg (fun p _ => (le_trans zero_le_one (hf p))))
        rw [Real.finsetProd_rpow _ _ (fun p h => le_trans zero_le_one (hq p h))]
        exact Real.rpow_le_rpow
          (Finset.prod_nonneg (fun p h => le_trans zero_le_one (hq p h)))
          (pcSmall_support_norm_le I.val I.property.1) hε.le

end

end DedekindZetaZeroFree

end
