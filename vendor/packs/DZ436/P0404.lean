-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0422
public import DZ436.P0397
public import DZ436.P0385
public import DZ436.P0394
public import DZ436.P0379
public import DZ436.P0416
public import DZ436.P0309

@[expose] public section

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.CoprimeForms.WeightedGramBound
section







noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.Sieve.GcdTail

open scoped NumberField Classical

private lemma sum_powerset_neg_one_pow_card_C {P : Type*} [DecidableEq P] (A : Finset P) :
    (∑ D ∈ A.powerset, (-1 : ℂ) ^ D.card) = if A = ∅ then 1 else 0 := by
  have h : ((∑ D ∈ A.powerset, (-1 : ℤ) ^ D.card : ℤ) : ℂ) =
      ((if A = ∅ then 1 else 0 : ℤ) : ℂ) := by
    rw [Finset.sum_powerset_neg_one_pow_card]
  rw [Int.cast_sum] at h
  simpa using h

private lemma disjoint_indicator_expansion {P : Type*} [DecidableEq P]
    (ambient S T : Finset P) (hS : S ⊆ ambient) (hT : T ⊆ ambient) :
    (∑ D ∈ ambient.powerset, (-1 : ℂ) ^ D.card *
        (if D ⊆ S ∧ D ⊆ T then 1 else 0)) = if Disjoint S T then 1 else 0 := by
  have hfilter : ambient.powerset.filter (fun D => D ⊆ S ∧ D ⊆ T) = (S ∩ T).powerset := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨_, hDS, hDT⟩ x hx
      exact Finset.mem_inter.mpr ⟨hDS hx, hDT hx⟩
    · intro hD
      exact ⟨fun x hx => hS (Finset.mem_inter.mp (hD hx)).1,
        fun x hx => (Finset.mem_inter.mp (hD hx)).1,
        fun x hx => (Finset.mem_inter.mp (hD hx)).2⟩
  have hsum : (∑ D ∈ ambient.powerset, (-1 : ℂ) ^ D.card *
        (if D ⊆ S ∧ D ⊆ T then 1 else 0))
      = ∑ D ∈ ambient.powerset.filter (fun D => D ⊆ S ∧ D ⊆ T), (-1 : ℂ) ^ D.card := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro D _
    split_ifs <;> simp
  rw [hsum, hfilter, sum_powerset_neg_one_pow_card_C]
  by_cases h : S ∩ T = ∅
  · rw [if_pos h, if_pos (Finset.disjoint_iff_inter_eq_empty.mpr h)]
  · rw [if_neg h, if_neg (fun hd => h (Finset.disjoint_iff_inter_eq_empty.mp hd))]

private lemma sum_comm_three {α β γ M : Type*} [AddCommMonoid M]
    (A : Finset α) (B : Finset β) (C : Finset γ) (f : α → β → γ → M) :
    (∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C, f i j k) = ∑ k ∈ C, ∑ i ∈ A, ∑ j ∈ B, f i j k := by
  calc (∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C, f i j k)
      = ∑ j ∈ B, ∑ i ∈ A, ∑ k ∈ C, f i j k := Finset.sum_comm
    _ = ∑ j ∈ B, ∑ k ∈ C, ∑ i ∈ A, f i j k := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
    _ = ∑ k ∈ C, ∑ j ∈ B, ∑ i ∈ A, f i j k := Finset.sum_comm
    _ = ∑ k ∈ C, ∑ i ∈ A, ∑ j ∈ B, f i j k := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_comm]

private lemma disjoint_expansion_finset {P ι κ : Type*} [DecidableEq P]
    (ambient : Finset P) (S : ι → Finset P) (T : κ → Finset P)
    (U : Finset ι) (V : Finset κ) (z : ι → ℂ) (v : κ → ℂ)
    (hS : ∀ i ∈ U, S i ⊆ ambient) (hT : ∀ j ∈ V, T j ⊆ ambient) :
    (∑ i ∈ U, ∑ j ∈ V, if Disjoint (S i) (T j) then z i * star (v j) else 0) =
      ∑ D ∈ ambient.powerset, (-1 : ℂ) ^ D.card *
        ((∑ i ∈ U, if D ⊆ S i then z i else 0) *
          star (∑ j ∈ V, if D ⊆ T j then v j else 0)) := by
  have hp : ∀ i ∈ U, ∀ j ∈ V,
      (if Disjoint (S i) (T j) then z i * star (v j) else 0) =
        ∑ D ∈ ambient.powerset, (-1 : ℂ) ^ D.card *
          (if D ⊆ S i ∧ D ⊆ T j then z i * star (v j) else 0) := by
    intro i hi j hj
    calc (if Disjoint (S i) (T j) then z i * star (v j) else 0)
        = (if Disjoint (S i) (T j) then (1 : ℂ) else 0) * (z i * star (v j)) := by
          split_ifs <;> simp
      _ = (∑ D ∈ ambient.powerset, (-1 : ℂ) ^ D.card *
            (if D ⊆ S i ∧ D ⊆ T j then 1 else 0)) * (z i * star (v j)) := by
          rw [disjoint_indicator_expansion ambient (S i) (T j) (hS i hi) (hT j hj)]
      _ = ∑ D ∈ ambient.powerset, (-1 : ℂ) ^ D.card *
            (if D ⊆ S i ∧ D ⊆ T j then z i * star (v j) else 0) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro D _
          split_ifs <;> ring
  have hcongr : (∑ i ∈ U, ∑ j ∈ V, if Disjoint (S i) (T j) then z i * star (v j) else 0)
      = ∑ i ∈ U, ∑ j ∈ V, ∑ D ∈ ambient.powerset, (-1 : ℂ) ^ D.card *
          (if D ⊆ S i ∧ D ⊆ T j then z i * star (v j) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact hp i hi j hj
  rw [hcongr, sum_comm_three]
  apply Finset.sum_congr rfl
  intro D _
  have hstar : star (∑ j ∈ V, if D ⊆ T j then v j else 0)
      = ∑ j ∈ V, if D ⊆ T j then star (v j) else 0 := by
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  rw [hstar, Finset.sum_mul_sum]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h1 : D ⊆ S i <;> by_cases h2 : D ⊆ T j <;> simp [h1, h2]

private lemma sup_eq_top_iff_disjoint_normalizedFactors
    {F : Type} [Field F] [NumberField F] {u v : Ideal (𝓞 F)} (hu : u ≠ ⊥) (hv : v ≠ ⊥) :
    u ⊔ v = ⊤ ↔ Disjoint (UniqueFactorizationMonoid.normalizedFactors u).toFinset
      (UniqueFactorizationMonoid.normalizedFactors v).toFinset := by
  constructor
  · intro h
    have hprod : (UniqueFactorizationMonoid.normalizedFactors u ∩
        UniqueFactorizationMonoid.normalizedFactors v).prod = 1 := by
      have h1 := Ideal.sup_eq_prod_inf_factors hu hv
      rw [h, ← Ideal.one_eq_top] at h1
      exact h1.symm
    rw [Finset.disjoint_left]
    intro x hxu hxv
    rw [Multiset.mem_toFinset] at hxu hxv
    have hxmem : x ∈ UniqueFactorizationMonoid.normalizedFactors u ∩
        UniqueFactorizationMonoid.normalizedFactors v := Multiset.mem_inter.mpr ⟨hxu, hxv⟩
    have hdvd : x ∣ (UniqueFactorizationMonoid.normalizedFactors u ∩
        UniqueFactorizationMonoid.normalizedFactors v).prod := Multiset.dvd_prod hxmem
    rw [hprod] at hdvd
    exact (UniqueFactorizationMonoid.prime_of_normalized_factor x hxu).not_isUnit
      (isUnit_of_dvd_one hdvd)
  · intro hd
    rw [Ideal.sup_eq_prod_inf_factors hu hv]
    have hinter : UniqueFactorizationMonoid.normalizedFactors u ∩
        UniqueFactorizationMonoid.normalizedFactors v = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      exact (Finset.disjoint_left.mp hd (Multiset.mem_toFinset.mpr (Multiset.mem_inter.mp hx).1))
        (Multiset.mem_toFinset.mpr (Multiset.mem_inter.mp hx).2)
    rw [hinter, Multiset.prod_zero, Ideal.one_eq_top]

theorem coprime_form_bound
    {F : Type} [Field F] [NumberField F] {R : Type*}
    (rows : Finset R) (cols : Finset (Ideal (𝓞 F)))
    (hcols : ∀ u ∈ cols, u ≠ ⊥)
    (w : R → ℝ) (hw : ∀ r ∈ rows, 0 ≤ w r)
    (A : R → Ideal (𝓞 F) → ℂ)
    (U : ℝ) (hU : 0 ≤ U)
    (henergy : ∀ alpha : Ideal (𝓞 F) → ℂ,
      weightedEnergy rows cols w A alpha ≤ U * ∑ u ∈ cols, ‖alpha u‖ ^ 2)
    (alpha : Ideal (𝓞 F) → ℂ) :
    ‖coprimeForm rows cols w A alpha‖ ≤
      U * ∑ u ∈ cols, primeSupportCost u * ‖alpha u‖ ^ 2 := by
  classical
  set s : Ideal (𝓞 F) → Finset (Ideal (𝓞 F)) :=
    fun u => (UniqueFactorizationMonoid.normalizedFactors u).toFinset with hs
  set ambient : Finset (Ideal (𝓞 F)) := cols.biUnion s with hambient
  have hamb : ∀ u ∈ cols, s u ⊆ ambient := by
    intro u hu
    rw [hambient]
    exact Finset.subset_biUnion_of_mem s hu
  have hdisj : ∀ u ∈ cols, ∀ v ∈ cols, (u ⊔ v = ⊤ ↔ Disjoint (s u) (s v)) := by
    intro u hu v hv
    simpa only [hs] using sup_eq_top_iff_disjoint_normalizedFactors (hcols u hu) (hcols v hv)

  have hinner : ∀ r : R,
      (∑ u ∈ cols, ∑ v ∈ cols,
          if u ⊔ v = ⊤ then (A r u * alpha u) * star (A r v * alpha v) else 0)
      = ∑ D ∈ ambient.powerset, (-1 : ℂ) ^ D.card *
          ((∑ u ∈ cols, A r u * (if D ⊆ s u then alpha u else 0)) *
           star (∑ v ∈ cols, A r v * (if D ⊆ s v then alpha v else 0))) := by
    intro r
    have hb := disjoint_expansion_finset ambient s s cols cols
      (fun u => A r u * alpha u) (fun v => A r v * alpha v) hamb hamb
    have hL : (∑ u ∈ cols, ∑ v ∈ cols,
          if Disjoint (s u) (s v) then (A r u * alpha u) * star (A r v * alpha v) else 0)
        = ∑ u ∈ cols, ∑ v ∈ cols,
          if u ⊔ v = ⊤ then (A r u * alpha u) * star (A r v * alpha v) else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      exact if_congr (hdisj u hu v hv).symm rfl rfl
    have hR : (∑ D ∈ ambient.powerset, (-1 : ℂ) ^ D.card *
          ((∑ u ∈ cols, if D ⊆ s u then A r u * alpha u else 0) *
           star (∑ v ∈ cols, if D ⊆ s v then A r v * alpha v else 0)))
        = ∑ D ∈ ambient.powerset, (-1 : ℂ) ^ D.card *
          ((∑ u ∈ cols, A r u * (if D ⊆ s u then alpha u else 0)) *
           star (∑ v ∈ cols, A r v * (if D ⊆ s v then alpha v else 0))) := by
      apply Finset.sum_congr rfl
      intro D _
      have h1 : (∑ u ∈ cols, if D ⊆ s u then A r u * alpha u else 0)
          = ∑ u ∈ cols, A r u * (if D ⊆ s u then alpha u else 0) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [mul_ite]
        simp
      rw [h1]
    rw [hL] at hb
    rw [hR] at hb
    exact hb
  have hcf : coprimeForm rows cols w A alpha
      = ∑ r ∈ rows, (w r : ℂ) * ∑ D ∈ ambient.powerset, (-1 : ℂ) ^ D.card *
          ((∑ u ∈ cols, A r u * (if D ⊆ s u then alpha u else 0)) *
           star (∑ v ∈ cols, A r v * (if D ⊆ s v then alpha v else 0))) := by
    unfold coprimeForm
    apply Finset.sum_congr rfl
    intro r _
    rw [hinner r]

  have hA : ‖∑ r ∈ rows, (w r : ℂ) * ∑ D ∈ ambient.powerset, (-1 : ℂ) ^ D.card *
        ((∑ u ∈ cols, A r u * (if D ⊆ s u then alpha u else 0)) *
         star (∑ v ∈ cols, A r v * (if D ⊆ s v then alpha v else 0)))‖
      ≤ ∑ r ∈ rows, ∑ D ∈ ambient.powerset,
          w r * ‖∑ u ∈ cols, A r u * (if D ⊆ s u then alpha u else 0)‖ ^ 2 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r hr => ?_))
    rw [norm_mul, Complex.norm_of_nonneg (hw r hr)]
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hw r hr)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun D _ => ?_))
    rw [norm_mul, show ‖(-1 : ℂ) ^ D.card‖ = 1 by simp, one_mul, norm_mul, norm_star,
      pow_two]
  have hB : ∑ r ∈ rows, ∑ D ∈ ambient.powerset,
        w r * ‖∑ u ∈ cols, A r u * (if D ⊆ s u then alpha u else 0)‖ ^ 2
      = ∑ D ∈ ambient.powerset, ∑ r ∈ rows,
        w r * ‖∑ u ∈ cols, A r u * (if D ⊆ s u then alpha u else 0)‖ ^ 2 :=
    Finset.sum_comm

  have hstep2 : ∀ D : Finset (Ideal (𝓞 F)), ∑ r ∈ rows, w r *
        ‖∑ u ∈ cols, A r u * (if D ⊆ s u then alpha u else 0)‖ ^ 2
      ≤ U * ∑ u ∈ cols, ‖(if D ⊆ s u then alpha u else 0)‖ ^ 2 := by
    intro D
    have hb := henergy (fun u => if D ⊆ s u then alpha u else 0)
    simpa only [weightedEnergy] using hb
  have hC : ∑ D ∈ ambient.powerset, ∑ r ∈ rows,
        w r * ‖∑ u ∈ cols, A r u * (if D ⊆ s u then alpha u else 0)‖ ^ 2
      ≤ ∑ D ∈ ambient.powerset, U * ∑ u ∈ cols,
        ‖(if D ⊆ s u then alpha u else 0)‖ ^ 2 :=
    Finset.sum_le_sum (fun D _ => hstep2 D)

  have hcost : ∀ u ∈ cols, (∑ D ∈ ambient.powerset, (if D ⊆ s u then (1 : ℝ) else 0))
      = (2 : ℝ) ^ (s u).card := by
    intro u hu
    rw [Finset.sum_boole]
    have hfil : ambient.powerset.filter (fun D => D ⊆ s u) = (s u).powerset := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨fun x hx => hamb u hu (h hx), h⟩⟩
    rw [hfil, Finset.card_powerset, Nat.cast_pow]
    norm_num
  have hD : ∑ D ∈ ambient.powerset, U * ∑ u ∈ cols,
        ‖(if D ⊆ s u then alpha u else 0)‖ ^ 2
      = U * ∑ u ∈ cols, (2 : ℝ) ^ (s u).card * ‖alpha u‖ ^ 2 := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    have hterm : ∀ D : Finset (Ideal (𝓞 F)),
        ‖(if D ⊆ s u then alpha u else 0)‖ ^ 2
          = (if D ⊆ s u then (1 : ℝ) else 0) * ‖alpha u‖ ^ 2 := by
      intro D
      by_cases h : D ⊆ s u <;> simp [h]
    simp_rw [hterm]
    rw [← Finset.sum_mul, hcost u hu]
  calc ‖coprimeForm rows cols w A alpha‖
      = ‖∑ r ∈ rows, (w r : ℂ) * ∑ D ∈ ambient.powerset, (-1 : ℂ) ^ D.card *
          ((∑ u ∈ cols, A r u * (if D ⊆ s u then alpha u else 0)) *
           star (∑ v ∈ cols, A r v * (if D ⊆ s v then alpha v else 0)))‖ := by
        rw [hcf]
    _ ≤ ∑ r ∈ rows, ∑ D ∈ ambient.powerset,
          w r * ‖∑ u ∈ cols, A r u * (if D ⊆ s u then alpha u else 0)‖ ^ 2 := hA
    _ = ∑ D ∈ ambient.powerset, ∑ r ∈ rows,
          w r * ‖∑ u ∈ cols, A r u * (if D ⊆ s u then alpha u else 0)‖ ^ 2 := hB
    _ ≤ ∑ D ∈ ambient.powerset, U * ∑ u ∈ cols,
          ‖(if D ⊆ s u then alpha u else 0)‖ ^ 2 := hC
    _ = U * ∑ u ∈ cols, (2 : ℝ) ^ (s u).card * ‖alpha u‖ ^ 2 := hD
    _ = U * ∑ u ∈ cols, primeSupportCost u * ‖alpha u‖ ^ 2 := by
        simp only [primeSupportCost, hs]

end DedekindZetaZeroFree.LargeSieve.Sieve.GcdTail

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.BoundaryTerms.PrefixOperatorsAndIncidenceEnergy
section











section

noncomputable section
open scoped NumberField Classical NNReal
namespace DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryPrefix
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}

theorem core_prefix_operator
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : NormalizedFamilyData Q) :
    ∃ H : ℝ, 1 ≤ H ∧
      ∀ X N : ℝ, 1 ≤ X → 1 ≤ N →
      ∀ R S : Finset (Ideal (𝓞 F)),
        R ⊆ idealAdmissibleFinset F D.bad X →
        S ⊆ idealAdmissibleFinset F D.bad (2 * N) →
      ∀ z : Ideal (𝓞 F) → ℂ,
        (∑ a ∈ R, ‖∑ u ∈ S, z u * (Q.χ u) a‖ ^ 2) ≤
          H * MainBoundaryBound.shellPrefixEnvelope F c Q X N *
            ∑ u ∈ S, ‖z u‖ ^ 2 := by
  obtain ⟨H, hH, hbound⟩ := core_prefix_operator_bound Q D
  refine ⟨max 1 H, le_max_left _ _, ?_⟩
  intro X N hX hN R S hR hS z
  have henv : 0 ≤ MainBoundaryBound.shellPrefixEnvelope F c Q X N := by
    unfold MainBoundaryBound.shellPrefixEnvelope
    have hsum : 0 ≤ ∑ i ∈ Finset.range (Vendor.dyadicLength X),
        ∑ j ∈ Finset.range (Vendor.dyadicLength (2 * N)),
          B1 F c Q ((2 : ℝ) ^ j) ((2 : ℝ) ^ i) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => B1_nonneg Q _ _
    positivity
  calc
    _ ≤ H * MainBoundaryBound.shellPrefixEnvelope F c Q X N *
        ∑ u ∈ S, ‖z u‖ ^ 2 := hbound X N hX hN R S hR hS z
    _ ≤ max 1 H * MainBoundaryBound.shellPrefixEnvelope F c Q X N *
        ∑ u ∈ S, ‖z u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) henv)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryPrefix

end

end

section

noncomputable section
open scoped NumberField Classical NNReal
namespace DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryPrefix
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}

private lemma density_interval (a : Ideal (𝓞 F)) :
    0 ≤ Vendor.CutoffDifference.density (MainBoundaryBound.idealSize F) a ∧
    Vendor.CutoffDifference.density (MainBoundaryBound.idealSize F) a ≤ 1 := by
  have hp : ∀ p ∈ (UniqueFactorizationMonoid.factors a).toFinset,
      (1 : ℝ) ≤ (Ideal.absNorm p : ℝ) := by
    intro p hp
    have hp' := UniqueFactorizationMonoid.prime_of_factor p (Multiset.mem_toFinset.mp hp)
    have hp0 : p ≠ ⊥ := hp'.ne_zero
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by simpa [Ideal.absNorm_eq_zero_iff] using hp0)
  have he : ∀ p ∈ (UniqueFactorizationMonoid.factors a).toFinset,
      0 ≤ 1 - 1 / ((MainBoundaryBound.idealSize F) p : ℝ) ∧
      1 - 1 / ((MainBoundaryBound.idealSize F) p : ℝ) ≤ 1 := by
    intro p hpMem
    have hp1 := hp p hpMem
    change 0 ≤ 1 - 1 / (Ideal.absNorm p : ℝ) ∧
      1 - 1 / (Ideal.absNorm p : ℝ) ≤ 1
    constructor
    · have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp1
      simp only [one_div_one, ← one_div] at this
      linarith
    · have : 0 ≤ 1 / (Ideal.absNorm p : ℝ) := by positivity
      linarith
  constructor
  · exact Finset.prod_nonneg (fun p hp => (he p hp).1)
  · exact (Finset.prod_le_prod₀ (fun p hp => (he p hp).1)
      (fun p hp => (he p hp).2)).trans (by simp)

private lemma density_mul (a b : Ideal (𝓞 F)) (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (hab : a ⊔ b = ⊤) :
    Vendor.CutoffDifference.density (MainBoundaryBound.idealSize F) (a * b) =
      Vendor.CutoffDifference.density (MainBoundaryBound.idealSize F) a *
      Vendor.CutoffDifference.density (MainBoundaryBound.idealSize F) b := by
  classical
  have hprod : UniqueFactorizationMonoid.factors (a * b) =
      UniqueFactorizationMonoid.factors a + UniqueFactorizationMonoid.factors b := by
    simp only [UniqueFactorizationMonoid.factors_eq_normalizedFactors]
    exact UniqueFactorizationMonoid.normalizedFactors_mul ha hb
  simp only [Vendor.CutoffDifference.density, hprod, Multiset.toFinset_add]
  apply Finset.prod_union
  rw [Finset.disjoint_left]
  intro p hp hq
  have hpa : p ∣ a := UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toFinset.mp hp)
  have hpb : p ∣ b := UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toFinset.mp hq)
  have hpab : p ∣ a ⊔ b := Ideal.dvd_iff_le.mpr
    (sup_le (Ideal.dvd_iff_le.mp hpa) (Ideal.dvd_iff_le.mp hpb))
  rw [hab, ← Ideal.one_eq_top] at hpab
  exact (UniqueFactorizationMonoid.prime_of_factor p (Multiset.mem_toFinset.mp hp)).not_isUnit
    (isUnit_of_dvd_one hpab)

private lemma coprime_rows_bound (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (R S : Finset (Ideal (𝓞 F))) (hS : ∀ u ∈ S, u ≠ ⊥)
    (U : ℝ) (hU : 0 ≤ U)
    (hop : ∀ z : Ideal (𝓞 F) → ℂ,
      (∑ a ∈ R, ‖∑ u ∈ S, z u * (Q.χ u) a‖ ^ 2) ≤ U * ∑ u ∈ S, ‖z u‖ ^ 2)
    (z : Ideal (𝓞 F) → ℂ) :
    (∑ a ∈ R, ‖∑ u ∈ S, ∑ v ∈ S, if u ⊔ v = ⊤ then
      z u * star (z v) * (Q.χ u) a * star ((Q.χ v) a) else 0‖) ≤
      U * ∑ u ∈ S, GcdTail.primeSupportCost u * ‖z u‖ ^ 2 := by
  have hm : ∀ e ∈ ({⊤} : Finset (Ideal (𝓞 F))), ∀ z : Ideal (𝓞 F) → ℂ,
      (∑ a ∈ R, ‖∑ u ∈ S, if e ∣ u then z u * (Q.χ u) a else 0‖ ^ 2) ≤
        U * ∑ u ∈ S, ‖z u‖ ^ 2 := by
    intro e he z
    have he' : e = ⊤ := Finset.mem_singleton.mp he
    subst e
    simpa only [← Ideal.one_eq_top, one_dvd, if_true] using hop z
  have h := DivisorSeparation.rectangle_operator_bound Q {⊤} {⊤} R S S
    hS hS U U hU hU hm hm z z
  simp only [DivisorSeparation.idealDivisorRectangle, Finset.sum_singleton,
    Finset.card_singleton, Nat.cast_one, one_mul, ← Ideal.one_eq_top, one_dvd,
    and_true, Finset.filter_true_of_mem, mul_one] at h
  simp only [Finset.filter_singleton, one_dvd, if_true, Finset.card_singleton,
    Nat.cast_one, mul_one, Ideal.one_eq_top] at h
  have htopdvd : ∀ u : Ideal (𝓞 F), (⊤ : Ideal (𝓞 F)) ∣ u := by
    intro u
    exact Ideal.dvd_iff_le.mpr le_top
  simp only [htopdvd, if_true, Finset.card_singleton, Nat.cast_one, mul_one] at h
  change (∑ a ∈ R, ‖∑ u ∈ S, ∑ v ∈ S, if u ⊔ v = ⊤ then
      z u * star (z v) * (Q.χ u) a * star ((Q.χ v) a) else 0‖) ^ 2 ≤
      U * U * (∑ u ∈ S, GcdTail.primeSupportCost u * ‖z u‖ ^ 2) *
        (∑ u ∈ S, GcdTail.primeSupportCost u * ‖z u‖ ^ 2) at h
  have h0 : 0 ≤ ∑ u ∈ S, GcdTail.primeSupportCost u * ‖z u‖ ^ 2 := by
    unfold GcdTail.primeSupportCost
    positivity
  have hsq : (∑ a ∈ R, ‖∑ u ∈ S, ∑ v ∈ S, if u ⊔ v = ⊤ then
      z u * star (z v) * (Q.χ u) a * star ((Q.χ v) a) else 0‖) ^ 2 ≤
      (U * ∑ u ∈ S, GcdTail.primeSupportCost u * ‖z u‖ ^ 2) ^ 2 := by
    calc _ ≤ _ := h
         _ = _ := by ring
  exact (sq_le_sq₀ (by positivity) (mul_nonneg hU h0)).mp hsq

private lemma nonunit_rows_bound (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (R S : Finset (Ideal (𝓞 F))) (hS : ∀ u ∈ S, u ≠ ⊥)
    (U : ℝ) (hU : 0 ≤ U)
    (hop : ∀ z : Ideal (𝓞 F) → ℂ,
      (∑ a ∈ R, ‖∑ u ∈ S, z u * (Q.χ u) a‖ ^ 2) ≤ U * ∑ u ∈ S, ‖z u‖ ^ 2)
    (z : Ideal (𝓞 F) → ℂ) :
    (∑ a ∈ R, ‖∑ u ∈ S, ∑ v ∈ S, if u ⊔ v = ⊤ ∧ u * v ≠ ⊤ then
      z u * star (z v) * (Q.χ u) a * star ((Q.χ v) a) else 0‖) ≤
      2 * U * ∑ u ∈ S, GcdTail.primeSupportCost u * ‖z u‖ ^ 2 := by
  classical
  let z0 : Ideal (𝓞 F) → ℂ := fun u => if u = ⊤ then z u else 0
  have heq : ∀ a : Ideal (𝓞 F),
    (∑ u ∈ S, ∑ v ∈ S, if u ⊔ v = ⊤ ∧ u * v ≠ ⊤ then
      z u * star (z v) * (Q.χ u) a * star ((Q.χ v) a) else 0) =
    (∑ u ∈ S, ∑ v ∈ S, if u ⊔ v = ⊤ then
      z u * star (z v) * (Q.χ u) a * star ((Q.χ v) a) else 0) -
    (∑ u ∈ S, z0 u * (Q.χ u) a) * star (∑ u ∈ S, z0 u * (Q.χ u) a) := by
    intro a
    rw [star_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    have ht : u * v = ⊤ ↔ u = ⊤ ∧ v = ⊤ := by
      constructor
      · intro h
        exact ⟨top_le_iff.mp (h ▸ Ideal.mul_le_left),
          top_le_iff.mp (h ▸ Ideal.mul_le_right)⟩
      · rintro ⟨rfl, rfl⟩
        simp
    by_cases hu1 : u = ⊤ <;> by_cases hv1 : v = ⊤
    · subst u; subst v
      simp [z0, star_mul, mul_assoc, mul_left_comm, mul_comm]
    · simp [z0, hu1, hv1, ht, star_mul]
    · simp [z0, hu1, hv1, ht, star_mul]
    · simp [z0, hu1, hv1, ht, star_mul]
  have henergy : (∑ u ∈ S, ‖z0 u‖ ^ 2) ≤
      ∑ u ∈ S, GcdTail.primeSupportCost u * ‖z u‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro u hu
    have hcost : 1 ≤ GcdTail.primeSupportCost u := by
      unfold GcdTail.primeSupportCost
      exact one_le_pow₀ (by norm_num)
    by_cases h : u = ⊤
    · simp only [z0, if_pos h]
      exact le_mul_of_one_le_left (sq_nonneg _) hcost
    · simp only [z0, if_neg h, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      positivity
  calc (∑ a ∈ R, ‖∑ u ∈ S, ∑ v ∈ S, if u ⊔ v = ⊤ ∧ u * v ≠ ⊤ then
      z u * star (z v) * (Q.χ u) a * star ((Q.χ v) a) else 0‖)
      ≤ (∑ a ∈ R, ‖∑ u ∈ S, ∑ v ∈ S, if u ⊔ v = ⊤ then
        z u * star (z v) * (Q.χ u) a * star ((Q.χ v) a) else 0‖) +
        (∑ a ∈ R, ‖∑ u ∈ S, z0 u * (Q.χ u) a‖ ^ 2) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro a ha
        rw [heq]
        simpa only [norm_mul, norm_star, pow_two] using norm_sub_le
          (∑ u ∈ S, ∑ v ∈ S, if u ⊔ v = ⊤ then
          z u * star (z v) * (Q.χ u) a * star ((Q.χ v) a) else 0)
          ((∑ u ∈ S, z0 u * (Q.χ u) a) * star (∑ u ∈ S, z0 u * (Q.χ u) a))
    _ ≤ U * (∑ u ∈ S, GcdTail.primeSupportCost u * ‖z u‖ ^ 2) +
        U * (∑ u ∈ S, GcdTail.primeSupportCost u * ‖z u‖ ^ 2) :=
      add_le_add (coprime_rows_bound Q R S hS U hU hop z)
        ((hop z0).trans (mul_le_mul_of_nonneg_left henergy hU))
    _ = _ := by ring

theorem density_rows_of_operator
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : NormalizedFamilyData Q)
    (X N : ℝ) (hX : 1 ≤ X) (hN : 1 ≤ N)
    (d : Ideal (𝓞 F)) (hd : Squarefree d) (hdb : d ⊔ D.bad = ⊤)
    (g : Q.G) (U : ℝ) (hU : 1 ≤ U)
    (hop : ∀ z : Ideal (𝓞 F) → ℂ,
      (∑ a ∈ idealAdmissibleFinset F D.bad X,
        ‖∑ u ∈ MainBoundaryBound.quotientColumns Q D.bad d N g,
          z u * (Q.χ u) a‖ ^ 2) ≤
        U * ∑ u ∈ MainBoundaryBound.quotientColumns Q D.bad d N g, ‖z u‖ ^ 2)
    (lam : Ideal (𝓞 F) → ℂ) :
    MainBoundaryBound.squarefreeRows Q D.bad d X N g lam ≤
      2 * ((Vendor.CutoffDifference.divisors d).card : ℝ) * U *
        ∑ u ∈ MainBoundaryBound.quotientColumns Q D.bad d N g,
          GcdTail.primeSupportCost u * ‖lam (d * u)‖ ^ 2 := by
  classical
  let R := idealAdmissibleFinset F D.bad X
  let S := MainBoundaryBound.quotientColumns Q D.bad d N g
  let rho := fun u : Ideal (𝓞 F) =>
    Vendor.CutoffDifference.density (MainBoundaryBound.idealSize F) u
  have hSdata : ∀ u ∈ S, Squarefree u ∧ u ⊔ D.bad = ⊤ := by
    intro u hu
    exact ⟨((mem_idealAdmissibleFinset F D.bad _ u).mp (Finset.mem_filter.mp hu).1).1,
      ((mem_idealAdmissibleFinset F D.bad _ u).mp (Finset.mem_filter.mp hu).1).2.1⟩
  have hSne : ∀ u ∈ S, u ≠ ⊥ := by
    intro u hu
    exact (hSdata u hu).1.ne_zero
  have hSc : ∀ u ∈ S, u ⊔ c = ⊤ := by
    intro u hu
    exact eq_top_iff.mpr ((hSdata u hu).2 ▸
      sup_le_sup_left (Ideal.le_of_dvd D.original_dvd_bad) u)
  have hU0 : 0 ≤ U := by linarith
  let beta := fun (t u : Ideal (𝓞 F)) => lam (d * u) * (rho u : ℂ) * (Q.χ u) (t ^ 2)
  have hbeta : ∀ t, ∀ u ∈ S, ‖beta t u‖ ≤ ‖lam (d * u)‖ := by
    intro t u hu
    have hr : 0 ≤ rho u ∧ rho u ≤ 1 := density_interval u
    have hc := DedekindZetaZeroFree.LargeSieve.quadraticFamily_norm_le_one Q (hSdata u hu).1 (hSc u hu) (t ^ 2)
    simp only [beta, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
    calc ‖lam (d * u)‖ * rho u * ‖(Q.χ u) (t ^ 2)‖ ≤
          ‖lam (d * u)‖ * rho u :=
        mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hr.1) hc
      _ ≤ ‖lam (d * u)‖ := mul_le_of_le_one_right (norm_nonneg _) hr.2
  have hpair : ∀ t a, ∀ u ∈ S, ∀ v ∈ S, u ⊔ v = ⊤ →
      lam (d * u) * star (lam (d * v)) * (rho (D.bad * u * v) : ℂ) *
        MainBoundaryBound.pairCharacter Q u v (a * t ^ 2) =
      (rho D.bad : ℂ) *
        (beta t u * star (beta t v) * (Q.χ u) a * star ((Q.χ v) a)) := by
    intro t a u hu v hv huv
    have hqu : D.bad ⊔ u = ⊤ := by simpa [sup_comm] using (hSdata u hu).2
    have hqv : D.bad ⊔ v = ⊤ := by simpa [sup_comm] using (hSdata v hv).2
    have hquv : D.bad * u ⊔ v = ⊤ := by
      rw [sup_comm, Ideal.sup_mul_eq_of_coprime_left (hSdata v hv).2]
      simpa [sup_comm] using huv
    have hf : rho (D.bad * u * v) = rho D.bad * rho u * rho v := by
      dsimp only [rho]
      rw [density_mul (D.bad * u) v (mul_ne_zero D.bad_ne_bot (hSne u hu)) (hSne v hv) hquv,
        density_mul D.bad u D.bad_ne_bot (hSne u hu) hqu]
    change lam (d * u) * star (lam (d * v)) * (rho (D.bad * u * v) : ℂ) *
      ((Q.χ u) (a * t ^ 2) * star ((Q.χ v) (a * t ^ 2))) = _
    simp only [hf, MainBoundaryBound.pairCharacter, MonoidHom.coe_mk,
      MonoidHom.coe_coe, (Q.χ u).map_mul', (Q.χ v).map_mul', beta,
      star_mul, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hrow : ∀ t a,
      MainBoundaryBound.densityRow Q D.bad d N g lam (a * t ^ 2) =
      (rho D.bad : ℂ) * (∑ u ∈ S, ∑ v ∈ S,
        if u ⊔ v = ⊤ ∧ u * v ≠ ⊤ then
          beta t u * star (beta t v) * (Q.χ u) a * star ((Q.χ v) a) else 0) := by
    intro t a
    unfold MainBoundaryBound.densityRow
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases h : u ⊔ v = ⊤ ∧ u * v ≠ ⊤
    · simp only [if_pos h]
      exact hpair t a u hu v hv h.1
    · simp only [if_neg h, mul_zero]
  have hweighted : ∀ t,
      (∑ u ∈ S, GcdTail.primeSupportCost u * ‖beta t u‖ ^ 2) ≤
      ∑ u ∈ S, GcdTail.primeSupportCost u * ‖lam (d * u)‖ ^ 2 := by
    intro t
    apply Finset.sum_le_sum
    intro u hu
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hbeta t u hu) 2) (by
        unfold GcdTail.primeSupportCost; positivity)
  have hfixed : ∀ t,
      (∑ a ∈ R, ‖MainBoundaryBound.densityRow Q D.bad d N g lam (a * t ^ 2)‖) ≤
      2 * U * ∑ u ∈ S, GcdTail.primeSupportCost u * ‖lam (d * u)‖ ^ 2 := by
    intro t
    calc (∑ a ∈ R, ‖MainBoundaryBound.densityRow Q D.bad d N g lam (a * t ^ 2)‖)
        ≤ (∑ a ∈ R, ‖∑ u ∈ S, ∑ v ∈ S,
        if u ⊔ v = ⊤ ∧ u * v ≠ ⊤ then
          beta t u * star (beta t v) * (Q.χ u) a * star ((Q.χ v) a) else 0‖) := by
          apply Finset.sum_le_sum
          intro a ha
          rw [hrow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (show 0 ≤ rho D.bad from (density_interval D.bad).1)]
          exact mul_le_of_le_one_left (norm_nonneg _) (density_interval D.bad).2
      _ ≤ 2 * U * ∑ u ∈ S, GcdTail.primeSupportCost u * ‖beta t u‖ ^ 2 :=
        nonunit_rows_bound Q R S hSne U hU0 hop (beta t)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hweighted t) (by positivity)
  unfold MainBoundaryBound.squarefreeRows
  calc _ ≤ ∑ t ∈ Vendor.CutoffDifference.divisors d,
      2 * U * ∑ u ∈ S, GcdTail.primeSupportCost u * ‖lam (d * u)‖ ^ 2 :=
        Finset.sum_le_sum (fun t ht => hfixed t)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryPrefix

end

end

section

noncomputable section
open scoped NumberField Classical NNReal
namespace DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryPrefix
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}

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

private lemma cutoff_divisors_le_count (d : Ideal (𝓞 F)) (hd0 : d ≠ ⊥) :
    ((Vendor.CutoffDifference.divisors d).card : ℝ) ≤ (DedekindZetaZeroFree.LargeSieve.idealDivisorCount d : ℝ) := by
  have hsub : Vendor.CutoffDifference.divisors d ⊆ DedekindZetaZeroFree.LargeSieve.idealDivisors d := by
    intro t ht
    rw [DedekindZetaZeroFree.LargeSieve.mem_idealDivisors hd0]
    unfold Vendor.CutoffDifference.divisors at ht
    rw [if_neg (by simpa using hd0 : d ≠ 0)] at ht
    simp only [Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_powerset] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    have heq : (UniqueFactorizationMonoid.factors d).prod = d :=
      associated_iff_eq.mp (UniqueFactorizationMonoid.factors_prod hd0)
    exact heq ▸ Multiset.prod_dvd_prod_of_le hs
  exact_mod_cast Finset.card_le_card hsub

theorem quotient_incidence_energy
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ N : ℝ, 1 ≤ N →
      ∀ q d : Ideal (𝓞 F), Squarefree d →
      ∀ g : Q.G, ∀ lam : Ideal (𝓞 F) → ℂ,
        ((Vendor.CutoffDifference.divisors d).card : ℝ) ^ 3 *
          (∑ u ∈ MainBoundaryBound.quotientColumns Q q d N g,
            GcdTail.primeSupportCost u * ‖lam (d * u)‖ ^ 2) ≤
          C * (N * (Ideal.absNorm d : ℝ)) ^ η * energy F c N lam := by
  intro η hη
  have he : 0 < η / 3 := by linarith
  obtain ⟨A, hA, hcnt⟩ := DedekindZetaZeroFree.LargeSieve.ideal_divisor_count_le_rpow F (η / 3) he
  obtain ⟨B, hB, hcntB⟩ := DedekindZetaZeroFree.LargeSieve.ideal_divisor_count_le_rpow F η hη
  refine ⟨A ^ 3 * B * 2 ^ η, by positivity, ?_⟩
  intro N hN q d hd g lam
  have hd0 : d ≠ ⊥ := by simpa using hd.ne_zero
  have hn0 : 0 < (Ideal.absNorm d : ℝ) := by
    have h : Ideal.absNorm d ≠ 0 := fun h => hd0 (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast Nat.pos_of_ne_zero h
  have hn1 : (1 : ℝ) ≤ (Ideal.absNorm d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (fun h => hd0 (Ideal.absNorm_eq_zero_iff.mp h))
  have hτ : ((Vendor.CutoffDifference.divisors d).card : ℝ) ^ 3 ≤
      A ^ 3 * (Ideal.absNorm d : ℝ) ^ η := by
    have hh := (cutoff_divisors_le_count d hd0).trans (hcnt d)
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hh 3
    rw [mul_pow] at hp
    have heq : ((Ideal.absNorm d : ℝ) ^ (η / 3)) ^ 3 = (Ideal.absNorm d : ℝ) ^ η := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      congr 1
      norm_num
    rwa [heq] at hp
  have hcols : ∀ u ∈ MainBoundaryBound.quotientColumns Q q d N g,
      u ≠ ⊥ ∧ (Ideal.absNorm u : ℝ) ≤ 2 * N ∧ d * u ∈ paperShell F c N := by
    intro u hu
    obtain ⟨hbase, hdu, hshell, hclass⟩ := Finset.mem_filter.mp hu
    obtain ⟨hsf, hcop, hnorm⟩ := (mem_idealAdmissibleFinset _ _ _ _).mp hbase
    exact ⟨by simpa using hsf.ne_zero, hnorm.trans (div_le_self (by linarith) hn1), hshell⟩
  have hcost : ∀ u ∈ MainBoundaryBound.quotientColumns Q q d N g,
      GcdTail.primeSupportCost u ≤ B * (2 * N) ^ η := by
    intro u hu
    exact (primeSupportCost_le_divisorCount u (hcols u hu).1).trans
      ((hcntB u).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (hcols u hu).2.1 hη.le)
        (by linarith)))
  have henergy : (∑ u ∈ MainBoundaryBound.quotientColumns Q q d N g,
      ‖lam (d * u)‖ ^ 2) ≤ energy F c N lam := by
    apply Finset.sum_le_sum_of_injOn (fun u => d * u)
    · intro u _ v _ huv
      exact mul_left_cancel₀ (by simpa using hd0 : d ≠ 0) huv
    · intro b hb
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
      exact (hcols u hu).2.2
    · intro u hu
      exact le_rfl
    · intro b _ _
      exact sq_nonneg _
  have hw : (∑ u ∈ MainBoundaryBound.quotientColumns Q q d N g,
      GcdTail.primeSupportCost u * ‖lam (d * u)‖ ^ 2) ≤
      B * (2 * N) ^ η * energy F c N lam := by
    calc _ ≤ ∑ u ∈ MainBoundaryBound.quotientColumns Q q d N g,
          (B * (2 * N) ^ η) * ‖lam (d * u)‖ ^ 2 :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (hcost u hu) (sq_nonneg _)
      _ = B * (2 * N) ^ η * ∑ u ∈ MainBoundaryBound.quotientColumns Q q d N g,
          ‖lam (d * u)‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left henergy (by positivity)
  have hp : (Ideal.absNorm d : ℝ) ^ η * (2 * N) ^ η =
      2 ^ η * (N * (Ideal.absNorm d : ℝ)) ^ η := by
    rw [Real.mul_rpow (by norm_num) (by linarith : (0 : ℝ) ≤ N),
      Real.mul_rpow (by linarith : (0 : ℝ) ≤ N) hn0.le]
    ring
  calc _ ≤ (A ^ 3 * (Ideal.absNorm d : ℝ) ^ η) *
        (B * (2 * N) ^ η * energy F c N lam) :=
      mul_le_mul hτ hw (Finset.sum_nonneg fun _ _ => by unfold GcdTail.primeSupportCost; positivity)
        (by positivity)
    _ = (A ^ 3 * B) * ((Ideal.absNorm d : ℝ) ^ η * (2 * N) ^ η) *
        energy F c N lam := by ring
    _ = _ := by rw [hp]; ring

end DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryPrefix

end

end

section

noncomputable section
open scoped NumberField Classical NNReal
namespace DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryBound
variable {F : Type} [Field F] [NumberField F]
variable {c : Ideal (𝓞 F)}

theorem squarefree_rows_le_prefix
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : NormalizedFamilyData Q) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ X N : ℝ, 1 ≤ X → 1 ≤ N →
      ∀ d : Ideal (𝓞 F), Squarefree d → d ⊔ D.bad = ⊤ →
        (Ideal.absNorm d : ℝ) ≤ 2 * N →
      ∀ g : Q.G, ∀ lam : Ideal (𝓞 F) → ℂ,
        ((Vendor.CutoffDifference.divisors d).card : ℝ) ^ 2 *
          squarefreeRows Q D.bad d X N g lam ≤
          C * (X * N * (Ideal.absNorm d : ℝ)) ^ η *
            shellPrefixEnvelope F c Q X N * energy F c N lam := by
  intro η hη
  obtain ⟨H, hH, hop⟩ := MainBoundaryPrefix.core_prefix_operator Q D
  obtain ⟨C, hC, hinc⟩ := MainBoundaryPrefix.quotient_incidence_energy Q η hη
  refine ⟨2 * H * C, by positivity, ?_⟩
  intro X N hX hN d hd hdb hdn g lam
  have henv1 : 1 ≤ shellPrefixEnvelope F c Q X N := by
    have hsum : 0 ≤ ∑ i ∈ Finset.range (Vendor.dyadicLength X),
        ∑ j ∈ Finset.range (Vendor.dyadicLength (2 * N)),
          B1 F c Q ((2 : ℝ) ^ j) ((2 : ℝ) ^ i) :=
      Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => B1_nonneg Q _ _
    unfold shellPrefixEnvelope
    have hc : (1 : ℝ) ≤ ((Vendor.dyadicLength (2 * N) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _))
    have hb : 1 ≤ 1 + X + N + ∑ i ∈ Finset.range (Vendor.dyadicLength X),
        ∑ j ∈ Finset.range (Vendor.dyadicLength (2 * N)),
          B1 F c Q ((2 : ℝ) ^ j) ((2 : ℝ) ^ i) := by linarith
    nlinarith
  have hU : 1 ≤ H * shellPrefixEnvelope F c Q X N := by nlinarith
  have hd0 : d ≠ ⊥ := by simpa using hd.ne_zero
  have hn1 : (1 : ℝ) ≤ (Ideal.absNorm d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (fun h => hd0 (Ideal.absNorm_eq_zero_iff.mp h))
  have hcols : quotientColumns Q D.bad d N g ⊆ idealAdmissibleFinset F D.bad (2 * N) := by
    intro u hu
    obtain ⟨hsf, hcop, hn⟩ :=
      (mem_idealAdmissibleFinset F D.bad (2 * N / (Ideal.absNorm d : ℝ)) u).mp
        (Finset.mem_filter.mp hu).1
    exact (mem_idealAdmissibleFinset F D.bad (2 * N) u).mpr
      ⟨hsf, hcop, hn.trans (div_le_self (by linarith) hn1)⟩
  have hr := MainBoundaryPrefix.density_rows_of_operator Q D X N hX hN d hd hdb g
    (H * shellPrefixEnvelope F c Q X N) hU
    (fun z => hop X N hX hN _ _ (Finset.Subset.refl _) hcols z) lam
  have hi := hinc N hN D.bad d hd g lam
  have he : 0 ≤ shellPrefixEnvelope F c Q X N := le_trans zero_le_one henv1
  have hp : (N * (Ideal.absNorm d : ℝ)) ^ η ≤
      (X * N * (Ideal.absNorm d : ℝ)) ^ η := by
    apply Real.rpow_le_rpow (by positivity) _ hη.le
    calc N * (Ideal.absNorm d : ℝ) = 1 * (N * (Ideal.absNorm d : ℝ)) := by ring
      _ ≤ X * (N * (Ideal.absNorm d : ℝ)) :=
        mul_le_mul_of_nonneg_right hX (by positivity)
      _ = _ := by ring
  have henergy : 0 ≤ energy F c N lam := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    ((Vendor.CutoffDifference.divisors d).card : ℝ) ^ 2 *
        squarefreeRows Q D.bad d X N g lam
      ≤ ((Vendor.CutoffDifference.divisors d).card : ℝ) ^ 2 *
          (2 * ((Vendor.CutoffDifference.divisors d).card : ℝ) *
            (H * shellPrefixEnvelope F c Q X N) *
            ∑ u ∈ quotientColumns Q D.bad d N g,
              GcdTail.primeSupportCost u * ‖lam (d * u)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hr (sq_nonneg _)
    _ = (2 * H * shellPrefixEnvelope F c Q X N) *
        (((Vendor.CutoffDifference.divisors d).card : ℝ) ^ 3 *
          ∑ u ∈ quotientColumns Q D.bad d N g,
            GcdTail.primeSupportCost u * ‖lam (d * u)‖ ^ 2) := by ring
    _ ≤ (2 * H * shellPrefixEnvelope F c Q X N) *
        (C * (N * (Ideal.absNorm d : ℝ)) ^ η * energy F c N lam) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ (2 * H * shellPrefixEnvelope F c Q X N) *
        (C * (X * N * (Ideal.absNorm d : ℝ)) ^ η * energy F c N lam) := by
      gcongr
    _ = _ := by ring

end DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryBound

end

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.GcdTailAndMaskedShellBounds
section










section

noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.Sieve.GcdTail

open scoped NumberField Classical

private theorem quotient_mem {F : Type} [Field F] [NumberField F]
    {c d u : Ideal (𝓞 F)} {N : ℝ} (hd : d ≠ ⊥)
    (h : d * u ∈ paperShell F c N) :
    u ∈ paperShell F c (N / (Ideal.absNorm d : ℝ)) := by
  obtain ⟨hs, hc, hl, hr⟩ := (mem_paperShell F c N _).mp h
  have hpos : 0 < (Ideal.absNorm d : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hd)
  have hnorm : (Ideal.absNorm (d * u) : ℝ) =
      (Ideal.absNorm d : ℝ) * (Ideal.absNorm u : ℝ) := by
    rw [map_mul, Nat.cast_mul]
  refine (mem_paperShell F c _ _).mpr ⟨hs.squarefree_of_dvd (dvd_mul_left u d), ?_, ?_, ?_⟩
  · exact top_unique (hc.symm.trans_le (sup_le_sup_right Ideal.mul_le_right c))
  · exact (div_lt_iff₀' hpos).mpr (hnorm ▸ hl)
  · rw [← mul_div_assoc]
    exact (le_div_iff₀ hpos).mpr (by rw [mul_comm]; exact hnorm ▸ hr)

private theorem divisor_sum {F : Type} [Field F] [NumberField F]
    {Z : Type*} [AddCommMonoid Z] (c d : Ideal (𝓞 F)) (N : ℝ) (hd : d ≠ ⊥)
    (f : Ideal (𝓞 F) → Z) :
    (∑ b ∈ paperShell F c N, if d ∣ b then f b else 0) =
      ∑ u ∈ paperShell F c (N / (Ideal.absNorm d : ℝ)),
        if d * u ∈ paperShell F c N then f (d * u) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply (Finset.sum_bij (i := fun u _ => d * u) ?_ ?_ ?_ ?_).symm
  · intro u hu
    obtain ⟨hu, hp⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hp, dvd_mul_right d u⟩
  · intro u hu v hv he
    exact mul_left_cancel₀ hd he
  · intro b hb
    obtain ⟨hb, u, rfl⟩ := Finset.mem_filter.mp hb
    exact ⟨u, Finset.mem_filter.mpr ⟨quotient_mem hd hb, hb⟩, rfl⟩
  · intros; rfl

private theorem divisor_sum_of_support {F : Type} [Field F] [NumberField F]
    {Z : Type*} [AddCommMonoid Z] (c d : Ideal (𝓞 F)) (N : ℝ) (hd : d ≠ ⊥)
    (f : Ideal (𝓞 F) → Z) (hf : ∀ b, ¬ d ∣ b → f b = 0) :
    (∑ b ∈ paperShell F c N, f b) =
      ∑ u ∈ paperShell F c (N / (Ideal.absNorm d : ℝ)),
        if d * u ∈ paperShell F c N then f (d * u) else 0 := by
  convert divisor_sum c d N hd f using 1
  apply Finset.sum_congr rfl
  intro b hb
  by_cases h : d ∣ b
  · simp [h]
  · simp [h, hf b h]

private theorem divisor_pair_sum {F : Type} [Field F] [NumberField F]
    {Z : Type*} [AddCommMonoid Z] (c d : Ideal (𝓞 F)) (N : ℝ) (hd : d ≠ ⊥)
    (f : Ideal (𝓞 F) → Ideal (𝓞 F) → Z)
    (hf : ∀ b1 b2, ¬ d ∣ b1 ∨ ¬ d ∣ b2 → f b1 b2 = 0) :
    (∑ b1 ∈ paperShell F c N, ∑ b2 ∈ paperShell F c N, f b1 b2) =
      ∑ u ∈ paperShell F c (N / (Ideal.absNorm d : ℝ)),
        ∑ v ∈ paperShell F c (N / (Ideal.absNorm d : ℝ)),
          if d * u ∈ paperShell F c N ∧ d * v ∈ paperShell F c N
          then f (d * u) (d * v) else 0 := by
  rw [divisor_sum_of_support c d N hd
    (fun b1 => ∑ b2 ∈ paperShell F c N, f b1 b2)
    (fun b1 hb1 => Finset.sum_eq_zero (fun b2 _ => hf b1 b2 (Or.inl hb1)))]
  apply Finset.sum_congr rfl
  intro u hu
  rw [divisor_sum_of_support c d N hd (f (d * u))
    (fun b2 hb2 => hf (d * u) b2 (Or.inr hb2))]
  by_cases h : d * u ∈ paperShell F c N
  · simp only [h, ite_true, true_and]
  · simp [h]

private theorem gcd_mul_iff {F : Type} [Field F] [NumberField F]
    {d u v : Ideal (𝓞 F)} (hd : d ≠ ⊥) :
    d * u ⊔ d * v = d ↔ u ⊔ v = ⊤ := by
  rw [← Ideal.mul_sup]
  constructor
  · intro h
    exact mul_left_cancel₀ hd (h.trans (Ideal.mul_top d).symm)
  · intro h
    rw [h, Ideal.mul_top]

theorem quotient_reindex
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (q : Ideal (𝓞 F))
    (htransport : ∀ d u v : Ideal (𝓞 F),
      d ≠ ⊥ → u ≠ ⊥ → v ≠ ⊥ →
      Squarefree d → Squarefree u → Squarefree v →
      Squarefree (d * u) → Squarefree (d * v) →
      (d * u) ⊔ c = ⊤ → (d * v) ⊔ c = ⊤ →
      u ⊔ v = ⊤ → d ⊔ (u * v) = ⊤ →
      Q.cls (d * u) = Q.cls (d * v) →
      ∀ a : Ideal (𝓞 F), a ≠ ⊥ → a ⊔ (q * d) = ⊤ →
        (Q.χ (d * u)) a * (starRingEnd ℂ) ((Q.χ (d * v)) a) =
          (Q.χ u) a * (starRingEnd ℂ) ((Q.χ v) a))
    (M N K : ℝ) (hN : 0 < N)
    (d : Ideal (𝓞 F)) (hd : d ≠ ⊥)
    (g : Q.G) (lam : Ideal (𝓞 F) → ℂ)
    (rowMask : Ideal (𝓞 F) → ℝ) (columnMask : Ideal (𝓞 F) → ℂ)
    (hcol : ∀ b : Ideal (𝓞 F), ‖columnMask b‖ ≤ 1) :
    ∃ alpha : Ideal (𝓞 F) → ℂ,
      energy F c (N / (Ideal.absNorm d : ℝ)) alpha ≤
        (∑ b ∈ paperShell F c N, if d ∣ b then ‖lam b‖ ^ 2 else 0) ∧
      (∑ b1 ∈ paperShell F c N, ∑ b2 ∈ paperShell F c N,
        if b1 ⊔ b2 = d ∧ Q.cls b1 = g ∧ Q.cls b2 = g then
          (columnMask b1 * lam b1) * (starRingEnd ℂ) (columnMask b2 * lam b2) *
            (∑ a ∈ kernelRows F c M K,
              if a ⊔ (q * d) = ⊤ then
                (W ((Ideal.absNorm a : ℝ) / M) * rowMask a : ℂ) *
                  (Q.χ b1) a * (starRingEnd ℂ) ((Q.χ b2) a)
              else 0)
        else 0) =
        coprimeForm (kernelRows F c M K)
          (paperShell F c (N / (Ideal.absNorm d : ℝ)))
          (maskedRowWeight W q d M rowMask) (fun a u => (Q.χ u) a) alpha := by
  classical
  let S := paperShell F c N
  let U := paperShell F c (N / (Ideal.absNorm d : ℝ))
  let good := fun u : Ideal (𝓞 F) => d * u ∈ S ∧ Q.cls (d * u) = g
  let alpha := fun u : Ideal (𝓞 F) =>
    if good u then columnMask (d * u) * lam (d * u) else 0
  refine ⟨alpha, ?_, ?_⟩
  · rw [divisor_sum c d N hd]
    apply Finset.sum_le_sum
    intro u hu
    change ‖alpha u‖ ^ 2 ≤ if d * u ∈ S then ‖lam (d * u)‖ ^ 2 else 0
    by_cases h : good u
    · simp only [alpha, if_pos h, if_pos h.1, norm_mul]
      have hn : ‖columnMask (d * u)‖ * ‖lam (d * u)‖ ≤ ‖lam (d * u)‖ := by
        exact mul_le_of_le_one_left (norm_nonneg _) (hcol _)
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hn 2
    · simp only [alpha, if_neg h, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      split_ifs <;> positivity
  · let f := fun b1 b2 : Ideal (𝓞 F) =>
      if b1 ⊔ b2 = d ∧ Q.cls b1 = g ∧ Q.cls b2 = g then
        (columnMask b1 * lam b1) * (starRingEnd ℂ) (columnMask b2 * lam b2) *
          (∑ a ∈ kernelRows F c M K,
            if a ⊔ (q * d) = ⊤ then
              (W ((Ideal.absNorm a : ℝ) / M) * rowMask a : ℂ) *
                (Q.χ b1) a * (starRingEnd ℂ) ((Q.χ b2) a)
            else 0)
      else 0
    have hf : ∀ b1 b2, ¬ d ∣ b1 ∨ ¬ d ∣ b2 → f b1 b2 = 0 := by
      intro b1 b2 hh
      dsimp only [f]
      apply if_neg
      intro ht
      rcases hh with hh | hh
      · exact (hh (Ideal.dvd_iff_le.mpr (ht.1 ▸ le_sup_left))).elim
      · exact (hh (Ideal.dvd_iff_le.mpr (ht.1 ▸ le_sup_right))).elim
    change (∑ b1 ∈ S, ∑ b2 ∈ S, f b1 b2) = _
    rw [divisor_pair_sum c d N hd f hf]
    unfold coprimeForm
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    change (if d * u ∈ S ∧ d * v ∈ S then f (d * u) (d * v) else 0) = _
    by_cases hgu : good u
    · by_cases hgv : good v
      · by_cases huv : u ⊔ v = ⊤
        · have hpair : d * u ⊔ d * v = d ∧ Q.cls (d * u) = g ∧ Q.cls (d * v) = g :=
            ⟨(gcd_mul_iff hd).mpr huv, hgu.2, hgv.2⟩
          simp only [ite_eq_left (And.intro hgu.1 hgv.1), f, ite_eq_left hpair,
            alpha, ite_eq_left hgu, ite_eq_left hgv, ite_eq_left huv]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a ha
          by_cases haqd : a ⊔ (q * d) = ⊤
          · have hsu := (mem_paperShell F c N (d * u)).mp hgu.1
            have hsv := (mem_paperShell F c N (d * v)).mp hgv.1
            have hs := SquarefreeGcd.strip_squarefree_and_coprime hsu.1 hsv.1
              (show d * u = (d * u ⊔ d * v) * u by rw [hpair.1])
              (show d * v = (d * u ⊔ d * v) * v by rw [hpair.1])
            rw [hpair.1] at hs
            have hduv : d ⊔ (u * v) = ⊤ := by
              rw [Ideal.sup_mul_eq_of_coprime_left hs.2.2.2.2.1, hs.2.2.2.2.2]
            have hane : a ≠ ⊥ := (Finset.mem_filter.mp ha).2.1
            have htr := htransport d u v hd
              (SquarefreeGcd.ne_bot_of_squarefree hs.2.1)
              (SquarefreeGcd.ne_bot_of_squarefree hs.2.2.1)
              hs.1 hs.2.1 hs.2.2.1 hsu.1 hsv.1 hsu.2.1 hsv.2.1 huv hduv
              (hgu.2.trans hgv.2.symm) a hane haqd
            simp only [haqd, ite_true, maskedRowWeight, map_mul, Complex.ofReal_mul]
            calc
              _ = (columnMask (d * u) * lam (d * u)) *
                  (starRingEnd ℂ) (columnMask (d * v) * lam (d * v)) *
                  (W ((Ideal.absNorm a : ℝ) / M) * rowMask a : ℂ) *
                  ((Q.χ (d * u)) a * (starRingEnd ℂ) ((Q.χ (d * v)) a)) := by simp only [map_mul, Complex.ofReal_mul]; ring
              _ = _ := by
                rw [htr]
                simp only [map_mul, star_mul, Complex.ofReal_mul]
                change (columnMask (d * u) * lam (d * u)) *
                    (star (columnMask (d * v)) * star (lam (d * v))) *
                    (W ((Ideal.absNorm a : ℝ) / M) * rowMask a : ℂ) *
                    ((Q.χ u) a * star ((Q.χ v) a)) = _
                ring
          · simp [haqd, maskedRowWeight]
        · have hp : ¬ (d * u ⊔ d * v = d ∧ Q.cls (d * u) = g ∧ Q.cls (d * v) = g) :=
            fun h => huv ((gcd_mul_iff hd).mp h.1)
          simp [hgu.1, hgv.1, f, hp, huv]
      · have halpha : alpha v = 0 := by simp [alpha, hgv]
        have hp : ¬ (d * u ∈ S ∧ d * v ∈ S ∧ Q.cls (d * v) = g) :=
          fun h => hgv ⟨h.2.1, h.2.2⟩
        by_cases hvS : d * v ∈ S
        · have hvc : Q.cls (d * v) ≠ g := fun h => hgv ⟨hvS, h⟩
          simp [hgu.1, hvS, f, hvc, halpha]
        · simp [hvS, halpha]
    · have halpha : alpha u = 0 := by simp [alpha, hgu]
      by_cases huS : d * u ∈ S
      · have huc : Q.cls (d * u) ≠ g := fun h => hgu ⟨huS, h⟩
        simp [huS, f, huc, halpha]
      · simp [huS, halpha]

end DedekindZetaZeroFree.LargeSieve.Sieve.GcdTail

end

end

section

noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.Sieve.GcdTail

open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]

private lemma exists_sieveWeight_bound (W : ℝ → ℝ) (hW : SieveWeight W) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, W t ≤ B := by
  obtain ⟨x, _hx, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2))
      hW.smooth.continuous.continuousOn
  refine ⟨W x, hW.nonneg x, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
  · exact hmax ht
  · rw [hW.zero_outside t ht]
    exact hW.nonneg x

private lemma maskedRowWeight_nonneg (W : ℝ → ℝ) (hW : SieveWeight W)
    (q d : Ideal (𝓞 F)) (M : ℝ) (rowMask : Ideal (𝓞 F) → ℝ)
    (hrow : ∀ a : Ideal (𝓞 F), 0 ≤ rowMask a ∧ rowMask a ≤ 1) (a : Ideal (𝓞 F)) :
    0 ≤ maskedRowWeight W q d M rowMask a := by
  rw [maskedRowWeight]
  split
  · exact mul_nonneg (hW.nonneg _) (hrow a).1
  · exact le_refl 0

private lemma maskedRowWeight_le (W : ℝ → ℝ) (hW : SieveWeight W)
    (q d : Ideal (𝓞 F)) (M : ℝ) (rowMask : Ideal (𝓞 F) → ℝ)
    (hrow : ∀ a : Ideal (𝓞 F), 0 ≤ rowMask a ∧ rowMask a ≤ 1) (a : Ideal (𝓞 F)) :
    maskedRowWeight W q d M rowMask a ≤ W ((Ideal.absNorm a : ℝ) / M) := by
  rw [maskedRowWeight]
  split
  · exact mul_le_of_le_one_right (hW.nonneg _) (hrow a).2
  · exact hW.nonneg _

private lemma rowSum_sq_le {c : Ideal (𝓞 F)}
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c) (T : ℝ)
    (lam : Ideal (𝓞 F) → ℂ) (a : Ideal (𝓞 F)) :
    ‖rowSum Q T lam a‖ ^ 2 ≤ ((paperShell F c T).card : ℝ) * energy F c T lam := by
  have h2 : (∑ b ∈ paperShell F c T, ‖lam b * (Q.χ b) a‖) ^ 2 ≤
      ((paperShell F c T).card : ℝ) * ∑ b ∈ paperShell F c T, ‖lam b * (Q.χ b) a‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : ∑ b ∈ paperShell F c T, ‖lam b * (Q.χ b) a‖ ^ 2 ≤
      ∑ b ∈ paperShell F c T, ‖lam b‖ ^ 2 := by
    refine Finset.sum_le_sum fun b hb => ?_
    have hb' := (mem_paperShell F c T b).mp hb
    have hchi : ‖(Q.χ b) a‖ ≤ 1 := quadraticFamily_norm_le_one Q hb'.1 hb'.2.1 a
    have hchi2 : ‖(Q.χ b) a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((Q.χ b) a), hchi]
    rw [norm_mul, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) hchi2
  have h1 : ‖rowSum Q T lam a‖ ^ 2 ≤
      (∑ b ∈ paperShell F c T, ‖lam b * (Q.χ b) a‖) ^ 2 := by
    rw [rowSum]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have h4 : ∑ b ∈ paperShell F c T, ‖lam b‖ ^ 2 = energy F c T lam := rfl
  calc ‖rowSum Q T lam a‖ ^ 2
      ≤ ((paperShell F c T).card : ℝ) * ∑ b ∈ paperShell F c T, ‖lam b * (Q.χ b) a‖ ^ 2 :=
        h1.trans h2
    _ ≤ ((paperShell F c T).card : ℝ) * ∑ b ∈ paperShell F c T, ‖lam b‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = ((paperShell F c T).card : ℝ) * energy F c T lam := by rw [h4]

private lemma paperShell_eq_empty_or_singleton_of_lt_one {c : Ideal (𝓞 F)} {X : ℝ}
    (hX : X < 1) : paperShell F c X = ∅ ∨ paperShell F c X = {⊤} := by
  rcases lt_or_ge (2 * X) 1 with h | h
  · left
    rw [paperShell, idealAdmissibleFinset_eq_empty_of_lt_one F c (2 * X) h]
    simp
  · right
    rw [paperShell,
      idealAdmissibleFinset_eq_singleton_of_one_le_of_lt_two F c (2 * X) h (by linarith),
      Finset.filter_singleton, if_pos]
    rw [Ideal.absNorm_top, Nat.cast_one]
    exact hX

theorem masked_shell_operator_bound
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (hW : SieveWeight W)
    (q d : Ideal (𝓞 F)) (M X K : ℝ) (hX : 0 < X)
    (rowMask : Ideal (𝓞 F) → ℝ)
    (hrow : ∀ a : Ideal (𝓞 F), 0 ≤ rowMask a ∧ rowMask a ≤ 1) :
    let U : ℝ := sSup ({0} ∪
      {x : ℝ | ∃ T : ℝ, 1 ≤ T ∧ T ≤ X ∧ x = B2 F c Q W M T K} ∪
      {x : ℝ | X < 1 ∧ 1 ≤ 2 * X ∧ x =
        ∑ a ∈ kernelRows F c M K,
          W ((Ideal.absNorm a : ℝ) / M) * ‖(Q.χ ⊤) a‖ ^ 2})
    0 ≤ U ∧
      (∀ a ∈ kernelRows F c M K, 0 ≤ maskedRowWeight W q d M rowMask a) ∧
      ∀ alpha : Ideal (𝓞 F) → ℂ,
        weightedEnergy (kernelRows F c M K) (paperShell F c X)
          (maskedRowWeight W q d M rowMask) (fun a u => (Q.χ u) a) alpha ≤
          U * energy F c X alpha := by
  intro U
  set S : Set ℝ := {0} ∪
    {x : ℝ | ∃ T : ℝ, 1 ≤ T ∧ T ≤ X ∧ x = B2 F c Q W M T K} ∪
    {x : ℝ | X < 1 ∧ 1 ≤ 2 * X ∧ x =
      ∑ a ∈ kernelRows F c M K,
        W ((Ideal.absNorm a : ℝ) / M) * ‖(Q.χ ⊤) a‖ ^ 2} with hSdef
  have hUdef : U = sSup S := rfl
  obtain ⟨Wb, hWb0, hWb⟩ := exists_sieveWeight_bound W hW
  set Cb : ℝ := Wb * ((boundedNormIdeals F ((5 / 2) * M)).card : ℝ) *
    ((boundedNormIdeals F (2 * X)).card : ℝ) with hCbdef
  have hCb0 : 0 ≤ Cb := by
    rw [hCbdef]
    exact mul_nonneg (mul_nonneg hWb0 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hcard_kernel : (kernelRows F c M K).card ≤ (boundedNormIdeals F ((5 / 2) * M)).card := by
    unfold kernelRows
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hcardX : 1 ≤ ((boundedNormIdeals F (2 * X)).card : ℝ) := by
    have hne : (⊥ : Ideal (𝓞 F)) ∈ boundedNormIdeals F (2 * X) := by
      rw [mem_boundedNormIdeals]
      have hbot : (Ideal.absNorm (⊥ : Ideal (𝓞 F)) : ℝ) = 0 := by
        rw [Ideal.absNorm_bot]; norm_num
      rw [hbot]
      linarith
    have hpos := Finset.card_pos.mpr ⟨⊥, hne⟩
    exact_mod_cast hpos
  have hunit : (∑ a ∈ kernelRows F c M K,
      W ((Ideal.absNorm a : ℝ) / M) * ‖(Q.χ ⊤) a‖ ^ 2) ≤ Cb := by
    have h1 : ∑ a ∈ kernelRows F c M K,
        W ((Ideal.absNorm a : ℝ) / M) * ‖(Q.χ ⊤) a‖ ^ 2 ≤
        ∑ a ∈ kernelRows F c M K, Wb := by
      refine Finset.sum_le_sum fun a _ha => ?_
      have hchi : ‖(Q.χ ⊤) a‖ ≤ 1 :=
        quadraticFamily_norm_le_one Q (by rw [← Ideal.one_eq_top]; exact squarefree_one)
          (by simp) a
      have hsq : ‖(Q.χ ⊤) a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((Q.χ ⊤) a), hchi]
      calc W ((Ideal.absNorm a : ℝ) / M) * ‖(Q.χ ⊤) a‖ ^ 2
          ≤ Wb * 1 := mul_le_mul (hWb _) hsq (sq_nonneg _) hWb0
        _ = Wb := mul_one Wb
    have hnn : (0 : ℝ) ≤ ((boundedNormIdeals F ((5 / 2) * M)).card : ℝ) * Wb :=
      mul_nonneg (Nat.cast_nonneg _) hWb0
    calc ∑ a ∈ kernelRows F c M K, W ((Ideal.absNorm a : ℝ) / M) * ‖(Q.χ ⊤) a‖ ^ 2
        ≤ ∑ a ∈ kernelRows F c M K, Wb := h1
      _ = ((kernelRows F c M K).card : ℝ) * Wb := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((boundedNormIdeals F ((5 / 2) * M)).card : ℝ) * Wb :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_kernel) hWb0
      _ ≤ ((boundedNormIdeals F ((5 / 2) * M)).card : ℝ) * Wb *
            ((boundedNormIdeals F (2 * X)).card : ℝ) :=
          (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left hcardX hnn)
      _ = Cb := by rw [hCbdef]; ring
  have hB2le : ∀ T : ℝ, T ≤ X → B2 F c Q W M T K ≤ Cb := by
    intro T hTX
    rw [B2]
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    intro x hx
    rcases hx with hx | hx
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact hCb0
    · obtain ⟨lam, hlam, rfl⟩ := hx
      have hshell_card : ((paperShell F c T).card : ℝ) ≤
          ((boundedNormIdeals F (2 * X)).card : ℝ) := by
        have hsub : paperShell F c T ⊆ boundedNormIdeals F (2 * X) := by
          intro I hI
          rw [mem_boundedNormIdeals]
          have hI' := (mem_paperShell F c T I).mp hI
          linarith [hI'.2.2.2]
        exact_mod_cast Finset.card_le_card hsub
      rw [Q2]
      calc ∑ a ∈ kernelRows F c M K,
            W ((Ideal.absNorm a : ℝ) / M) * ‖rowSum Q T lam a‖ ^ 2
          ≤ ∑ a ∈ kernelRows F c M K,
              Wb * ((boundedNormIdeals F (2 * X)).card : ℝ) := by
            refine Finset.sum_le_sum fun a _ha => ?_
            have hcardnn : (0 : ℝ) ≤ ((paperShell F c T).card : ℝ) := Nat.cast_nonneg _
            have h1 : ‖rowSum Q T lam a‖ ^ 2 ≤
                ((boundedNormIdeals F (2 * X)).card : ℝ) := by
              calc ‖rowSum Q T lam a‖ ^ 2
                  ≤ ((paperShell F c T).card : ℝ) * energy F c T lam := rowSum_sq_le Q T lam a
                _ ≤ ((paperShell F c T).card : ℝ) * 1 :=
                    mul_le_mul_of_nonneg_left hlam hcardnn
                _ = ((paperShell F c T).card : ℝ) := mul_one _
                _ ≤ ((boundedNormIdeals F (2 * X)).card : ℝ) := hshell_card
            exact mul_le_mul (hWb _) h1 (sq_nonneg _) hWb0
        _ = ((kernelRows F c M K).card : ℝ) *
              (Wb * ((boundedNormIdeals F (2 * X)).card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((boundedNormIdeals F ((5 / 2) * M)).card : ℝ) *
              (Wb * ((boundedNormIdeals F (2 * X)).card : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_kernel)
              (mul_nonneg hWb0 (Nat.cast_nonneg _))
        _ = Cb := by rw [hCbdef]; ring
  have hBdd : BddAbove S := by
    refine ⟨Cb, ?_⟩
    intro x hx
    rw [hSdef] at hx
    rcases hx with hx | hx
    · rcases hx with hx | hx
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact hCb0
      · obtain ⟨T, _hT1, hTX, rfl⟩ := hx
        exact hB2le T hTX
    · obtain ⟨_hX1, _h2X, rfl⟩ := hx
      exact hunit
  refine ⟨?_, ?_, ?_⟩
  · rw [hUdef]
    refine le_csSup hBdd ?_
    exact Or.inl (Or.inl (Set.mem_singleton_iff.mpr rfl))
  · intro a _ha
    exact maskedRowWeight_nonneg W hW q d M rowMask hrow a
  · intro alpha
    by_cases hX1 : 1 ≤ X
    · have hmem : B2 F c Q W M X K ∈ S := by
        rw [hSdef]
        exact Or.inl (Or.inr ⟨X, hX1, le_refl X, rfl⟩)
      have hUX : B2 F c Q W M X K ≤ U := by
        rw [hUdef]
        exact le_csSup hBdd hmem
      have hwe : weightedEnergy (kernelRows F c M K) (paperShell F c X)
          (maskedRowWeight W q d M rowMask) (fun a u => (Q.χ u) a) alpha ≤
          Q2 F c Q W M X K alpha := by
        simp only [weightedEnergy, Q2, rowSum]
        refine Finset.sum_le_sum fun a _ha => ?_
        have hle : maskedRowWeight W q d M rowMask a ≤
            W ((Ideal.absNorm a : ℝ) / M) := maskedRowWeight_le W hW q d M rowMask hrow a
        have hinner : (∑ u ∈ paperShell F c X, (Q.χ u) a * alpha u) =
            (∑ u ∈ paperShell F c X, alpha u * (Q.χ u) a) :=
          Finset.sum_congr rfl fun u _hu => mul_comm _ _
        rw [hinner]
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      have hQ2 : Q2 F c Q W M X K alpha ≤ B2 F c Q W M X K * energy F c X alpha :=
        Q2_le_B2_mul_energy Q W M X K alpha
      have henergy_nn : 0 ≤ energy F c X alpha := by
        simp only [energy]
        exact Finset.sum_nonneg fun b _hb => sq_nonneg _
      calc weightedEnergy (kernelRows F c M K) (paperShell F c X)
            (maskedRowWeight W q d M rowMask) (fun a u => (Q.χ u) a) alpha
          ≤ Q2 F c Q W M X K alpha := hwe
        _ ≤ B2 F c Q W M X K * energy F c X alpha := hQ2
        _ ≤ U * energy F c X alpha := mul_le_mul_of_nonneg_right hUX henergy_nn
    · have hX1' : X < 1 := lt_of_not_ge hX1
      rcases paperShell_eq_empty_or_singleton_of_lt_one (c := c) hX1' with hshell | hshell
      · simp [weightedEnergy, energy, hshell]
      · have htop : ⊤ ∈ paperShell F c X := by rw [hshell]; simp
        have h2X : 1 ≤ 2 * X := by
          have := (mem_paperShell F c X ⊤).mp htop
          simpa using this.2.2.2
        have henergy : energy F c X alpha = ‖alpha ⊤‖ ^ 2 := by
          rw [energy, hshell]; simp
        have hwe : weightedEnergy (kernelRows F c M K) (paperShell F c X)
            (maskedRowWeight W q d M rowMask) (fun a u => (Q.χ u) a) alpha =
            (∑ a ∈ kernelRows F c M K, maskedRowWeight W q d M rowMask a *
              ‖(Q.χ ⊤) a‖ ^ 2) * ‖alpha ⊤‖ ^ 2 := by
          have hinner : ∀ a : Ideal (𝓞 F),
              (∑ u ∈ paperShell F c X, (Q.χ u) a * alpha u) = (Q.χ ⊤) a * alpha ⊤ := by
            intro a
            rw [hshell]
            simp
          simp only [weightedEnergy]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ha => ?_
          rw [hinner a, norm_mul, mul_pow]
          ring
        have hsum : (∑ a ∈ kernelRows F c M K, maskedRowWeight W q d M rowMask a *
            ‖(Q.χ ⊤) a‖ ^ 2) ≤ U := by
          have hle : ∑ a ∈ kernelRows F c M K, maskedRowWeight W q d M rowMask a *
              ‖(Q.χ ⊤) a‖ ^ 2 ≤ ∑ a ∈ kernelRows F c M K,
              W ((Ideal.absNorm a : ℝ) / M) * ‖(Q.χ ⊤) a‖ ^ 2 := by
            refine Finset.sum_le_sum fun a _ha => ?_
            exact mul_le_mul_of_nonneg_right
              (maskedRowWeight_le W hW q d M rowMask hrow a) (sq_nonneg _)
          refine hle.trans ?_
          refine le_csSup hBdd ?_
          exact Or.inr ⟨hX1', h2X, rfl⟩
        calc weightedEnergy (kernelRows F c M K) (paperShell F c X)
              (maskedRowWeight W q d M rowMask) (fun a u => (Q.χ u) a) alpha
            = (∑ a ∈ kernelRows F c M K, maskedRowWeight W q d M rowMask a *
                ‖(Q.χ ⊤) a‖ ^ 2) * ‖alpha ⊤‖ ^ 2 := hwe
          _ ≤ U * ‖alpha ⊤‖ ^ 2 := mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
          _ = U * energy F c X alpha := by rw [henergy]

end DedekindZetaZeroFree.LargeSieve.Sieve.GcdTail

end

end

section

noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]
variable {c : Ideal (𝓞 F)}

def GcdPairTransport (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) : Prop :=
  ∀ d u v : Ideal (𝓞 F),
    d ≠ ⊥ → u ≠ ⊥ → v ≠ ⊥ →
    Squarefree d → Squarefree u → Squarefree v →
    Squarefree (d * u) → Squarefree (d * v) →
    (d * u) ⊔ c = ⊤ → (d * v) ⊔ c = ⊤ →
    u ⊔ v = ⊤ → d ⊔ (u * v) = ⊤ →
    Q.cls (d * u) = Q.cls (d * v) →
    ∀ a : Ideal (𝓞 F), a ≠ ⊥ → a ⊔ (q * d) = ⊤ →
      (Q.χ (d * u)) a * (starRingEnd ℂ) ((Q.χ (d * v)) a) =
        (Q.χ u) a * (starRingEnd ℂ) ((Q.χ v) a)

def B2unitColumn (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (M K : ℝ) : ℝ :=
  ∑ a ∈ kernelRows F c M K,
    W ((Ideal.absNorm a : ℝ) / M) * ‖(Q.χ ⊤) a‖ ^ 2

def B2env (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (M X K : ℝ) : ℝ :=
  sSup ({0} ∪
    {x : ℝ | ∃ T : ℝ, 1 ≤ T ∧ T ≤ X ∧ x = B2 F c Q W M T K} ∪
    {x : ℝ | X < 1 ∧ 1 ≤ 2 * X ∧ x = B2unitColumn F c Q W M K})

def gcdTailEnergy (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (N : ℝ) (d : Ideal (𝓞 F))
    (lam : Ideal (𝓞 F) → ℂ) : ℝ :=
  ∑ b ∈ paperShell F c N, if d ∣ b then ‖lam b‖ ^ 2 else 0

def maskedGcdBlock (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (q : Ideal (𝓞 F)) (M N K : ℝ)
    (d : Ideal (𝓞 F)) (g : Q.G) (lam : Ideal (𝓞 F) → ℂ)
    (rowMask : Ideal (𝓞 F) → ℝ) (columnMask : Ideal (𝓞 F) → ℂ) : ℂ :=
  ∑ b1 ∈ paperShell F c N, ∑ b2 ∈ paperShell F c N,
    if b1 ⊔ b2 = d ∧ Q.cls b1 = g ∧ Q.cls b2 = g then
      (columnMask b1 * lam b1) * (starRingEnd ℂ) (columnMask b2 * lam b2) *
        (∑ a ∈ kernelRows F c M K,
          if a ⊔ (q * d) = ⊤ then
            (W ((Ideal.absNorm a : ℝ) / M) * rowMask a : ℂ) *
              (Q.χ b1) a * (starRingEnd ℂ) ((Q.χ b2) a)
          else 0)
    else 0

end DedekindZetaZeroFree.LargeSieve.Sieve

namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

theorem bilinear_gcd_tail
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (hW : Sieve.SieveWeight W)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hcq : c ∣ q)
    (htransport : Sieve.GcdPairTransport Q q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ M N K : ℝ, 1 ≤ M → 1 ≤ N → 0 < K →
      ∀ d : Ideal (𝓞 F), d ≠ ⊥ → (Ideal.absNorm d : ℝ) ≤ 2 * N →
      ∀ (lam : Ideal (𝓞 F) → ℂ),
        (∀ b : Ideal (𝓞 F), b ∉ Sieve.paperShell F c N → lam b = 0) →
      ∀ (g : Q.G) (rowMask : Ideal (𝓞 F) → ℝ)
        (columnMask : Ideal (𝓞 F) → ℂ),
        (∀ a : Ideal (𝓞 F), 0 ≤ rowMask a ∧ rowMask a ≤ 1) →
        (∀ b : Ideal (𝓞 F), ‖columnMask b‖ ≤ 1) →
        ‖Sieve.maskedGcdBlock F c Q W q M N K d g lam rowMask columnMask‖ ≤
          C * Real.rpow N ε *
            Sieve.B2env F c Q W M (N / (Ideal.absNorm d : ℝ)) K *
              Sieve.gcdTailEnergy F c N d lam := by
  obtain ⟨C, hC, hcost⟩ := Sieve.GcdTail.support_cost_energy_bound F ε hε
  refine ⟨C, hC, ?_⟩
  intro M N K hM hN hK d hd hdN lam hlam g rowMask columnMask hrow hcol
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hdpos : 0 < Ideal.absNorm d :=
    Nat.pos_of_ne_zero (fun h => hd (Ideal.absNorm_eq_zero_iff.mp h))
  have hdreal : 0 < (Ideal.absNorm d : ℝ) := by exact_mod_cast hdpos
  have hdge : 1 ≤ (Ideal.absNorm d : ℝ) := by exact_mod_cast hdpos
  let X : ℝ := N / (Ideal.absNorm d : ℝ)
  have hX : 0 < X := div_pos hNpos hdreal
  have hXN : X ≤ N := (div_le_iff₀ hdreal).2 (by nlinarith)
  obtain ⟨alpha, halpha, hreindex⟩ := Sieve.GcdTail.quotient_reindex
    F c Q W q htransport M N K hNpos d hd g lam rowMask columnMask hcol
  change Sieve.energy F c X alpha ≤ Sieve.gcdTailEnergy F c N d lam at halpha
  change Sieve.maskedGcdBlock F c Q W q M N K d g lam rowMask columnMask =
    Sieve.GcdTail.coprimeForm (Sieve.kernelRows F c M K)
      (Sieve.paperShell F c X) (Sieve.GcdTail.maskedRowWeight W q d M rowMask)
      (fun a u => (Q.χ u) a) alpha at hreindex
  have hop := Sieve.GcdTail.masked_shell_operator_bound
    F c Q W hW q d M X K hX rowMask hrow
  change 0 ≤ Sieve.B2env F c Q W M X K ∧
    (∀ a ∈ Sieve.kernelRows F c M K,
      0 ≤ Sieve.GcdTail.maskedRowWeight W q d M rowMask a) ∧
    (∀ beta : Ideal (𝓞 F) → ℂ,
      Sieve.GcdTail.weightedEnergy (Sieve.kernelRows F c M K)
        (Sieve.paperShell F c X) (Sieve.GcdTail.maskedRowWeight W q d M rowMask)
        (fun a u => (Q.χ u) a) beta ≤
        Sieve.B2env F c Q W M X K * Sieve.energy F c X beta) at hop
  have hcols : ∀ u ∈ Sieve.paperShell F c X, u ≠ ⊥ := by
    intro u hu
    have hsf := (Sieve.mem_paperShell F c X u).mp hu
    simpa [Ideal.zero_eq_bot] using hsf.1.ne_zero
  have hcop := Sieve.GcdTail.coprime_form_bound
    (Sieve.kernelRows F c M K) (Sieve.paperShell F c X) hcols
    (Sieve.GcdTail.maskedRowWeight W q d M rowMask) hop.2.1
    (fun a u => (Q.χ u) a) (Sieve.B2env F c Q W M X K) hop.1 hop.2.2 alpha
  have hloss := hcost c N X hN hX hXN alpha
  have hCN : 0 ≤ C * Real.rpow N ε := mul_nonneg hC (Real.rpow_nonneg hNpos.le ε)
  rw [hreindex]
  calc
    _ ≤ Sieve.B2env F c Q W M X K *
        ∑ u ∈ Sieve.paperShell F c X,
          Sieve.GcdTail.primeSupportCost u * ‖alpha u‖ ^ 2 := hcop
    _ ≤ Sieve.B2env F c Q W M X K *
        (C * Real.rpow N ε * Sieve.energy F c X alpha) :=
      mul_le_mul_of_nonneg_left hloss hop.1
    _ = (C * Real.rpow N ε * Sieve.B2env F c Q W M X K) *
        Sieve.energy F c X alpha := by ring
    _ ≤ (C * Real.rpow N ε * Sieve.B2env F c Q W M X K) *
        Sieve.gcdTailEnergy F c N d lam :=
      mul_le_mul_of_nonneg_left halpha (mul_nonneg hCN hop.1)

end DedekindZetaZeroFree.LargeSieve

end

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.MainTermBoundaryBounds
section






section

noncomputable section
open scoped NumberField Classical NNReal
namespace DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryBound
variable {F : Type} [Field F] [NumberField F]
variable {c : Ideal (𝓞 F)}

private lemma rel_of_sup {a b : Ideal (𝓞 F)} (h : a ⊔ b = ⊤) :
    IsRelPrime a b := by
  intro z hza hzb
  rw [Ideal.isUnit_iff]
  exact le_antisymm le_top
    (h ▸ sup_le (Ideal.dvd_iff_le.mp hza) (Ideal.dvd_iff_le.mp hzb))

private lemma annular_rows_prime_ideal_size_gt_one (p : Ideal (𝓞 F)) (hp : Prime p) :
    1 < ((idealSize F) p : ℝ) := by
  have h0 : Ideal.absNorm p ≠ 0 := fun h => hp.ne_zero (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm p ≠ 1 :=
    fun h => hp.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h))
  have h2 : 1 < Ideal.absNorm p := by omega
  have h2' : (1 : ℝ) < (Ideal.absNorm p : ℝ) := by exact_mod_cast h2
  simpa [idealSize] using h2'

private lemma boundary_core (q d : Ideal (𝓞 F)) (hd0 : d ≠ 0)
    (hd : Squarefree d) (hdq : d ⊔ q = ⊤) (K : ℝ)
    (b : Ideal (𝓞 F))
    (hb : b ∈ Vendor.CutoffDifference.boundaryElements (cutoffBase q d K) d) :
    b ⊔ q = ⊤ := by
  rcases Finset.mem_image.mp hb with ⟨⟨h, e, f⟩, hmem, rfl⟩
  rcases Finset.mem_product.mp hmem with ⟨hh, hef⟩
  rcases Finset.mem_product.mp hef with ⟨he, hf⟩
  have hhd := ((mem_idealAdmissibleFinset F (q * d) K h).mp hh).2.1
  have hdvd : ∀ x ∈ Vendor.CutoffDifference.divisors d, x ∣ d := by
    intro x hx
    exact ((Vendor.CutoffDifference.squarefree_divisor_dictionary d hd0 hd).2.2.2.2.2 x).mp hx
  have hrel : IsRelPrime (h * e * f) q :=
    (((rel_of_sup hhd).of_dvd_right (dvd_mul_right q d)).mul_left
      ((rel_of_sup hdq).of_dvd_left (hdvd e he))).mul_left
      ((rel_of_sup hdq).of_dvd_left (hdvd f hf))
  exact Ideal.isUnit_iff.mp (hrel
    (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right))

theorem collected_le_squarefree_rows
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : NormalizedFamilyData Q)
    (N K : ℝ) (hK : 1 ≤ K)
    (d : Ideal (𝓞 F)) (hd : Squarefree d) (hdq : d ⊔ D.bad = ⊤)
    (g : Q.G) (lam : Ideal (𝓞 F) → ℂ) :
    ‖collectedBoundary Q D.bad d N K g lam‖ ≤
      ((Vendor.CutoffDifference.divisors d).card : ℝ) ^ 2 /
        Real.sqrt K *
        squarefreeRows Q D.bad d
          (K * (Ideal.absNorm d : ℝ) ^ 2) N g lam := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hK0 : 0 < K := by linarith
  let H := cutoffBase D.bad d K
  let beta := Vendor.CutoffDifference.boundaryCoefficient (idealSize F) K H d
  let S := (Vendor.CutoffDifference.boundaryElements H d).filter (fun b => beta b ≠ 0)
  let A := idealAdmissibleFinset F D.bad (K * (Ideal.absNorm d : ℝ) ^ 2)
  let T := Vendor.CutoffDifference.divisors d ×ˢ A
  let phi : Ideal (𝓞 F) × Ideal (𝓞 F) → Ideal (𝓞 F) := fun x => x.2 * x.1 ^ 2
  have hH : ∀ h ∈ H, Squarefree h ∧ IsRelPrime h d := by
    intro h hh
    have hh' := (mem_idealAdmissibleFinset F (D.bad * d) K h).mp hh
    exact ⟨hh'.1, (rel_of_sup hh'.2.1).of_dvd_right (dvd_mul_left d D.bad)⟩
  have hprops (b : Ideal (𝓞 F)) :=
    Vendor.CutoffDifference.boundary_coefficient_properties (idealSize F)
      annular_rows_prime_ideal_size_gt_one d hd0 hd K hK0 H hH b
  have hsubset : S ⊆ T.image phi := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hb, hbeta⟩
    obtain ⟨hlo, hhi, a, t, ha, ht, hbt⟩ := (hprops b).1 hbeta
    have hbc : b ⊔ D.bad = ⊤ := boundary_core D.bad d hd0 hd hdq K b hb
    have hadvd : a ∣ b := by rw [hbt]; exact dvd_mul_right a (t ^ 2)
    have haq : a ⊔ D.bad = ⊤ := top_unique
      (hbc.symm.trans_le (sup_le_sup (Ideal.dvd_iff_le.mp hadvd) le_rfl))
    have hbpos : 0 < Ideal.absNorm b := by
      have : (0 : ℝ) < Ideal.absNorm b := by simpa [idealSize] using lt_trans hK0 hlo
      exact_mod_cast this
    have hanorm : (Ideal.absNorm a : ℝ) ≤ Ideal.absNorm b := by
      exact_mod_cast Nat.le_of_dvd hbpos (Ideal.absNorm_dvd_absNorm_of_le
        (Ideal.dvd_iff_le.mp hadvd))
    have haA : a ∈ A := (mem_idealAdmissibleFinset F D.bad _ a).mpr
      ⟨ha, haq, hanorm.trans (by simpa [idealSize] using hhi)⟩
    have htT : t ∈ Vendor.CutoffDifference.divisors d :=
      ((Vendor.CutoffDifference.squarefree_divisor_dictionary d hd0 hd).2.2.2.2.2 t).mpr ht
    exact Finset.mem_image.mpr ⟨(t, a), Finset.mem_product.mpr ⟨htT, haA⟩, hbt.symm⟩
  let C : ℝ := ((Vendor.CutoffDifference.divisors d).card : ℝ) ^ 2 / Real.sqrt K
  have hC : 0 ≤ C := div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hterm (b : Ideal (𝓞 F)) (hb : b ∈ S) :
      ‖(beta b : ℂ) / (Real.sqrt (Ideal.absNorm b : ℝ) : ℂ) *
        densityRow Q D.bad d N g lam b‖ ≤ C * ‖densityRow Q D.bad d N g lam b‖ := by
    have hbeta := (Finset.mem_filter.mp hb).2
    have hlo : K < (Ideal.absNorm b : ℝ) := by
      simpa [idealSize] using ((hprops b).1 hbeta).1
    have hsqrt : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK0
    have hsqrtle : Real.sqrt K ≤ Real.sqrt (Ideal.absNorm b : ℝ) :=
      Real.sqrt_le_sqrt hlo.le
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact div_le_div₀ (sq_nonneg _) (hprops b).2 hsqrt hsqrtle
  have hsum : (∑ b ∈ S, ‖densityRow Q D.bad d N g lam b‖) ≤
      squarefreeRows Q D.bad d (K * (Ideal.absNorm d : ℝ) ^ 2) N g lam := by
    calc
      (∑ b ∈ S, ‖densityRow Q D.bad d N g lam b‖) ≤
          ∑ b ∈ T.image phi, ‖densityRow Q D.bad d N g lam b‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => norm_nonneg _)
      _ ≤ ∑ x ∈ T, ‖densityRow Q D.bad d N g lam (phi x)‖ :=
        Finset.sum_image_le_of_nonneg (fun _ _ => norm_nonneg _)
      _ = squarefreeRows Q D.bad d (K * (Ideal.absNorm d : ℝ) ^ 2) N g lam := by
        simp only [T, phi, Finset.sum_product, squarefreeRows, A]
  have heq : collectedBoundary Q D.bad d N K g lam =
      ∑ b ∈ S, (beta b : ℂ) / (Real.sqrt (Ideal.absNorm b : ℝ) : ℂ) *
        densityRow Q D.bad d N g lam b := by
    dsimp [collectedBoundary, S, beta, H]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b hb
    split_ifs with h
    · simp [h]
    · rfl
  rw [heq]
  calc
    ‖∑ b ∈ S, (beta b : ℂ) / (Real.sqrt (Ideal.absNorm b : ℝ) : ℂ) *
        densityRow Q D.bad d N g lam b‖ ≤
        ∑ b ∈ S, ‖(beta b : ℂ) / (Real.sqrt (Ideal.absNorm b : ℝ) : ℂ) *
          densityRow Q D.bad d N g lam b‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ S, C * ‖densityRow Q D.bad d N g lam b‖ :=
      Finset.sum_le_sum hterm
    _ = C * ∑ b ∈ S, ‖densityRow Q D.bad d N g lam b‖ := by rw [Finset.mul_sum]
    _ ≤ C * squarefreeRows Q D.bad d (K * (Ideal.absNorm d : ℝ) ^ 2) N g lam :=
      mul_le_mul_of_nonneg_left hsum hC

end DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryBound

end

end

section

noncomputable section
open scoped NumberField Classical NNReal
namespace DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryBound
variable {F : Type} [Field F] [NumberField F]
variable {c : Ideal (𝓞 F)}

private lemma prime_idealSize_real_gt_one (p : Ideal (𝓞 F)) (hp : Prime p) :
    1 < (idealSize F p : ℝ) := by
  have hn0 : Ideal.absNorm p ≠ 0 := by
    intro h
    exact hp.ne_zero (Ideal.absNorm_eq_zero_iff.mp h)
  have hn1 : Ideal.absNorm p ≠ 1 := by
    intro h
    exact hp.not_unit ((Ideal.absNorm_eq_one_iff.mp h).trans Ideal.one_eq_top.symm ▸ isUnit_one)
  change 1 < ((Ideal.absNorm p : ℝ≥0) : ℝ)
  norm_cast
  omega

private lemma column_value_sq
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : NormalizedFamilyData Q) (d : Ideal (𝓞 F)) (hdq : d ⊔ D.bad = ⊤)
    (N : ℝ) (g : Q.G) (u : Ideal (𝓞 F))
    (hu : u ∈ quotientColumns Q D.bad d N g)
    (p : Ideal (𝓞 F)) (hp : Prime p) (hpd : p ∣ d) :
    (Q.χ u p) ^ 2 = 1 := by
  obtain ⟨hu, hucol⟩ := Finset.mem_filter.mp hu
  obtain ⟨husf, huq, _⟩ := (mem_idealAdmissibleFinset F _ _ u).mp hu
  have hpq : IsCoprime p D.bad :=
    (Ideal.isCoprime_iff_sup_eq.mpr hdq).of_isCoprime_of_dvd_left hpd
  have hpu : IsCoprime p u :=
    (Ideal.isCoprime_iff_sup_eq.mpr hucol.1).symm.of_isCoprime_of_dvd_left hpd
  have hpc : IsCoprime p (Q.cond u) :=
    (hpu.mul_right hpq).of_isCoprime_of_dvd_right
      (D.conductor_dvd_index_bad u husf huq)
  have huc : u ⊔ c = ⊤ :=
    ((Ideal.isCoprime_iff_sup_eq.mpr huq).of_isCoprime_of_dvd_right
      D.original_dvd_bad).sup_eq
  exact DedekindZetaZeroFree.LargeSieve.quadraticFamily_value_sq_eq_one Q husf huc p hp.ne_zero hpc.sup_eq

theorem cancelled_eq_collected
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : NormalizedFamilyData Q) (W : ℝ → ℝ) (kappa : ℂ)
    (M N K : ℝ) (hN : 1 ≤ N) (hK : 1 ≤ K)
    (d : Ideal (𝓞 F)) (hd : Squarefree d) (hdq : d ⊔ D.bad = ⊤)
    (g : Q.G) (lam : Ideal (𝓞 F) → ℂ) :
    cancelledMainTerms Q D.bad W kappa M N K d g lam =
      kappa * (Real.sqrt M : ℂ) *
        ((∫ t in Set.Ioi (0 : ℝ), W (t ^ 2)) : ℂ) *
        collectedBoundary Q D.bad d N K g lam := by
  have hH : ∀ h ∈ cutoffBase D.bad d K, Squarefree h ∧ IsRelPrime h d := by
    intro h hh
    obtain ⟨hsf, hcop, _⟩ := (mem_idealAdmissibleFinset F _ _ h).mp hh
    refine ⟨hsf, ?_⟩
    exact ((IsCoprime.mul_right_iff.mp
      (Ideal.isCoprime_iff_sup_eq.mpr hcop)).2).isRelPrime
  have hdiff : ∀ u ∈ quotientColumns Q D.bad d N g,
      ∀ v ∈ quotientColumns Q D.bad d N g,
      cutoffDifference D.bad d K (pairCharacter Q u v) =
        ∑ b ∈ Vendor.CutoffDifference.boundaryElements (cutoffBase D.bad d K) d,
          (Vendor.CutoffDifference.boundaryCoefficient (idealSize F) K
            (cutoffBase D.bad d K) d b : ℂ) *
              Vendor.CutoffDifference.normalizedValue (idealSize F) (pairCharacter Q u v) b := by
    intro u hu v hv
    apply Vendor.CutoffDifference.main_terms_difference_collected
      (idealSize F) (pairCharacter Q u v) prime_idealSize_real_gt_one d hd.ne_zero hd
    · intro p hp hpd
      change (Q.χ u p * star (Q.χ v p)) ^ 2 = 1
      rw [mul_pow, column_value_sq Q D d hdq N g u hu p hp hpd,
        ← star_pow, column_value_sq Q D d hdq N g v hv p hp hpd]
      simp
    · exact lt_of_lt_of_le zero_lt_one hK
    · exact hH
  unfold cancelledMainTerms collectedBoundary densityRow
  congr 1
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases huv : u ⊔ v = ⊤ ∧ u * v ≠ ⊤
  · simp only [if_pos huv]
    rw [hdiff u hu v hv]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    simp only [Vendor.CutoffDifference.normalizedValue, idealSize, MonoidHom.coe_mk,
      OneHom.coe_mk, NNReal.coe_natCast]
    ring
  · simp only [if_neg huv, mul_zero, Finset.sum_const_zero]

end DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundaryBound

end

end

section

noncomputable section
open scoped NumberField Classical NNReal

namespace DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundary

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

theorem cancelledMainTerms_le_envelope
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : NormalizedFamilyData Q) (W : ℝ → ℝ) (hW : SieveWeight W) (kappa : ℂ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ M N K : ℝ, 1 ≤ M → 1 ≤ N → 1 ≤ K → K ≤ M →
      ∀ d : Ideal (𝓞 F), Squarefree d → d ⊔ D.bad = ⊤ →
        (Ideal.absNorm d : ℝ) ≤ 2 * N →
      ∀ g : Q.G, ∀ lam : Ideal (𝓞 F) → ℂ,
        ‖cancelledMainTerms Q D.bad W kappa M N K d g lam‖ ≤
          C * (M * N * (Ideal.absNorm d : ℝ)) ^ ε * Real.sqrt (M / K) *
            shellPrefixEnvelope F c Q (K * (Ideal.absNorm d : ℝ) ^ 2) N *
            energy F c N lam := by
  intro ε hε
  let η : ℝ := ε / 3
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨C₀, hC₀, hprefix⟩ :=
    MainBoundaryBound.squarefree_rows_le_prefix Q D η hη
  let w : ℂ := ∫ t in Set.Ioi (0 : ℝ), W (t ^ 2)
  let A : ℝ := max 1 (‖kappa‖ * ‖w‖)
  have hA : 0 < A := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hκw : ‖kappa‖ * ‖w‖ ≤ A := le_max_right _ _
  refine ⟨A * C₀, mul_pos hA hC₀, ?_⟩
  intro M N K hM hN hK hKM d hd hdq hdn g lam
  let n : ℝ := (Ideal.absNorm d : ℝ)
  let X : ℝ := K * n ^ 2
  let p : ℝ := M * N * n
  have hn0 : Ideal.absNorm d ≠ 0 := by
    intro hn
    exact hd.ne_zero (Ideal.absNorm_eq_zero_iff.mp hn)
  have hn1 : 1 ≤ n := by
    have hh : (1 : ℕ) ≤ Ideal.absNorm d := Nat.one_le_iff_ne_zero.mpr hn0
    dsimp [n]
    exact_mod_cast hh
  have hX : 1 ≤ X := by dsimp [X]; nlinarith [hK, hn1, sq_nonneg n]
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hz : X * N * n ≤ p ^ 3 := by
    have hM3 : M ≤ M ^ 3 := by
      calc M = M * 1 := by ring
        _ ≤ M * M ^ 2 := by gcongr; exact one_le_pow₀ hM
        _ = M ^ 3 := by ring
    have hN3 : N ≤ N ^ 3 := by
      calc N = N * 1 := by ring
        _ ≤ N * N ^ 2 := by gcongr; exact one_le_pow₀ hN
        _ = N ^ 3 := by ring
    calc X * N * n = (K * N) * n ^ 3 := by dsimp [X]; ring
      _ ≤ (M * N) * n ^ 3 := by gcongr
      _ ≤ (M ^ 3 * N ^ 3) * n ^ 3 := by gcongr
      _ = p ^ 3 := by dsimp [p]; ring
  have hpow : (X * N * n) ^ η ≤ p ^ ε := by
    calc (X * N * n) ^ η ≤ (p ^ 3) ^ η :=
        Real.rpow_le_rpow (by positivity) hz hη.le
      _ = p ^ ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp]
        congr 1
        dsimp [η]
        ring
  have hrow := MainBoundaryBound.collected_le_squarefree_rows
    Q D N K hK d hd hdq g lam
  have hprefix' := hprefix X N hX hN d hd hdq hdn g lam
  change _ ≤ C₀ * (X * N * n) ^ η * shellPrefixEnvelope F c Q X N *
    energy F c N lam at hprefix'
  have hid := MainBoundaryBound.cancelled_eq_collected Q D W kappa M N K
    hN hK d hd hdq g lam
  change cancelledMainTerms Q D.bad W kappa M N K d g lam = _ at hid
  have hsqrt : Real.sqrt M / Real.sqrt K = Real.sqrt (M / K) := by
    rw [Real.sqrt_div (by linarith : 0 ≤ M)]
  have hS0 : 0 ≤ shellPrefixEnvelope F c Q X N := by
    unfold shellPrefixEnvelope
    apply mul_nonneg (by positivity)
    apply add_nonneg (by positivity)
    exact Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (fun j hj =>
      B1_nonneg Q _ _))
  have hE0 : 0 ≤ energy F c N lam := by unfold energy; positivity
  have hroot0 : 0 ≤ Real.sqrt (M / K) := Real.sqrt_nonneg _
  have hR0 : 0 ≤ MainBoundaryBound.squarefreeRows Q D.bad d X N g lam := by
    unfold MainBoundaryBound.squarefreeRows
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hC0 : 0 ≤ C₀ := hC₀.le
  have hbound : ‖cancelledMainTerms Q D.bad W kappa M N K d g lam‖ ≤
      ‖kappa‖ * ‖w‖ * Real.sqrt (M / K) *
        (((Vendor.CutoffDifference.divisors d).card : ℝ) ^ 2 *
          MainBoundaryBound.squarefreeRows Q D.bad d X N g lam) := by
    have hnorm : ‖cancelledMainTerms Q D.bad W kappa M N K d g lam‖ =
        ‖kappa‖ * Real.sqrt M * ‖w‖ *
          ‖MainBoundaryBound.collectedBoundary Q D.bad d N K g lam‖ := by
      rw [hid]
      change ‖kappa * (Real.sqrt M : ℂ) * w *
        MainBoundaryBound.collectedBoundary Q D.bad d N K g lam‖ = _
      rw [norm_mul, norm_mul, norm_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg M)]
    rw [hnorm]
    calc ‖kappa‖ * Real.sqrt M * ‖w‖ *
          ‖MainBoundaryBound.collectedBoundary Q D.bad d N K g lam‖
        ≤ ‖kappa‖ * Real.sqrt M * ‖w‖ *
            (((Vendor.CutoffDifference.divisors d).card : ℝ) ^ 2 /
                Real.sqrt K *
                MainBoundaryBound.squarefreeRows Q D.bad d X N g lam) := by
              gcongr
      _ = ‖kappa‖ * ‖w‖ * Real.sqrt (M / K) *
            (((Vendor.CutoffDifference.divisors d).card : ℝ) ^ 2 *
              MainBoundaryBound.squarefreeRows Q D.bad d X N g lam) := by
              rw [← hsqrt]
              ring
  calc ‖cancelledMainTerms Q D.bad W kappa M N K d g lam‖
      ≤ ‖kappa‖ * ‖w‖ * Real.sqrt (M / K) *
        (((Vendor.CutoffDifference.divisors d).card : ℝ) ^ 2 *
          MainBoundaryBound.squarefreeRows Q D.bad d X N g lam) := hbound
    _ ≤ A * Real.sqrt (M / K) *
        (((Vendor.CutoffDifference.divisors d).card : ℝ) ^ 2 *
          MainBoundaryBound.squarefreeRows Q D.bad d X N g lam) := by
            gcongr
    _ ≤ A * Real.sqrt (M / K) *
        (C₀ * (X * N * n) ^ η * shellPrefixEnvelope F c Q X N *
          energy F c N lam) := by
            exact mul_le_mul_of_nonneg_left hprefix' (by positivity)
    _ ≤ A * Real.sqrt (M / K) *
        (C₀ * p ^ ε * shellPrefixEnvelope F c Q X N * energy F c N lam) := by
          gcongr
    _ = (A * C₀) * p ^ ε * Real.sqrt (M / K) *
        shellPrefixEnvelope F c Q X N * energy F c N lam := by ring

private lemma dyadicLength_pow_le {X : ℝ} (hX : 1 ≤ X) :
    (2 : ℝ) ^ DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength X ≤ 2 * X := by
  rcases Nat.eq_zero_or_pos (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength X) with h | h
  · rw [h, pow_zero]; linarith
  · have hlt := DedekindZetaZeroFree.LargeSieve.Vendor.pow_lt_of_lt_dyadicLength hX
      (Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp h))
    have hL : DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength X - 1 + 1 = DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength X :=
      Nat.sub_add_cancel h
    rw [← hL, pow_succ]
    linarith

private lemma rpow_mul_le_pow {a b s t e : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hse : s ≤ e) (hte : t ≤ e) :
    a ^ s * b ^ t ≤ (a * b) ^ e := by
  have ha0 : 0 ≤ a := le_trans zero_le_one ha
  have hb0 : 0 ≤ b := le_trans zero_le_one hb
  calc a ^ s * b ^ t ≤ a ^ e * b ^ e :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le ha hse)
          (Real.rpow_le_rpow_of_exponent_le hb hte)
          (Real.rpow_nonneg hb0 t) (Real.rpow_nonneg ha0 e)
    _ = (a * b) ^ e := (Real.mul_rpow ha0 hb0).symm

theorem shellPrefixEnvelope_le_of_exponent
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (α : ℝ) (hα : 1 ≤ α) (hE : HasSieveExponent F c Q α) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
        shellPrefixEnvelope F c Q X Y ≤ C * (X * Y) ^ ε * (Y + X ^ α) := by
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨C0, hC0, hB⟩ := hE (ε / 4) hε4
  set η : ℝ := ε / 4 with hηdef
  have hη : 0 < η := by rw [hηdef]; linarith
  have hηε : η ≤ ε := by rw [hηdef]; linarith
  have hη2ε : 2 * η ≤ ε := by rw [hηdef]; linarith
  have hηe4ε : η + ε / 4 ≤ ε := by rw [hηdef]; linarith
  set K : ℝ := 2 + 1 / (η * Real.log 2) with hKdef
  have hK : 0 < K := by
    rw [hKdef]; exact DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength_small_power_constant_pos hη
  refine ⟨max 1 (2 * K * 2 ^ η + K ^ 3 * (C0 + 1) * 2 ^ (2 * η) * 8 ^ (ε / 4) *
      (4 + 2 ^ α)), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro X Y hX hY
  set L := DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength X with hLdef
  set L' := DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength (2 * Y) with hL'def
  have hX0 : (0 : ℝ) < X := lt_of_lt_of_le one_pos hX
  have hY0 : (0 : ℝ) < Y := lt_of_lt_of_le one_pos hY
  have h2Y1 : (1 : ℝ) ≤ 2 * Y := by linarith
  have hXY1 : (1 : ℝ) ≤ X * Y := by nlinarith [hX, hY]
  have hpowL : (2 : ℝ) ^ L ≤ 2 * X := by rw [hLdef]; exact dyadicLength_pow_le hX
  have hpowL' : (2 : ℝ) ^ L' ≤ 4 * Y := by
    have h := dyadicLength_pow_le h2Y1
    rw [← hL'def] at h
    linarith
  have h2η0 : 0 ≤ (2 : ℝ) ^ η := Real.rpow_nonneg (by norm_num) η
  have hYη0 : 0 ≤ Y ^ η := Real.rpow_nonneg hY0.le η
  have hXa0 : 0 ≤ X ^ α := Real.rpow_nonneg hX0.le α
  have h2a0 : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) α
  have h2Yeta : (2 * Y) ^ η = 2 ^ η * Y ^ η := Real.mul_rpow (by norm_num) hY0.le
  have hYeta : Y ^ η ≤ (X * Y) ^ ε := by
    have hYX : Y ≤ X * Y := by nlinarith [hX0, hY0]
    exact le_trans (Real.rpow_le_rpow hY0.le hYX hη.le)
      (Real.rpow_le_rpow_of_exponent_le hXY1 hηε)
  set Bc : ℝ := C0 * (8 * X * Y) ^ (ε / 4) * (4 * Y + 2 ^ α * X ^ α) with hBcdef
  have hBc0 : 0 ≤ Bc := by rw [hBcdef]; positivity
  have hterm : ∀ i ∈ Finset.range L, ∀ j ∈ Finset.range L',
      B1 F c Q ((2 : ℝ) ^ j) ((2 : ℝ) ^ i) ≤ Bc := by
    intro i hi j hj
    have hiL : i < L := Finset.mem_range.mp hi
    have hjL : j < L' := Finset.mem_range.mp hj
    have hMi : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    have hMj : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hb := hB ((2 : ℝ) ^ j) ((2 : ℝ) ^ i) hMj hMi
    have hpow_i : (2 : ℝ) ^ i ≤ 2 * X :=
      le_trans (pow_le_pow_right₀ (by norm_num) (le_of_lt hiL)) hpowL
    have hpow_j : (2 : ℝ) ^ j ≤ 4 * Y :=
      le_trans (pow_le_pow_right₀ (by norm_num) (le_of_lt hjL)) hpowL'
    have hmn : ((2 : ℝ) ^ j) * ((2 : ℝ) ^ i) ≤ 8 * X * Y := by
      nlinarith [hpow_i, hpow_j, hX0, hY0]
    have hp1 : (((2 : ℝ) ^ j) * ((2 : ℝ) ^ i)) ^ (ε / 4) ≤ (8 * X * Y) ^ (ε / 4) :=
      Real.rpow_le_rpow (by positivity) hmn hε4.le
    have hp2 : (2 : ℝ) ^ j + ((2 : ℝ) ^ i) ^ α ≤ 4 * Y + 2 ^ α * X ^ α := by
      have h1 : ((2 : ℝ) ^ i) ^ α ≤ 2 ^ α * X ^ α := by
        calc ((2 : ℝ) ^ i) ^ α ≤ (2 * X) ^ α :=
              Real.rpow_le_rpow (by positivity) hpow_i (by linarith : (0 : ℝ) ≤ α)
          _ = 2 ^ α * X ^ α := Real.mul_rpow (by norm_num) hX0.le
      linarith
    calc B1 F c Q ((2 : ℝ) ^ j) ((2 : ℝ) ^ i)
        ≤ C0 * (((2 : ℝ) ^ j) * ((2 : ℝ) ^ i)) ^ (ε / 4) *
            ((2 : ℝ) ^ j + ((2 : ℝ) ^ i) ^ α) := hb
      _ ≤ C0 * (8 * X * Y) ^ (ε / 4) * (4 * Y + 2 ^ α * X ^ α) := by
          gcongr
      _ = Bc := by rw [hBcdef]
  have hSum : (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L',
        B1 F c Q ((2 : ℝ) ^ j) ((2 : ℝ) ^ i)) ≤ (L : ℝ) * ((L' : ℝ) * Bc) := by
    calc (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L',
            B1 F c Q ((2 : ℝ) ^ j) ((2 : ℝ) ^ i))
        ≤ ∑ _i ∈ Finset.range L, ∑ _j ∈ Finset.range L', Bc := by
          apply Finset.sum_le_sum; intro i hi
          apply Finset.sum_le_sum; intro j hj
          exact hterm i hi j hj
      _ = (L : ℝ) * ((L' : ℝ) * Bc) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hR : (((L' + 1 : ℕ) : ℝ)) ≤ K * (2 * Y) ^ η := by
    have h := DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength_small_power hη h2Y1
    rw [← hL'def] at h
    push_cast at h
    push_cast
    exact h
  have hP : (L : ℝ) ≤ K * X ^ η := by
    have h := DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength_small_power hη hX
    rw [← hLdef] at h
    push_cast at h
    linarith
  have hP' : (L' : ℝ) ≤ K * (2 * Y) ^ η := by
    have h := DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength_small_power hη h2Y1
    rw [← hL'def] at h
    push_cast at h
    linarith
  have hRle : (((L' + 1 : ℕ) : ℝ)) ≤ K * 2 ^ η * Y ^ η := by
    calc (((L' + 1 : ℕ) : ℝ)) ≤ K * (2 * Y) ^ η := hR
      _ = K * (2 ^ η * Y ^ η) := by rw [h2Yeta]
      _ = K * 2 ^ η * Y ^ η := by ring
  have hP'le : (L' : ℝ) ≤ K * 2 ^ η * Y ^ η := by
    calc (L' : ℝ) ≤ K * (2 * Y) ^ η := hP'
      _ = K * (2 ^ η * Y ^ η) := by rw [h2Yeta]
      _ = K * 2 ^ η * Y ^ η := by ring
  have hRPP : (((L' + 1 : ℕ) : ℝ)) * (L : ℝ) * (L' : ℝ) ≤
      K ^ 3 * 2 ^ (2 * η) * X ^ η * Y ^ (2 * η) := by
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    have hL'0 : (0 : ℝ) ≤ (L' : ℝ) := Nat.cast_nonneg _
    have hK2 : (0 : ℝ) ≤ K * 2 ^ η * Y ^ η := by positivity
    calc (((L' + 1 : ℕ) : ℝ)) * (L : ℝ) * (L' : ℝ)
        ≤ (K * 2 ^ η * Y ^ η) * (K * X ^ η) * (K * 2 ^ η * Y ^ η) := by
          apply mul_le_mul
          · exact mul_le_mul hRle hP hL0 hK2
          · exact hP'le
          · exact hL'0
          · positivity
      _ = K ^ 3 * 2 ^ (2 * η) * X ^ η * Y ^ (2 * η) := by
          have h2 : (2 : ℝ) ^ η * 2 ^ η = 2 ^ (2 * η) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
          have hy : Y ^ η * Y ^ η = Y ^ (2 * η) := by
            rw [← Real.rpow_add hY0]; congr 1; ring
          rw [show (K * 2 ^ η * Y ^ η) * (K * X ^ η) * (K * 2 ^ η * Y ^ η)
              = K ^ 3 * (2 ^ η * 2 ^ η) * X ^ η * (Y ^ η * Y ^ η) by ring, h2, hy]
  have hpart1 : (((L' + 1 : ℕ) : ℝ)) * (2 * (Y + X ^ α)) ≤
      2 * K * 2 ^ η * (X * Y) ^ ε * (Y + X ^ α) := by
    have h1 : (((L' + 1 : ℕ) : ℝ)) ≤ K * 2 ^ η * (X * Y) ^ ε :=
      le_trans hRle (mul_le_mul_of_nonneg_left hYeta (by positivity))
    calc (((L' + 1 : ℕ) : ℝ)) * (2 * (Y + X ^ α))
        ≤ (K * 2 ^ η * (X * Y) ^ ε) * (2 * (Y + X ^ α)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * K * 2 ^ η * (X * Y) ^ ε * (Y + X ^ α) := by ring
  have hcore : X ^ η * Y ^ (2 * η) * (8 * X * Y) ^ (ε / 4) * (4 * Y + 2 ^ α * X ^ α) ≤
      8 ^ (ε / 4) * (4 + 2 ^ α) * (X * Y) ^ ε * (Y + X ^ α) := by
    have h8 : (8 * X * Y) ^ (ε / 4) = 8 ^ (ε / 4) * (X * Y) ^ (ε / 4) := by
      rw [show (8 : ℝ) * X * Y = 8 * (X * Y) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
    have hcomb : X ^ η * Y ^ (2 * η) * (X * Y) ^ (ε / 4) ≤ (X * Y) ^ ε := by
      have heq : X ^ η * Y ^ (2 * η) * (X * Y) ^ (ε / 4)
          = X ^ (η + ε / 4) * Y ^ (2 * η + ε / 4) := by
        rw [Real.mul_rpow hX0.le hY0.le]
        rw [show X ^ η * Y ^ (2 * η) * (X ^ (ε / 4) * Y ^ (ε / 4))
            = (X ^ η * X ^ (ε / 4)) * (Y ^ (2 * η) * Y ^ (ε / 4)) by ring]
        rw [← Real.rpow_add hX0, ← Real.rpow_add hY0]
      rw [heq]
      exact rpow_mul_le_pow hX hY (by positivity) (by positivity) hηe4ε
        (by rw [hηdef]; linarith)
    have hsum : 4 * Y + 2 ^ α * X ^ α ≤ (4 + 2 ^ α) * (Y + X ^ α) := by nlinarith [hXa0, h2a0, hY0.le]
    calc X ^ η * Y ^ (2 * η) * (8 * X * Y) ^ (ε / 4) * (4 * Y + 2 ^ α * X ^ α)
        = 8 ^ (ε / 4) * (X ^ η * Y ^ (2 * η) * (X * Y) ^ (ε / 4)) *
            (4 * Y + 2 ^ α * X ^ α) := by rw [h8]; ring
      _ ≤ 8 ^ (ε / 4) * (X * Y) ^ ε * (4 * Y + 2 ^ α * X ^ α) := by gcongr
      _ ≤ 8 ^ (ε / 4) * (X * Y) ^ ε * ((4 + 2 ^ α) * (Y + X ^ α)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 8 ^ (ε / 4) * (4 + 2 ^ α) * (X * Y) ^ ε * (Y + X ^ α) := by ring
  have hpart2 : (((L' + 1 : ℕ) : ℝ)) * (L : ℝ) * (L' : ℝ) * Bc ≤
      K ^ 3 * (C0 + 1) * 2 ^ (2 * η) * 8 ^ (ε / 4) * (4 + 2 ^ α) * (X * Y) ^ ε *
        (Y + X ^ α) := by
    calc (((L' + 1 : ℕ) : ℝ)) * (L : ℝ) * (L' : ℝ) * Bc
        ≤ (K ^ 3 * 2 ^ (2 * η) * X ^ η * Y ^ (2 * η)) * Bc :=
          mul_le_mul_of_nonneg_right hRPP hBc0
      _ = K ^ 3 * 2 ^ (2 * η) * (X ^ η * Y ^ (2 * η) * (8 * X * Y) ^ (ε / 4) *
            (4 * Y + 2 ^ α * X ^ α)) * C0 := by rw [hBcdef]; ring
      _ ≤ K ^ 3 * 2 ^ (2 * η) * (8 ^ (ε / 4) * (4 + 2 ^ α) * (X * Y) ^ ε *
            (Y + X ^ α)) * C0 := by gcongr
      _ ≤ K ^ 3 * 2 ^ (2 * η) * (8 ^ (ε / 4) * (4 + 2 ^ α) * (X * Y) ^ ε *
            (Y + X ^ α)) * (C0 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = K ^ 3 * (C0 + 1) * 2 ^ (2 * η) * 8 ^ (ε / 4) * (4 + 2 ^ α) * (X * Y) ^ ε *
            (Y + X ^ α) := by ring
  have h1XY : 1 + X + Y ≤ 2 * (Y + X ^ α) := by
    have hXa : X ≤ X ^ α := by
      have h := Real.rpow_le_rpow_of_exponent_le hX hα
      rwa [Real.rpow_one] at h
    linarith
  have hXYe : 0 ≤ (X * Y) ^ ε * (Y + X ^ α) := by
    have : (0 : ℝ) ≤ Y + X ^ α := by linarith [hXa0, hY0.le]
    positivity
  have hnn : (0 : ℝ) ≤ (((L' + 1 : ℕ) : ℝ)) := Nat.cast_nonneg _
  have hfin : shellPrefixEnvelope F c Q X Y ≤
      (2 * K * 2 ^ η + K ^ 3 * (C0 + 1) * 2 ^ (2 * η) * 8 ^ (ε / 4) * (4 + 2 ^ α)) *
        (X * Y) ^ ε * (Y + X ^ α) := by
    rw [shellPrefixEnvelope]
    calc (((L' + 1 : ℕ) : ℝ)) * (1 + X + Y + ∑ i ∈ Finset.range L,
            ∑ j ∈ Finset.range L', B1 F c Q ((2 : ℝ) ^ j) ((2 : ℝ) ^ i))
        ≤ (((L' + 1 : ℕ) : ℝ)) * (1 + X + Y + (L : ℝ) * ((L' : ℝ) * Bc)) :=
          mul_le_mul_of_nonneg_left (by linarith [hSum]) hnn
      _ ≤ (((L' + 1 : ℕ) : ℝ)) * (2 * (Y + X ^ α) + (L : ℝ) * ((L' : ℝ) * Bc)) :=
          mul_le_mul_of_nonneg_left (by linarith [h1XY]) hnn
      _ = (((L' + 1 : ℕ) : ℝ)) * (2 * (Y + X ^ α)) +
            (((L' + 1 : ℕ) : ℝ)) * ((L : ℝ) * ((L' : ℝ) * Bc)) := by ring
      _ ≤ 2 * K * 2 ^ η * (X * Y) ^ ε * (Y + X ^ α) +
            K ^ 3 * (C0 + 1) * 2 ^ (2 * η) * 8 ^ (ε / 4) * (4 + 2 ^ α) * (X * Y) ^ ε *
              (Y + X ^ α) := by
          apply add_le_add hpart1
          calc (((L' + 1 : ℕ) : ℝ)) * ((L : ℝ) * ((L' : ℝ) * Bc))
              = (((L' + 1 : ℕ) : ℝ)) * (L : ℝ) * (L' : ℝ) * Bc := by ring
            _ ≤ _ := hpart2
      _ = (2 * K * 2 ^ η + K ^ 3 * (C0 + 1) * 2 ^ (2 * η) * 8 ^ (ε / 4) * (4 + 2 ^ α)) *
            (X * Y) ^ ε * (Y + X ^ α) := by ring
  calc shellPrefixEnvelope F c Q X Y
      ≤ (2 * K * 2 ^ η + K ^ 3 * (C0 + 1) * 2 ^ (2 * η) * 8 ^ (ε / 4) * (4 + 2 ^ α)) *
          (X * Y) ^ ε * (Y + X ^ α) := hfin
    _ ≤ max 1 (2 * K * 2 ^ η + K ^ 3 * (C0 + 1) * 2 ^ (2 * η) * 8 ^ (ε / 4) * (4 + 2 ^ α)) *
          (X * Y) ^ ε * (Y + X ^ α) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          (by linarith [hXa0, hY0.le])

private lemma core_bound
    {M N K n α ε : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hK : 1 ≤ K) (hKM : K ≤ M)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * N) (hα : 1 ≤ α) (hα₂ : α ≤ 2) (hε : 0 < ε) :
    (M * N * n) ^ (ε/5) * ((K * n^2) * N) ^ (ε/5) * Real.sqrt (M/K) * (N + (K * n^2) ^ α)
      ≤ 8 ^ (ε/5) * (M * N) ^ ε *
          (n^4 * Real.sqrt M * K ^ (α - 1/2) + n^4 * Real.sqrt (M/K) * N) := by
  have hM0 : (0:ℝ) < M := lt_of_lt_of_le one_pos hM
  have hN0 : (0:ℝ) < N := lt_of_lt_of_le one_pos hN
  have hK0 : (0:ℝ) < K := lt_of_lt_of_le one_pos hK
  have hn0 : (0:ℝ) < n := lt_of_lt_of_le one_pos hn1
  have hm0 : (0:ℝ) < ε/5 := by linarith
  have hm0' : (0:ℝ) ≤ ε/5 := hm0.le
  have hsq : Real.sqrt (M/K) * K^α = Real.sqrt M * K^(α - 1/2) := by
    rw [Real.sqrt_div hM0.le K, Real.sqrt_eq_rpow M, Real.sqrt_eq_rpow K, Real.rpow_sub hK0]
    field_simp
  have hAB : (M*N*n)^(ε/5) * ((K*n^2)*N)^(ε/5) ≤ 8^(ε/5) * M^(2*(ε/5)) * N^ε := by
    rw [show (M*N*n)^(ε/5) * ((K*n^2)*N)^(ε/5) = (M*K*N^2*n^3)^(ε/5) by
      rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring]
    have hbase : M*K*N^2*n^3 ≤ 8*M^2*N^5 := by
      have hMK : M*K ≤ M*M := mul_le_mul_of_nonneg_left hKM hM0.le
      have hn3 : n^3 ≤ (2*N)^3 := pow_le_pow_left₀ hn0.le hn2 3
      have step : M*K*N^2*n^3 ≤ (M*M)*N^2*(2*N)^3 :=
        mul_le_mul (mul_le_mul hMK le_rfl (by positivity) (by positivity)) hn3
          (by positivity) (by positivity)
      calc M*K*N^2*n^3 ≤ (M*M)*N^2*(2*N)^3 := step
        _ = 8*M^2*N^5 := by ring
    calc (M*K*N^2*n^3)^(ε/5) ≤ (8*M^2*N^5)^(ε/5) :=
          Real.rpow_le_rpow (by positivity) hbase hm0'
      _ = 8^(ε/5) * M^(2*(ε/5)) * N^ε := by
          rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
          rw [← Real.rpow_natCast_mul hM0.le 2 (ε/5),
              ← Real.rpow_natCast_mul hN0.le 5 (ε/5)]
          rw [show (↑(5:ℕ):ℝ) * (ε/5) = ε by push_cast; ring]
          norm_num
  have hKpow : (K * n^2)^α ≤ K^α * n^4 := by
    have h1 : (K * n^2)^α = K^α * n^(2*α) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast_mul hn0.le 2 α]
      norm_num
    rw [h1, ← Real.rpow_natCast n 4]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : 2*α ≤ 4))
      (Real.rpow_nonneg hK0.le α)
  have hMle : M^(2*(ε/5)) ≤ M^ε :=
    Real.rpow_le_rpow_of_exponent_le hM (by linarith : 2*(ε/5) ≤ ε)
  have hn4 : (1:ℝ) ≤ n^4 := one_le_pow₀ hn1
  have hstep1 : (M * N * n) ^ (ε/5) * ((K * n^2) * N) ^ (ε/5) * Real.sqrt (M/K) * (N + (K * n^2) ^ α)
      ≤ 8^(ε/5) * M^(2*(ε/5)) * N^ε * Real.sqrt (M/K) * (N + K^α * n^4) := by
    have h2 : N + (K*n^2)^α ≤ N + K^α*n^4 := by linarith [hKpow]
    have hs : 0 ≤ Real.sqrt (M/K) := Real.sqrt_nonneg _
    have h0 : 0 ≤ 8^(ε/5) * M^(2*(ε/5)) * N^ε := by positivity
    calc (M*N*n)^(ε/5) * ((K*n^2)*N)^(ε/5) * Real.sqrt (M/K) * (N + (K*n^2)^α)
        = ((M*N*n)^(ε/5) * ((K*n^2)*N)^(ε/5)) * (Real.sqrt (M/K) * (N + (K*n^2)^α)) := by ring
      _ ≤ (8^(ε/5) * M^(2*(ε/5)) * N^ε) * (Real.sqrt (M/K) * (N + K^α*n^4)) :=
          mul_le_mul hAB (mul_le_mul_of_nonneg_left h2 hs) (by positivity) h0
      _ = 8^(ε/5) * M^(2*(ε/5)) * N^ε * Real.sqrt (M/K) * (N + K^α * n^4) := by ring
  have hstep2 : 8^(ε/5) * M^(2*(ε/5)) * N^ε * Real.sqrt (M/K) * (N + K^α * n^4)
      = 8^(ε/5) * M^(2*(ε/5)) * N^ε * (Real.sqrt (M/K) * N + Real.sqrt M * K^(α-1/2) * n^4) := by
    have hh : Real.sqrt (M/K) * (K^α * n^4) = Real.sqrt M * K^(α-1/2) * n^4 := by
      rw [← mul_assoc, hsq]
    calc 8^(ε/5) * M^(2*(ε/5)) * N^ε * Real.sqrt (M/K) * (N + K^α * n^4)
        = 8^(ε/5) * M^(2*(ε/5)) * N^ε * (Real.sqrt (M/K) * N + Real.sqrt (M/K) * (K^α * n^4)) := by
          ring
      _ = 8^(ε/5) * M^(2*(ε/5)) * N^ε * (Real.sqrt (M/K) * N + Real.sqrt M * K^(α-1/2) * n^4) := by
          rw [hh]
  have hstep3 : 8^(ε/5) * M^(2*(ε/5)) * N^ε * (Real.sqrt (M/K) * N + Real.sqrt M * K^(α-1/2) * n^4)
      ≤ 8^(ε/5) * M^ε * N^ε *
          (n^4 * Real.sqrt M * K ^ (α - 1/2) + n^4 * Real.sqrt (M/K) * N) := by
    have hA : Real.sqrt (M/K) * N ≤ n^4 * Real.sqrt (M/K) * N := by
      have h := mul_le_mul_of_nonneg_right hn4 (by positivity : (0:ℝ) ≤ Real.sqrt (M/K) * N)
      simpa [one_mul, mul_assoc] using h
    have hB : Real.sqrt M * K^(α-1/2) * n^4 ≤ n^4 * Real.sqrt M * K^(α-1/2) :=
      le_of_eq (by ring)
    have hAB' : Real.sqrt (M/K) * N + Real.sqrt M * K^(α-1/2) * n^4 ≤
        n^4 * Real.sqrt M * K^(α-1/2) + n^4 * Real.sqrt (M/K) * N :=
      le_trans (add_le_add hA hB) (le_of_eq (by ring))
    have hmain : M^(2*(ε/5)) * (Real.sqrt (M/K) * N + Real.sqrt M * K^(α-1/2) * n^4) ≤
        M^ε * (n^4 * Real.sqrt M * K ^ (α - 1/2) + n^4 * Real.sqrt (M/K) * N) := by
      have h1 : M^(2*(ε/5)) * (Real.sqrt (M/K) * N + Real.sqrt M * K^(α-1/2) * n^4) ≤
          M^ε * (Real.sqrt (M/K) * N + Real.sqrt M * K^(α-1/2) * n^4) :=
        mul_le_mul hMle le_rfl (by positivity) (Real.rpow_nonneg hM0.le ε)
      have h2 : M^ε * (Real.sqrt (M/K) * N + Real.sqrt M * K^(α-1/2) * n^4) ≤
          M^ε * (n^4 * Real.sqrt M * K ^ (α - 1/2) + n^4 * Real.sqrt (M/K) * N) :=
        mul_le_mul_of_nonneg_left hAB' (Real.rpow_nonneg hM0.le ε)
      exact le_trans h1 h2
    calc 8^(ε/5) * M^(2*(ε/5)) * N^ε * (Real.sqrt (M/K) * N + Real.sqrt M * K^(α-1/2) * n^4)
        = (8^(ε/5) * N^ε) * (M^(2*(ε/5)) * (Real.sqrt (M/K) * N + Real.sqrt M * K^(α-1/2) * n^4)) := by
          ring
      _ ≤ (8^(ε/5) * N^ε) * (M^ε * (n^4 * Real.sqrt M * K ^ (α - 1/2) + n^4 * Real.sqrt (M/K) * N)) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = 8^(ε/5) * M^ε * N^ε *
          (n^4 * Real.sqrt M * K ^ (α - 1/2) + n^4 * Real.sqrt (M/K) * N) := by ring
  have hstep4 : 8^(ε/5) * M^ε * N^ε *
          (n^4 * Real.sqrt M * K ^ (α - 1/2) + n^4 * Real.sqrt (M/K) * N)
      = 8 ^ (ε/5) * (M * N) ^ ε *
          (n^4 * Real.sqrt M * K ^ (α - 1/2) + n^4 * Real.sqrt (M/K) * N) := by
    rw [Real.mul_rpow hM0.le hN0.le]; ring
  calc (M * N * n) ^ (ε/5) * ((K * n^2) * N) ^ (ε/5) * Real.sqrt (M/K) * (N + (K * n^2) ^ α)
      ≤ 8^(ε/5) * M^(2*(ε/5)) * N^ε * Real.sqrt (M/K) * (N + K^α * n^4) := hstep1
    _ = 8^(ε/5) * M^(2*(ε/5)) * N^ε * (Real.sqrt (M/K) * N + Real.sqrt M * K^(α-1/2) * n^4) := hstep2
    _ ≤ 8^(ε/5) * M^ε * N^ε *
          (n^4 * Real.sqrt M * K ^ (α - 1/2) + n^4 * Real.sqrt (M/K) * N) := hstep3
    _ = 8 ^ (ε/5) * (M * N) ^ ε *
          (n^4 * Real.sqrt M * K ^ (α - 1/2) + n^4 * Real.sqrt (M/K) * N) := hstep4

theorem cancelledMainTerms_le_of_exponent
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : NormalizedFamilyData Q) (W : ℝ → ℝ) (hW : SieveWeight W) (kappa : ℂ)
    (α : ℝ) (hα : 1 ≤ α) (hα₂ : α ≤ 2) (hE : HasSieveExponent F c Q α) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ M N K : ℝ, 1 ≤ M → 1 ≤ N → 1 ≤ K → K ≤ M →
      ∀ d : Ideal (𝓞 F), Squarefree d → d ⊔ D.bad = ⊤ →
        (Ideal.absNorm d : ℝ) ≤ 2 * N →
      ∀ g : Q.G, ∀ lam : Ideal (𝓞 F) → ℂ,
        ‖cancelledMainTerms Q D.bad W kappa M N K d g lam‖ ≤
          C * (Ideal.absNorm d : ℝ) ^ (4 : ℕ) * (M * N) ^ ε *
            (Real.sqrt M * K ^ (α - 1 / 2) + Real.sqrt (M / K) * N) *
            energy F c N lam := by
  intro ε hε
  set m : ℝ := ε / 5 with hm
  have hmpos : 0 < m := by rw [hm]; linarith
  have hm5 : 5 * m = ε := by rw [hm]; ring
  obtain ⟨C₁, hC₁, h5⟩ := cancelledMainTerms_le_envelope Q D W hW kappa m hmpos
  obtain ⟨C₂, hC₂, h4⟩ := shellPrefixEnvelope_le_of_exponent Q α hα hE m hmpos
  refine ⟨C₁ * C₂ * 8 ^ m, by positivity, ?_⟩
  intro M N K hM hN hK hKM d hd hdb hdn g lam
  set n : ℝ := (Ideal.absNorm d : ℝ) with hn
  set S : ℝ := shellPrefixEnvelope F c Q (K * n ^ 2) N with hS
  set E : ℝ := energy F c N lam with hE
  have hd_ne : d ≠ ⊥ := by simpa using hd.ne_zero
  have hnd0 : Ideal.absNorm d ≠ 0 := fun h => hd_ne (Ideal.absNorm_eq_zero_iff.mp h)
  have hn1 : (1 : ℝ) ≤ n := by
    rw [hn]
    have : (1 : ℕ) ≤ Ideal.absNorm d := Nat.one_le_iff_ne_zero.mpr hnd0
    exact_mod_cast this
  have hX1 : (1 : ℝ) ≤ K * n ^ 2 := by
    have h2 : (1 : ℝ) ≤ n ^ 2 := one_le_pow₀ hn1
    have := mul_le_mul hK h2 (by norm_num) (by linarith : (0 : ℝ) ≤ K)
    simpa using this
  have h5' := h5 M N K hM hN hK hKM d hd hdb hdn g lam
  have h4' := h4 (K * n ^ 2) N hX1 hN
  have hcore := core_bound hM hN hK hKM hn1 (by rw [hn]; exact hdn) hα hα₂ hε
  have hE0 : 0 ≤ E := by rw [hE]; rw [energy]; positivity
  calc ‖cancelledMainTerms Q D.bad W kappa M N K d g lam‖
      ≤ C₁ * (M * N * n) ^ m * Real.sqrt (M / K) * S * E := h5'
    _ ≤ C₁ * (M * N * n) ^ m * Real.sqrt (M / K) *
          (C₂ * ((K * n ^ 2) * N) ^ m * (N + (K * n ^ 2) ^ α)) * E := by
        gcongr
    _ = C₁ * C₂ * ((M * N * n) ^ m * ((K * n ^ 2) * N) ^ m * Real.sqrt (M / K) *
          (N + (K * n ^ 2) ^ α)) * E := by ring
    _ ≤ C₁ * C₂ * (8 ^ m * (M * N) ^ ε *
          (n ^ 4 * Real.sqrt M * K ^ (α - 1 / 2) + n ^ 4 * Real.sqrt (M / K) * N)) * E := by
        gcongr
    _ = (C₁ * C₂ * 8 ^ m) * n ^ 4 * (M * N) ^ ε *
          (Real.sqrt M * K ^ (α - 1 / 2) + Real.sqrt (M / K) * N) * E := by ring

end DedekindZetaZeroFree.LargeSieve.Sieve.MainBoundary

end

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.GcdPairRowCharacterIdentity
section






namespace DedekindZetaZeroFree.LargeSieve.Bilinear

open scoped NumberField Classical
open DedekindZetaZeroFree

variable {F : Type} [Field F] [NumberField F]

private theorem sup_mul_eq_top {I X Y : Ideal (𝓞 F)}
    (hX : I ⊔ X = ⊤) (hY : I ⊔ Y = ⊤) : I ⊔ X * Y = ⊤ :=
  ((Ideal.isCoprime_iff_sup_eq.mpr hX).mul_right
    (Ideal.isCoprime_iff_sup_eq.mpr hY)).sup_eq

private theorem le_of_dvd_ideal {X Y : Ideal (𝓞 F)} (h : X ∣ Y) : Y ≤ X := by
  obtain ⟨k, hk⟩ := h
  rw [hk]
  exact Ideal.mul_le_left

variable {c : Ideal (𝓞 F)}

theorem pairRowTransport
    (hc : c ≠ ⊥) (Q : QuadraticHeckeFamily F c)
    {q : Ideal (𝓞 F)} (hq : q ≠ ⊥) (hcq : c ∣ q)
    (hcontrol : ∀ b : Ideal (𝓞 F), Squarefree b → b ⊔ c = ⊤ →
      Q.cond b ∣ b * q ∧ b ∣ Q.cond b * q)
    {d u v : Ideal (𝓞 F)}
    (hd0 : d ≠ ⊥) (hu0 : u ≠ ⊥) (hv0 : v ≠ ⊥)
    (hd : Squarefree d) (hu : Squarefree u) (hv : Squarefree v)
    (hdu : Squarefree (d * u)) (hdv : Squarefree (d * v))
    (hduc : (d * u) ⊔ c = ⊤) (hdvc : (d * v) ⊔ c = ⊤)
    (huv : u ⊔ v = ⊤) (hduv : d ⊔ (u * v) = ⊤)
    (hclass : Q.cls (d * u) = Q.cls (d * v)) :
    ∃ ψ : RayClassCharacter F (u * v), ψ.IsPrimitive ∧
      (∀ I : Ideal (𝓞 F), I ⊔ (Q.cond u * Q.cond v) = ⊤ →
        ψ I = (Q.χ u) I * starRingEnd ℂ ((Q.χ v) I)) ∧
      (∀ I : Ideal (𝓞 F), I ⊔ (q * d) = ⊤ →
        (Q.χ (d * u)) I * starRingEnd ℂ ((Q.χ (d * v)) I) = ψ I ∧
          ψ I = (Q.χ u) I * starRingEnd ℂ ((Q.χ v) I)) := by

  have hdc : d ⊔ c = ⊤ := by
    rw [eq_top_iff]
    calc ⊤ = d * u ⊔ c := hduc.symm
      _ ≤ d ⊔ c := sup_le_sup_right Ideal.mul_le_left c
  have huc : u ⊔ c = ⊤ := by
    rw [eq_top_iff]
    calc ⊤ = d * u ⊔ c := hduc.symm
      _ ≤ u ⊔ c := sup_le_sup_right Ideal.mul_le_right c
  have hvc : v ⊔ c = ⊤ := by
    rw [eq_top_iff]
    calc ⊤ = d * v ⊔ c := hdvc.symm
      _ ≤ v ⊔ c := sup_le_sup_right Ideal.mul_le_right c

  have hclsu : Q.cls u = Q.cls v :=
    (ClassTwists.cls_mul_eq_iff Q d u v hdc huc hvc hduc hdvc).mp hclass
  obtain ⟨ψ, hψprim, hψagr⟩ := Q.product_primitive u v hu huc hv hvc huv hclsu

  have hsup : d * u ⊔ d * v = d := by
    rw [← Ideal.mul_sup, huv, Ideal.mul_top]
  have hau : d * u = (d * u ⊔ d * v) * u := by rw [hsup]
  have hbv : d * v = (d * u ⊔ d * v) * v := by rw [hsup]
  obtain ⟨-, hagree, -, -, -⟩ :=
    rawGcdPairTransport hc Q hdu hdv hduc hdvc hclass hau hbv
  refine ⟨ψ, hψprim, fun I hI => hψagr I hI, ?_⟩
  intro I hI
  by_cases hIbot : I = ⊥
  · subst hIbot
    simp [RayOperations.map_bot]
  · have hIq : I ⊔ q = ⊤ := by
      rw [eq_top_iff]
      calc ⊤ = I ⊔ (q * d) := hI.symm
        _ ≤ I ⊔ q := sup_le_sup_left Ideal.mul_le_left I
    have hId : I ⊔ d = ⊤ := by
      rw [eq_top_iff]
      calc ⊤ = I ⊔ (q * d) := hI.symm
        _ ≤ I ⊔ d := sup_le_sup_left Ideal.mul_le_right I
    have hIc : I ⊔ c = ⊤ := by
      rw [eq_top_iff]
      calc ⊤ = I ⊔ q := hIq.symm
        _ ≤ I ⊔ c := sup_le_sup_left (le_of_dvd_ideal hcq) I
    by_cases hIuv : I ⊔ (u * v) = ⊤
    ·
      have hIu : I ⊔ u = ⊤ := by
        rw [eq_top_iff]
        calc ⊤ = I ⊔ (u * v) := hIuv.symm
          _ ≤ I ⊔ u := sup_le_sup_left Ideal.mul_le_left I
      have hIv : I ⊔ v = ⊤ := by
        rw [eq_top_iff]
        calc ⊤ = I ⊔ (u * v) := hIuv.symm
          _ ≤ I ⊔ v := sup_le_sup_left Ideal.mul_le_right I
      have hIdu : I ⊔ (d * u) = ⊤ := sup_mul_eq_top hId hIu
      have hIdv : I ⊔ (d * v) = ⊤ := sup_mul_eq_top hId hIv
      have hIconddu : I ⊔ Q.cond (d * u) = ⊤ := by
        rw [eq_top_iff]
        calc ⊤ = I ⊔ ((d * u) * q) := (sup_mul_eq_top hIdu hIq).symm
          _ ≤ I ⊔ Q.cond (d * u) :=
              sup_le_sup_left (le_of_dvd_ideal (hcontrol (d * u) hdu hduc).1) I
      have hIconddv : I ⊔ Q.cond (d * v) = ⊤ := by
        rw [eq_top_iff]
        calc ⊤ = I ⊔ ((d * v) * q) := (sup_mul_eq_top hIdv hIq).symm
          _ ≤ I ⊔ Q.cond (d * v) :=
              sup_le_sup_left (le_of_dvd_ideal (hcontrol (d * v) hdv hdvc).1) I
      have hIcondu : I ⊔ Q.cond u = ⊤ := by
        rw [eq_top_iff]
        calc ⊤ = I ⊔ (u * q) := (sup_mul_eq_top hIu hIq).symm
          _ ≤ I ⊔ Q.cond u :=
              sup_le_sup_left (le_of_dvd_ideal (hcontrol u hu huc).1) I
      have hIcondv : I ⊔ Q.cond v = ⊤ := by
        rw [eq_top_iff]
        calc ⊤ = I ⊔ (v * q) := (sup_mul_eq_top hIv hIq).symm
          _ ≤ I ⊔ Q.cond v :=
              sup_le_sup_left (le_of_dvd_ideal (hcontrol v hv hvc).1) I
      have hIR : I ⊔ (c * (d * u) * (d * v) * Q.cond (d * u) * Q.cond (d * v) *
          Q.cond u * Q.cond v) = ⊤ :=
        sup_mul_eq_top
          (sup_mul_eq_top
            (sup_mul_eq_top
              (sup_mul_eq_top
                (sup_mul_eq_top
                  (sup_mul_eq_top hIc hIdu) hIdv) hIconddu) hIconddv) hIcondu) hIcondv
      have hval : (Q.χ (d * u)) I * (Q.χ (d * v)) I = (Q.χ u) I * (Q.χ v) I :=
        hagree I hIbot hIR
      have hcjv : (starRingEnd ℂ) ((Q.χ (d * v)) I) = (Q.χ (d * v)) I :=
        quadraticFamily_conj Q hdv hdvc I
      have hcjv' : (starRingEnd ℂ) ((Q.χ v) I) = (Q.χ v) I :=
        quadraticFamily_conj Q hv hvc I
      have hpsi : ψ I = (Q.χ u) I * starRingEnd ℂ ((Q.χ v) I) :=
        hψagr I (sup_mul_eq_top hIcondu hIcondv)
      exact ⟨by rw [hcjv, hval, ← hcjv', hpsi], by rw [hpsi]⟩
    ·
      have hor : I ⊔ u ≠ ⊤ ∨ I ⊔ v ≠ ⊤ := by
        by_contra h
        push Not at h
        exact hIuv (sup_mul_eq_top h.1 h.2)
      have hzpsi : ψ I = 0 := (ψ.eq_zero_iff' I).mpr (Or.inr hIuv)
      rcases hor with hune | hvne
      · have hcu : I ⊔ Q.cond u ≠ ⊤ := by
          intro hc
          refine hune ?_
          rw [eq_top_iff]
          calc ⊤ = I ⊔ (Q.cond u * q) := (sup_mul_eq_top hc hIq).symm
            _ ≤ I ⊔ u := sup_le_sup_left (le_of_dvd_ideal (hcontrol u hu huc).2) I
        have hcdu : I ⊔ Q.cond (d * u) ≠ ⊤ := by
          intro hc
          refine hune ?_
          rw [eq_top_iff]
          calc ⊤ = I ⊔ (Q.cond (d * u) * q) := (sup_mul_eq_top hc hIq).symm
            _ ≤ I ⊔ (d * u) :=
                sup_le_sup_left (le_of_dvd_ideal (hcontrol (d * u) hdu hduc).2) I
            _ ≤ I ⊔ u := sup_le_sup_left Ideal.mul_le_right I
        have hzu : (Q.χ u) I = 0 := ((Q.χ u).eq_zero_iff' I).mpr (Or.inr hcu)
        have hzdu : (Q.χ (d * u)) I = 0 := ((Q.χ (d * u)).eq_zero_iff' I).mpr (Or.inr hcdu)
        exact ⟨by simp [hzdu, hzpsi], by simp [hzpsi, hzu]⟩
      · have hcv : I ⊔ Q.cond v ≠ ⊤ := by
          intro hc
          refine hvne ?_
          rw [eq_top_iff]
          calc ⊤ = I ⊔ (Q.cond v * q) := (sup_mul_eq_top hc hIq).symm
            _ ≤ I ⊔ v := sup_le_sup_left (le_of_dvd_ideal (hcontrol v hv hvc).2) I
        have hcdv : I ⊔ Q.cond (d * v) ≠ ⊤ := by
          intro hc
          refine hvne ?_
          rw [eq_top_iff]
          calc ⊤ = I ⊔ (Q.cond (d * v) * q) := (sup_mul_eq_top hc hIq).symm
            _ ≤ I ⊔ (d * v) :=
                sup_le_sup_left (le_of_dvd_ideal (hcontrol (d * v) hdv hdvc).2) I
            _ ≤ I ⊔ v := sup_le_sup_left Ideal.mul_le_right I
        have hzv : (Q.χ v) I = 0 := ((Q.χ v).eq_zero_iff' I).mpr (Or.inr hcv)
        have hzdv : (Q.χ (d * v)) I = 0 := ((Q.χ (d * v)).eq_zero_iff' I).mpr (Or.inr hcdv)
        exact ⟨by simp [hzdv, hzpsi], by simp [hzpsi, hzv]⟩

end DedekindZetaZeroFree.LargeSieve.Bilinear

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.SevenTermApproximation
section











/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/

noncomputable section
open scoped NumberField Classical ContDiff BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}

structure Context (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c) where
  D : Sieve.AllIndexNormalizedFamilyData Q
  core : D.bad = c
  hF : NumberField.IsTotallyComplex F
  M : ℝ
  N : ℝ
  K : ℝ
  δ : ℝ
  W : ℝ → ℝ
  hW : Sieve.SieveWeight W
  d : Ideal (𝓞 F)
  hd0 : d ≠ ⊥
  hd : Squarefree d
  hdc : d ⊔ c = ⊤
  g : Q.G
  lam : Ideal (𝓞 F) → ℂ

variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

def norm (a : Ideal (𝓞 F)) : ℝ := Ideal.absNorm a

namespace Context

def source (C : Context Q) (x : ℝ) : ℂ := C.W x

def kappa (C : Context Q) : ℂ :=
  SquareSecondPass.kappa (principalHeckeData F C.hF)

def mass (C : Context Q) : ℂ := ∫ t in Set.Ioi (0 : ℝ), C.source (t ^ 2)

def origin (C : Context Q) : ℂ :=
  -(2 : ℂ) ^ (principalComplexPlaces F - 1) * C.kappa * mellin C.source 1

def estimatePrefactor (C : Context Q) : ℝ := norm C.d * C.M / C.N

def Y1 (C : Context Q) (B : ℝ) (e : Ideal (𝓞 F)) : ℝ :=
  C.N * Real.sqrt (norm e) / (norm C.d * Real.sqrt (2 * B * C.M)) *
    Real.rpow (C.M * C.N) (-C.δ)

def Z1 (C : Context Q) (B : ℝ) (e : Ideal (𝓞 F)) : ℝ :=
  C.N * Real.sqrt (norm e) / (norm C.d * Real.sqrt (B * C.M)) *
    Real.rpow (C.M * C.N) C.δ

def Y2 (C : Context Q) (B : ℝ) : ℝ :=
  Real.sqrt (C.M / (2 * B)) * Real.rpow (C.M * C.N) (-C.δ)

def Z2 (C : Context Q) (B : ℝ) : ℝ :=
  Real.sqrt (C.M / B) * Real.rpow (C.M * C.N) C.δ

def L1 (C : Context Q) : ℝ := 8 * Real.rpow (C.M * C.N) (2 * C.δ)

def L2 (C : Context Q) : ℝ := C.L1

def columns (C : Context Q) : Finset (Ideal (𝓞 F)) :=
  (Sieve.idealAdmissibleFinset F c (2 * C.N / norm C.d)).filter
    (fun u => C.d * u ∈ Sieve.paperShell F c C.N ∧ Q.cls (C.d * u) = C.g)

structure ValidPair (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F)) : Prop where
  hu0 : p.1 ≠ ⊥
  hv0 : p.2 ≠ ⊥
  hu : Squarefree p.1
  hv : Squarefree p.2
  huc : p.1 ⊔ c = ⊤
  hvc : p.2 ⊔ c = ⊤
  hdu : Squarefree (C.d * p.1)
  hdv : Squarefree (C.d * p.2)
  hduc : (C.d * p.1) ⊔ c = ⊤
  hdvc : (C.d * p.2) ⊔ c = ⊤
  huv : p.1 ⊔ p.2 = ⊤
  hduv : C.d ⊔ (p.1 * p.2) = ⊤
  hclass : Q.cls (C.d * p.1) = Q.cls (C.d * p.2)
  hquotientClass : Q.cls p.1 = Q.cls p.2
  offDiagonal : p.1 * p.2 ≠ ⊤

def pairs (C : Context Q) : Finset (Ideal (𝓞 F) × Ideal (𝓞 F)) :=
  (C.columns ×ˢ C.columns).filter (ValidPair C)

 theorem transport_exists (C : Context Q)
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : ValidPair C p) :
    ∃ ψ : DedekindZetaZeroFree.RayClassCharacter F (p.1 * p.2),
      ψ.IsPrimitive ∧
      (∀ I, I ⊔ (Q.cond p.1 * Q.cond p.2) = ⊤ →
        ψ I = (Q.χ p.1) I * starRingEnd ℂ ((Q.χ p.2) I)) ∧
      (∀ I, I ⊔ (c * C.d) = ⊤ →
        (Q.χ (C.d * p.1)) I * starRingEnd ℂ ((Q.χ (C.d * p.2)) I) = ψ I ∧
          ψ I = (Q.χ p.1) I * starRingEnd ℂ ((Q.χ p.2) I)) := by
  apply pairRowTransport C.D.original_ne_bot Q
    (q := c) (by simpa only [C.core] using C.D.bad_ne_bot) (dvd_refl c)
    (fun b hb hbc => ?_) C.hd0 hp.hu0 hp.hv0 C.hd hp.hu hp.hv
    hp.hdu hp.hdv hp.hduc hp.hdvc hp.huv hp.hduv hp.hclass
  have h := And.intro (C.D.all_conductor_dvd b hb hbc) (C.D.all_index_dvd b hb hbc)
  simpa only [C.core] using h

def primitive (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F))
    (hp : ValidPair C p) : DedekindZetaZeroFree.RayClassCharacter F (p.1 * p.2) :=
  (transport_exists C p hp).choose

theorem primitive_spec (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F))
    (hp : ValidPair C p) :
    (C.primitive p hp).IsPrimitive ∧
      (∀ I, I ⊔ (Q.cond p.1 * Q.cond p.2) = ⊤ →
        C.primitive p hp I = (Q.χ p.1) I * starRingEnd ℂ ((Q.χ p.2) I)) ∧
      (∀ I, I ⊔ (c * C.d) = ⊤ →
        (Q.χ (C.d * p.1)) I * starRingEnd ℂ ((Q.χ (C.d * p.2)) I) =
          C.primitive p hp I ∧
          C.primitive p hp I = (Q.χ p.1) I * starRingEnd ℂ ((Q.χ p.2) I)) :=
  (transport_exists C p hp).choose_spec

theorem primitive_quadratic (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F))
    (hp : ValidPair C p) (I : Ideal (𝓞 F)) :
    (C.primitive p hp I) ^ 3 = C.primitive p hp I :=
  ((primitiveProductQuadratic Q hp.hu0 hp.hv0 hp.hu hp.hv hp.huc hp.hvc hp.huv
    hp.hquotientClass (C.primitive p hp) (C.primitive_spec p hp).2.1).1 I).2.2.1

def pairSum (C : Context Q)
    (f : (p : Ideal (𝓞 F) × Ideal (𝓞 F)) → ValidPair C p → ℂ) : ℂ :=
  ∑ p ∈ C.pairs, if hp : ValidPair C p then f p hp else 0

def coefficient (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F)) : ℂ :=
  C.lam (C.d * p.1) * star (C.lam (C.d * p.2))

def mobiusDivisors (C : Context Q) : Finset (Ideal (𝓞 F)) :=
  idealDivisors (c * C.d).radical

def dualScale (C : Context Q) (e : Ideal (𝓞 F))
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) : ℝ := norm e * norm (p.1 * p.2) / C.M

def prefactor (C : Context Q) (e : Ideal (𝓞 F))
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : ValidPair C p) : ℂ :=
  (UniqueFactorizationMonoid.moebius e : ℂ) * C.primitive p hp e *
    ((C.M : ℂ) / ((norm e : ℂ) * (Real.sqrt (norm (p.1 * p.2)) : ℂ)))

def largeDensity (j : Ideal (𝓞 F)) (Z : ℝ) : ℂ :=
  ∑ f ∈ (idealDivisors j).filter (fun f => Z < norm f),
    (UniqueFactorizationMonoid.moebius f : ℂ) / (norm f : ℂ)

def originDivisors (j : Ideal (𝓞 F)) (Z : ℝ) : ℂ :=
  ∑ f ∈ (idealDivisors j).filter (fun f => norm f ≤ Z),
    (UniqueFactorizationMonoid.moebius f : ℂ)

def middle (k : ℝ → ℂ) (j : Ideal (𝓞 F)) (T Y Z L : ℝ) : ℂ :=
  ∑ f ∈ (idealDivisors j).filter (fun f => Y < norm f ∧ norm f ≤ Z),
    (UniqueFactorizationMonoid.moebius f : ℂ) * (T / norm f : ℂ) *
      ∑ b ∈ (boundedNormIdeals F L).filter (fun b => b ≠ ⊥),
        k (norm b * T / norm f)

def originalKernel (C : Context Q) : ℝ → ℂ :=
  fieldTransform (principalDiscriminant F) (principalComplexPlaces F)
    (fun x => C.source (x ^ 2))

def reflectedKernel (C : Context Q) : ℝ → ℂ :=
  SquareSecondPass.reflectedTransform (principalDiscriminant F)
    (principalComplexPlaces F) C.source

def originalRows (C : Context Q) (B : ℝ) (unit : Bool := false) : Finset (Ideal (𝓞 F)) :=
  if unit then ReflectedSigma4.unitRows c (c * C.d) C.K
  else sigma4DyadicRows F (c * C.d) C.K B

def reflectedCoreRows (C : Context Q) (B : ℝ) (unit : Bool := false) :
    Finset (Ideal (𝓞 F)) :=
  if unit then ReflectedSigma4.unitRows c c C.K
  else sigma4DyadicRows F c C.K B

def reflectedRowIndices (C : Context Q) (B : ℝ) (unit : Bool := false) :
    Finset (Ideal (𝓞 F) × Ideal (𝓞 F)) :=
  ((squarefreeBadPool c) ×ˢ C.reflectedCoreRows B unit).filter
    (fun tr => tr.1 ⊔ tr.2 = ⊤ ∧ Squarefree (tr.1 * tr.2) ∧ tr.1 * tr.2 ≠ ⊥)

def reflectedRows (C : Context Q) (B : ℝ) (unit : Bool := false) :
    Finset (Ideal (𝓞 F)) :=
  (C.reflectedRowIndices B unit).image (fun tr => tr.1 * tr.2)

def reflectedTopRows (C : Context Q) : Finset (Ideal (𝓞 F)) :=
  (C.reflectedRows 1 true).filter (fun a => a = ⊤)

def reflectedSupportedUnitRows (C : Context Q) : Finset (Ideal (𝓞 F)) :=
  (C.reflectedRows 1 true).filter (fun a => a ≠ ⊤)

end Context

def T (C : Context Q) (B : ℝ) (unit : Bool := false) : ℂ :=
  C.pairSum fun p hp => C.coefficient p *
    ∑ e ∈ C.mobiusDivisors, C.prefactor e p hp *
      ∑ a ∈ C.reflectedRows B unit,
        C.primitive p hp a * C.kappa *
          (Real.sqrt (C.dualScale e p / norm a) : ℂ) * C.mass *
          (sigma4Rho (p.1 * p.2) : ℂ)

def Tprime (C : Context Q) (B : ℝ) (unit : Bool := false) : ℂ :=
  C.pairSum fun p hp => C.coefficient p *
    ∑ a ∈ C.originalRows B unit,
      C.primitive p hp a * C.kappa * (Real.sqrt (C.M / norm a) : ℂ) * C.mass *
        (sigma4Rho ((c * C.d) * (p.1 * p.2)) : ℂ)

def E1 (C : Context Q) (B : ℝ) (unit : Bool := false) : ℂ :=
  C.pairSum fun p hp => C.coefficient p *
    ∑ e ∈ C.mobiusDivisors, C.prefactor e p hp *
      ∑ a ∈ C.reflectedRows B unit,
        C.primitive p hp a * C.kappa *
          (Real.sqrt (C.dualScale e p / norm a) : ℂ) * C.mass *
          Context.largeDensity (p.1 * p.2) (C.Z1 B e)

def E2 (C : Context Q) (B : ℝ) (unit : Bool := false) : ℂ :=
  -C.pairSum fun p hp => C.coefficient p *
    ∑ e ∈ C.mobiusDivisors, C.prefactor e p hp *
      ∑ a ∈ C.reflectedRows B unit,
        C.primitive p hp a * C.origin * Context.originDivisors (p.1 * p.2) (C.Z1 B e)

def E3 (C : Context Q) (B : ℝ) (unit : Bool := false) : ℂ :=
  C.pairSum fun p hp => C.coefficient p *
    ∑ e ∈ C.mobiusDivisors, C.prefactor e p hp *
      ∑ a ∈ C.reflectedRows B unit,
        C.primitive p hp a * Context.middle C.reflectedKernel (p.1 * p.2)
          (Real.sqrt (C.dualScale e p / norm a)) (C.Y1 B e) (C.Z1 B e) C.L1

def E4 (C : Context Q) (B : ℝ) (unit : Bool := false) : ℂ :=
  C.pairSum fun p hp => C.coefficient p *
    ∑ a ∈ C.originalRows B unit,
      C.primitive p hp a * C.kappa * (Real.sqrt (C.M / norm a) : ℂ) * C.mass *
        Context.largeDensity ((c * C.d) * (p.1 * p.2)) (C.Z2 B)

def E5 (C : Context Q) (B : ℝ) (unit : Bool := false) : ℂ :=
  C.pairSum fun p hp => C.coefficient p *
    ∑ a ∈ C.originalRows B unit,
      C.primitive p hp a * Context.middle C.originalKernel ((c * C.d) * (p.1 * p.2))
        (Real.sqrt (C.M / norm a)) (C.Y2 B) (C.Z2 B) C.L2

namespace Context

theorem source_smooth (C : Context Q) : ContDiff ℝ ∞ C.source :=
  Complex.ofRealCLM.contDiff.comp C.hW.smooth

theorem source_support (C : Context Q) :
    Function.support C.source ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2) := by
  intro x hx
  by_contra h
  exact hx (by simp [source, C.hW.zero_outside x h])

theorem source_compact (C : Context Q) : HasCompactSupport C.source :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc C.source_support

theorem source_zero (C : Context Q) : C.source 0 = 0 := by
  simp [source, C.hW.zero_outside 0 (by norm_num)]

def originalRemainder (C : Context Q) (j : Ideal (𝓞 F)) (T Y Z L : ℝ) : ℂ :=
  ReflectedTails.primalTail F (fun x => C.source (x ^ 2)) T
    ((idealDivisors j).filter (fun f => Z < norm f))
    (fun f => (UniqueFactorizationMonoid.moebius f : ℂ)) +
  ReflectedTails.smallDualTail F C.originalKernel T
    ((idealDivisors j).filter (fun f => norm f ≤ Y))
    (fun f => (UniqueFactorizationMonoid.moebius f : ℂ)) +
  ReflectedTails.dualCutoffTail F C.originalKernel T L
    ((idealDivisors j).filter (fun f => Y < norm f ∧ norm f ≤ Z))
    (fun f => (UniqueFactorizationMonoid.moebius f : ℂ))

def reflectedRemainder (C : Context Q) (j : Ideal (𝓞 F)) (T Y Z L : ℝ) : ℂ :=
  ReflectedCoprimeTruncation.remainder F C.source j T Y Z L

end Context

def R (C : Context Q) (B : ℝ) (unit : Bool := false) : ℂ :=
  (C.pairSum fun p hp => C.coefficient p *
    ∑ e ∈ C.mobiusDivisors, C.prefactor e p hp *
      ∑ a ∈ C.reflectedRows B unit,
        C.primitive p hp a * C.reflectedRemainder (p.1 * p.2)
          (Real.sqrt (C.dualScale e p / norm a)) (C.Y1 B e) (C.Z1 B e) C.L1) -
  (C.pairSum fun p hp => C.coefficient p *
    ∑ a ∈ C.originalRows B unit,
      C.primitive p hp a * C.originalRemainder ((c * C.d) * (p.1 * p.2))
        (Real.sqrt (C.M / norm a)) (C.Y2 B) (C.Z2 B) C.L2)

def sevenTermBlock (C : Context Q) (B : ℝ) (unit : Bool := false) : ℂ :=
  T C B unit - Tprime C B unit - E1 C B unit - E2 C B unit +
    E3 C B unit + E4 C B unit - E5 C B unit

def dyadicScales (C : Context Q) : Finset ℝ :=
  (Finset.range (Vendor.dyadicLength C.K)).image (fun i => (2 : ℝ) ^ i)

def unitBlock (C : Context Q) : ℂ := sevenTermBlock C 1 true

def cutoffRemainder (C : Context Q) : ℂ :=
  C.pairSum fun p hp => C.coefficient p *
    primitiveMobiusTransformTail c C.d C.W C.M C.K p.1 p.2 (C.primitive p hp)

def totalRemainder (C : Context Q) : ℂ :=
  cutoffRemainder C + R C 1 true + ∑ B ∈ dyadicScales C, R C B

def sevenTermSum (C : Context Q) : ℂ :=
  unitBlock C + ∑ B ∈ dyadicScales C, sevenTermBlock C B

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.LargeDivisors.RadicalCoprimeColumnExpansion
section






noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDirectDictionary
variable {F : Type} [Field F] [NumberField F]
private lemma rel {a b : Ideal (𝓞 F)} (h : a ⊔ b = ⊤) : IsRelPrime a b := by
  intro z hza hzb
  rw [Ideal.isUnit_iff]
  exact le_antisymm le_top (h ▸ sup_le (Ideal.dvd_iff_le.mp hza) (Ideal.dvd_iff_le.mp hzb))

open UniqueFactorizationMonoid

private lemma ideal_radical_eq (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) :
    q.radical = UniqueFactorizationMonoid.radical q := by
  let r := UniqueFactorizationMonoid.radical q
  have hr : r ≠ ⊥ := radical_ne_zero
  have hsf : Squarefree r := squarefree_radical
  obtain ⟨hp, hprod, _, _, _, _⟩ := Vendor.CutoffDifference.squarefree_divisor_dictionary r hr hsf
  let P := (factors r).toFinset
  have heq : P.inf (fun p => p) = r := by
    have h := IsDedekindDomain.inf_pow_eq_prod_of_prime P (fun p => p) (fun _ => 1)
      hp (by intro i hi j hj hij; exact hij)
    calc
      P.inf (fun p => p) = ∏ p ∈ P, p := by simpa only [pow_one] using h
      _ = r := hprod
  have hgen : ∀ S : Finset (Ideal (𝓞 F)), (∀ p ∈ S, Prime p) →
      (S.inf (fun p => p)).IsRadical := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [Ideal.IsRadical]
    | insert p S hnot ih =>
      intro hpr
      rw [Finset.inf_insert]
      apply Ideal.IsRadical.inf
      · exact (Ideal.isPrime_of_prime (hpr p (by simp))).isRadical
      · exact ih (by intro t ht; exact hpr t (by simp [ht]))
  have hR : r.IsRadical := heq ▸ hgen P hp
  apply le_antisymm
  · exact (hR.radical_le_iff).mpr (Ideal.dvd_iff_le.mp radical_dvd_self)
  · obtain ⟨n, hn⟩ := exists_dvd_radical_self_pow hq
    have hle : r ^ n ≤ q := Ideal.dvd_iff_le.mp hn
    have : r ≤ (r ^ n).radical := by
      intro x hx
      exact ⟨n, Ideal.pow_mem_pow hx n⟩
    exact this.trans (Ideal.radical_mono hle)

lemma sum_divisors_mul (a b : Ideal (𝓞 F)) (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (hab : a ⊔ b = ⊤) (H : Ideal (𝓞 F) → ℂ) :
    ∑ f ∈ idealDivisors (a * b), H f =
      ∑ x ∈ idealDivisors a, ∑ y ∈ idealDivisors b, H (x * y) := by
  have h0 : a * b ≠ ⊥ := mul_ne_zero ha hb
  have heq : idealDivisors (a * b) =
      ((idealDivisors a) ×ˢ (idealDivisors b)).image (fun p => p.1 * p.2) := by
    ext f
    simp only [mem_idealDivisors h0, Finset.mem_image, Finset.mem_product]
    constructor
    · intro hf
      obtain ⟨x, y, hx, hy, hxy⟩ := exists_dvd_and_dvd_of_dvd_mul hf
      exact ⟨(x,y), ⟨(mem_idealDivisors ha).mpr hx, (mem_idealDivisors hb).mpr hy⟩, hxy.symm⟩
    · rintro ⟨⟨x,y⟩, ⟨hx,hy⟩, rfl⟩
      exact mul_dvd_mul ((mem_idealDivisors ha).mp hx) ((mem_idealDivisors hb).mp hy)
  rw [heq, Finset.sum_image]
  · exact Finset.sum_product _ _ _
  · intro p hp q hq hpq
    obtain ⟨hp1,hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hq1,hq2⟩ := Finset.mem_product.mp hq
    have px := (mem_idealDivisors ha).mp hp1
    have py := (mem_idealDivisors hb).mp hp2
    have qx := (mem_idealDivisors ha).mp hq1
    have qy := (mem_idealDivisors hb).mp hq2
    have hpqrel : IsRelPrime p.1 q.2 := ((rel hab).of_dvd_left px).of_dvd_right qy
    have hqprel : IsRelPrime q.1 p.2 := ((rel hab).of_dvd_left qx).of_dvd_right py
    change p.1 * p.2 = q.1 * q.2 at hpq
    have hp1q1 : p.1 ∣ q.1 := hpqrel.dvd_of_dvd_mul_right (hpq ▸ dvd_mul_right p.1 p.2)
    have hq1p1 : q.1 ∣ p.1 := hqprel.dvd_of_dvd_mul_right (hpq.symm ▸ dvd_mul_right q.1 q.2)
    have hp1eq : p.1 = q.1 := le_antisymm (Ideal.dvd_iff_le.mp hq1p1) (Ideal.dvd_iff_le.mp hp1q1)
    apply Prod.ext hp1eq
    exact mul_left_cancel₀ (ne_bot_of_mem_idealDivisors hp1) (by simpa [hp1eq] using hpq)

lemma sum_moebius_radical (a : Ideal (𝓞 F)) (ha : a ≠ ⊥)
    (H : Ideal (𝓞 F) → ℂ) :
    ∑ f ∈ idealDivisors a, (moebius f : ℂ) * H f =
      ∑ f ∈ idealDivisors a.radical, (moebius f : ℂ) * H f := by
  have hrad : a.radical = UniqueFactorizationMonoid.radical a := ideal_radical_eq a ha
  have hr0 : a.radical ≠ ⊥ := by rw [hrad]; exact radical_ne_zero
  have hsub : idealDivisors a.radical ⊆ idealDivisors a := by
    intro f hf
    apply (mem_idealDivisors ha).mpr
    exact ((mem_idealDivisors hr0).mp hf).trans (by rw [hrad]; exact radical_dvd_self)
  symm
  apply Finset.sum_subset hsub
  intro f hf hnot
  have hnsf : ¬Squarefree f := by
    intro hsf
    apply hnot
    apply (mem_idealDivisors hr0).mpr
    rw [hrad, UniqueFactorizationMonoid.dvd_radical_iff hsf.isRadical ha]
    exact (mem_idealDivisors ha).mp hf
  simp [moebius_of_not_squarefree hnsf]

lemma largeDensity_triple {c : Ideal (𝓞 F)}
    {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F))
    (hp : C.ValidPair p) (Z : ℝ) :
    Context.largeDensity ((c * C.d) * (p.1 * p.2)) Z =
      ∑ f₀ ∈ C.mobiusDivisors, ∑ f₁ ∈ idealDivisors p.1,
        ∑ f₂ ∈ idealDivisors p.2,
          if Z < norm (f₀ * (f₁ * f₂)) then
            (moebius f₀ : ℂ) * (moebius f₁ : ℂ) * (moebius f₂ : ℂ) /
              ((norm f₀ : ℂ) * (norm f₁ : ℂ) * (norm f₂ : ℂ))
          else 0 := by
  have hcd0 : c * C.d ≠ ⊥ := mul_ne_zero C.D.original_ne_bot C.hd0
  have huv0 : p.1 * p.2 ≠ ⊥ := mul_ne_zero hp.hu0 hp.hv0
  have hcuv : c ⊔ (p.1 * p.2) = ⊤ := by
    rw [Ideal.sup_mul_eq_of_coprime_left (by simpa [sup_comm] using hp.huc)]
    simpa [sup_comm] using hp.hvc
  have hfixed : (c * C.d) ⊔ (p.1 * p.2) = ⊤ := by
    rw [sup_comm, Ideal.sup_mul_eq_of_coprime_left (by simpa [sup_comm] using hcuv)]
    simpa [sup_comm] using hp.hduv
  unfold Context.largeDensity
  rw [Finset.sum_filter, sum_divisors_mul _ _ hcd0 huv0 hfixed]
  simp_rw [sum_divisors_mul _ _ hp.hu0 hp.hv0 hp.huv]
  have hfrel : ∀ f₀ ∈ idealDivisors (c * C.d), ∀ f₁ ∈ idealDivisors p.1,
      ∀ f₂ ∈ idealDivisors p.2,
      moebius (f₀ * (f₁ * f₂)) = moebius f₀ * moebius f₁ * moebius f₂ := by
    intro f₀ hf₀ f₁ hf₁ f₂ hf₂
    have hd₀ := (mem_idealDivisors hcd0).mp hf₀
    have hd₁ := (mem_idealDivisors hp.hu0).mp hf₁
    have hd₂ := (mem_idealDivisors hp.hv0).mp hf₂
    rw [((rel hfixed).of_dvd_left hd₀ |>.of_dvd_right (mul_dvd_mul hd₁ hd₂)).moebius_mul,
      ((rel hp.huv).of_dvd_left hd₁ |>.of_dvd_right hd₂).moebius_mul]
    ring
  have hterm : ∀ f₀ ∈ idealDivisors (c * C.d),
      (∑ f₁ ∈ idealDivisors p.1, ∑ f₂ ∈ idealDivisors p.2,
        if Z < norm (f₀ * (f₁ * f₂)) then
          (moebius (f₀ * (f₁ * f₂)) : ℂ) / (norm (f₀ * (f₁ * f₂)) : ℂ) else 0) =
      (moebius f₀ : ℂ) *
        (∑ f₁ ∈ idealDivisors p.1, ∑ f₂ ∈ idealDivisors p.2,
          if Z < norm (f₀ * (f₁ * f₂)) then
            (moebius f₁ : ℂ) * (moebius f₂ : ℂ) /
              ((norm f₀ : ℂ) * (norm f₁ : ℂ) * (norm f₂ : ℂ)) else 0) := by
    intro f₀ hf₀
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f₁ hf₁
    apply Finset.sum_congr rfl
    intro f₂ hf₂
    split_ifs <;> simp [hfrel f₀ hf₀ f₁ hf₁ f₂ hf₂, ExplicitTerms.norm, map_mul, mul_inv_rev] <;> ring
  rw [Finset.sum_congr rfl hterm, sum_moebius_radical _ hcd0]
  unfold Context.mobiusDivisors
  apply Finset.sum_congr rfl
  intro f₀ hf₀
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f₁ hf₁
  apply Finset.sum_congr rfl
  intro f₂ hf₂
  split_ifs <;> ring

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDirectDictionary

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.Remainders.DivisorNormAndCardinalityBounds
section







noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitAssembly.LocalTailGeometry
open ExplicitTerms
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

lemma norm_mul (u v : Ideal (𝓞 F)) : norm (u * v) = norm u * norm v := by
  simp [ExplicitTerms.norm, map_mul]

lemma norm_nonneg (u : Ideal (𝓞 F)) : 0 ≤ norm u := by
  unfold ExplicitTerms.norm; positivity

lemma norm_one_le {u : Ideal (𝓞 F)} (hu : u ≠ ⊥) : 1 ≤ norm u := by
  unfold ExplicitTerms.norm
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hu)

lemma norm_le_of_dvd {u v : Ideal (𝓞 F)} (hv : v ≠ ⊥) (h : u ∣ v) :
    norm u ≤ norm v := by
  unfold ExplicitTerms.norm
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hv))
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp h))

lemma unit_row_eq_top {m : Ideal (𝓞 F)} {K : ℝ} {r : Ideal (𝓞 F)}
    (hr : r ∈ ReflectedSigma4.unitRows c m K) : r = ⊤ := by
  exact Finset.mem_singleton.mp (Finset.mem_filter.mp hr).1

lemma core_row_norm (C : Context Q) (B : ℝ) (unit : Bool) (hB : 1 ≤ B)
    {r : Ideal (𝓞 F)} (hr : r ∈ C.reflectedCoreRows B unit) :
    1 ≤ norm r ∧ norm r ≤ 2 * B := by
  cases unit
  · have hr' := Finset.mem_filter.mp hr
    have hs := (Sieve.mem_paperShell F c B r).mp hr'.1
    exact ⟨by simpa [ExplicitTerms.norm] using hB.trans hs.2.2.1.le, hs.2.2.2⟩
  · have he : r = ⊤ := unit_row_eq_top hr
    subst r
    simp only [ExplicitTerms.norm, Ideal.absNorm_top, Nat.cast_one]
    constructor <;> linarith

lemma original_row_norm (C : Context Q) (B : ℝ) (unit : Bool) (hB : 1 ≤ B)
    {r : Ideal (𝓞 F)} (hr : r ∈ C.originalRows B unit) :
    1 ≤ norm r ∧ norm r ≤ 2 * B := by
  cases unit
  · have hr' := Finset.mem_filter.mp hr
    have hs := (Sieve.mem_paperShell F (c * C.d) B r).mp hr'.1
    exact ⟨by simpa [ExplicitTerms.norm] using hB.trans hs.2.2.1.le, hs.2.2.2⟩
  · have he : r = ⊤ := unit_row_eq_top hr
    subst r
    simp only [ExplicitTerms.norm, Ideal.absNorm_top, Nat.cast_one]
    constructor <;> linarith

def supportedNormBound (c : Ideal (𝓞 F)) : ℝ :=
  1 + ∑ t ∈ squarefreeBadPool c, norm t

lemma supportedNormBound_one_le (c : Ideal (𝓞 F)) : 1 ≤ supportedNormBound c := by
  unfold supportedNormBound
  have : 0 ≤ ∑ t ∈ squarefreeBadPool c, norm t := Finset.sum_nonneg (by
    intro t ht; exact norm_nonneg t)
  linarith

lemma supported_norm_le {t : Ideal (𝓞 F)} (ht : t ∈ squarefreeBadPool c) :
    norm t ≤ supportedNormBound c := by
  have h := Finset.single_le_sum (fun t ht => norm_nonneg t) ht
  unfold supportedNormBound
  linarith

lemma reflected_row_norm (C : Context Q) (B : ℝ) (unit : Bool) (hB : 1 ≤ B)
    {r : Ideal (𝓞 F)} (hr : r ∈ C.reflectedRows B unit) :
    1 ≤ norm r ∧ norm r ≤ supportedNormBound c * (2 * B) := by
  obtain ⟨⟨t,s⟩, hts, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hts, hmask⟩ := Finset.mem_filter.mp hts
  obtain ⟨ht, hs⟩ := Finset.mem_product.mp hts
  have hn := core_row_norm C B unit hB hs
  refine ⟨norm_one_le hmask.2.2, ?_⟩
  rw [norm_mul]
  exact mul_le_mul (supported_norm_le ht) hn.2 (norm_nonneg s)
    (by linarith [supportedNormBound_one_le c])

lemma pair_norm_bounds (C : Context Q) (hN : 1 ≤ C.N) (hd : 1 ≤ norm C.d)
    {p : Ideal (𝓞 F) × Ideal (𝓞 F)} (hp : p ∈ C.pairs) :
    (C.N / norm C.d) ^ 2 < norm (p.1 * p.2) ∧
    norm (p.1 * p.2) ≤ (2 * C.N / norm C.d) ^ 2 := by
  obtain ⟨huv, hpv⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  have hu' := (Sieve.mem_paperShell F c C.N (C.d * p.1)).mp
    (Finset.mem_filter.mp hu).2.1
  have hv' := (Sieve.mem_paperShell F c C.N (C.d * p.2)).mp
    (Finset.mem_filter.mp hv).2.1
  have hd0 : 0 < norm C.d := by linarith
  have hN0 : 0 < C.N := by linarith
  have ulo : C.N / norm C.d < norm p.1 := by
    rw [div_lt_iff₀ hd0]; simpa [ExplicitTerms.norm, map_mul, mul_comm] using hu'.2.2.1
  have vlo : C.N / norm C.d < norm p.2 := by
    rw [div_lt_iff₀ hd0]; simpa [ExplicitTerms.norm, map_mul, mul_comm] using hv'.2.2.1
  have uhi : norm p.1 ≤ 2 * C.N / norm C.d := by
    rw [le_div_iff₀ hd0]; simpa [ExplicitTerms.norm, map_mul, mul_comm] using hu'.2.2.2
  have vhi : norm p.2 ≤ 2 * C.N / norm C.d := by
    rw [le_div_iff₀ hd0]; simpa [ExplicitTerms.norm, map_mul, mul_comm] using hv'.2.2.2
  rw [norm_mul, pow_two, pow_two]
  exact ⟨mul_lt_mul ulo vlo.le (div_pos hN0 hd0) (by linarith [norm_nonneg p.1]),
    mul_le_mul uhi vhi (norm_nonneg p.2) (by positivity)⟩

lemma active_scale_bounds (C : Context Q) (hK : 1 ≤ C.K)
    {B : ℝ} (hB : B ∈ dyadicScales C) : 1 ≤ B ∧ B < C.K := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
  exact ⟨one_le_pow₀ (by norm_num),
    Vendor.pow_lt_of_lt_dyadicLength hK (Finset.mem_range.mp hi)⟩

lemma mobius_divisor_norm (C : Context Q) {e : Ideal (𝓞 F)}
    (he : e ∈ C.mobiusDivisors) :
    1 ≤ norm e ∧ norm e ≤ norm c * norm C.d := by
  refine ⟨norm_one_le (ne_bot_of_mem_idealDivisors he), ?_⟩
  have hcd : c * C.d ≠ ⊥ := mul_ne_zero C.D.original_ne_bot C.hd0
  have he' := absNorm_le_of_mem_idealDivisors he
  have hrad : Ideal.absNorm (c * C.d).radical ≤ Ideal.absNorm (c * C.d) :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hcd))
      (Ideal.absNorm_dvd_absNorm_of_le Ideal.le_radical)
  simpa [ExplicitTerms.norm, map_mul] using
    (show (Ideal.absNorm e : ℝ) ≤ (Ideal.absNorm (c * C.d) : ℝ) by exact_mod_cast he'.trans hrad)

lemma primitive_norm_le_one (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F))
    (hp : C.ValidPair p) (e : Ideal (𝓞 F)) : ‖C.primitive p hp e‖ ≤ 1 := by
  exact ((primitiveProductQuadratic Q hp.hu0 hp.hv0 hp.hu hp.hv hp.huc hp.hvc hp.huv
    hp.hquotientClass (C.primitive p hp) (C.primitive_spec p hp).2.1).1 e).2.2.2

lemma prefactor_norm_le (C : Context Q) (hM : 1 ≤ C.M)
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p)
    {e : Ideal (𝓞 F)} (he : e ∈ C.mobiusDivisors) :
    ‖C.prefactor e p hp‖ ≤ C.M := by
  have hen := (mobius_divisor_norm C he).1
  have hpn := norm_one_le (mul_ne_zero hp.hu0 hp.hv0)
  have hsq : 1 ≤ Real.sqrt (norm (p.1 * p.2)) := by
    simpa using Real.sqrt_le_sqrt hpn
  have hden : 1 ≤ norm e * Real.sqrt (norm (p.1 * p.2)) := by nlinarith
  have hmo : ‖(UniqueFactorizationMonoid.moebius e : ℂ)‖ ≤ 1 := by
    rw [UniqueFactorizationMonoid.moebius]; split <;> simp
  have hprod : ‖(UniqueFactorizationMonoid.moebius e : ℂ) * C.primitive p hp e‖ ≤ 1 := by
    rw [_root_.norm_mul]
    exact (mul_le_mul hmo (primitive_norm_le_one C p hp e) (_root_.norm_nonneg _)
      zero_le_one).trans_eq (by ring)
  have hM0 : 0 ≤ C.M := by linarith
  have hq : ‖((C.M : ℂ) / ((norm e : ℂ) * (Real.sqrt (norm (p.1 * p.2)) : ℂ)))‖ =
      C.M / (norm e * Real.sqrt (norm (p.1 * p.2))) := by
    rw [_root_.norm_div, _root_.norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hM0, abs_of_nonneg (by linarith : 0 ≤ norm e),
      abs_of_nonneg (Real.sqrt_nonneg _)]
  unfold Context.prefactor
  rw [_root_.norm_mul, hq]
  exact (mul_le_mul_of_nonneg_right hprod (div_nonneg hM0 (by linarith))).trans
    (by simpa using div_le_self hM0 hden)

lemma finite_card_bounds (F : Type) [Field F] [NumberField F] :
    ∃ H : ℝ, 1 ≤ H ∧
      (∀ j : Ideal (𝓞 F), (idealDivisors j).card ≤ H * norm j) ∧
      (∀ {c : Ideal (𝓞 F)} {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
        (C : Context Q) (B : ℝ) (unit : Bool), 1 ≤ B →
        (C.originalRows B unit).card ≤ H * (2 * B) ∧
        (C.reflectedRows B unit).card ≤ H * (supportedNormBound c * (2 * B))) := by
  obtain ⟨H, hH, _, hcount⟩ := exists_ideal_count_bound_finset F
  refine ⟨H, hH, ?_, ?_⟩
  · intro j
    by_cases hj : j = ⊥
    · subst j
      simp [idealDivisors, ExplicitTerms.norm]
    · apply hcount (norm j) (norm_one_le hj)
      intro e he
      change (Ideal.absNorm e : ℝ) ≤ (Ideal.absNorm j : ℝ)
      exact_mod_cast absNorm_le_of_mem_idealDivisors he
  · intro c Q C B unit hB
    constructor
    · apply hcount (2 * B) (by linarith)
      intro r hr
      exact (original_row_norm C B unit hB hr).2
    · apply hcount (supportedNormBound c * (2 * B))
        (by nlinarith [supportedNormBound_one_le c])
      intro r hr
      exact (reflected_row_norm C B unit hB hr).2

lemma mobius_card_le (C : Context Q) (H : ℝ)
    (hcount : ∀ j : Ideal (𝓞 F), (idealDivisors j).card ≤ H * norm j)
    (hH : 0 ≤ H) : C.mobiusDivisors.card ≤ H * (norm c * norm C.d) := by
  have hcd : c * C.d ≠ ⊥ := mul_ne_zero C.D.original_ne_bot C.hd0
  have hrad : norm (c * C.d).radical ≤ norm c * norm C.d := by
    simpa [norm_mul] using norm_le_of_dvd hcd (Ideal.dvd_iff_le.mpr Ideal.le_radical)
  exact (hcount _).trans (mul_le_mul_of_nonneg_left hrad hH)

set_option maxHeartbeats 1000000 in

lemma polynomial_card_bounds (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) :
    ∃ H : ℝ, 1 ≤ H ∧
    ∀ {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c} (C : Context Q),
      1 ≤ C.M → 1 ≤ C.N → 1 ≤ norm C.d → norm C.d ≤ 2 * C.N →
      ∀ {p : Ideal (𝓞 F) × Ideal (𝓞 F)}, p ∈ C.pairs →
        (C.mobiusDivisors.card : ℝ) ≤ H * C.N ∧
        ((idealDivisors (p.1 * p.2)).card : ℝ) ≤ H * C.N ^ 2 ∧
        ((idealDivisors ((c * C.d) * (p.1 * p.2))).card : ℝ) ≤ H * C.N ^ 3 ∧
        ∀ B : ℝ, 1 ≤ B → B ≤ C.M → ∀ unit : Bool,
          (C.originalRows B unit).card ≤ H * C.M ∧
          (C.reflectedRows B unit).card ≤ H * C.M := by
  obtain ⟨A, hA, hdiv, hrows⟩ := finite_card_bounds F
  let nc := max 1 (norm c)
  let sc := supportedNormBound c
  have hnc : 1 ≤ nc := le_max_left _ _
  have hsc : 1 ≤ sc := supportedNormBound_one_le c
  have hAnc : 0 ≤ A * nc := mul_nonneg (by linarith) (by linarith)
  have hAncsc : 0 ≤ A * nc * sc := mul_nonneg hAnc (by linarith)
  refine ⟨8 * A * nc * sc, by nlinarith [mul_le_mul hA hnc zero_le_one (by linarith : 0 ≤ A)], ?_⟩
  intro Q C hM hN hd hdN p hp
  have hpN := (pair_norm_bounds C hN hd hp).2
  have hq : 2 * C.N / norm C.d ≤ 2 * C.N :=
    div_le_self (by linarith) hd
  have hq0 : 0 ≤ 2 * C.N / norm C.d := by positivity
  have hpn : norm (p.1 * p.2) ≤ 4 * C.N ^ 2 := by
    nlinarith [sq_nonneg (2 * C.N - 2 * C.N / norm C.d)]
  have hcn : norm c ≤ nc := le_max_right _ _
  have hA0 : 0 ≤ A := by linarith
  have hnc0 : 0 ≤ nc := by linarith
  have hsc0 : 0 ≤ sc := by linarith
  have hbase : A ≤ A * nc * sc := by nlinarith
  have hbasec : A * norm c ≤ A * nc * sc := by nlinarith
  have hmcard := mobius_card_le C A hdiv hA0
  have hprodcard := hdiv (p.1 * p.2)
  have hcdcard := hdiv ((c * C.d) * (p.1 * p.2))
  have hdprod : norm ((c * C.d) * (p.1 * p.2)) ≤ 8 * nc * C.N ^ 3 := by
    rw [norm_mul, norm_mul]
    have h1 : norm c * norm C.d ≤ nc * (2 * C.N) :=
      mul_le_mul hcn hdN (norm_nonneg _) hnc0
    have h2 := mul_le_mul h1 hpn (norm_nonneg _) (by positivity : 0 ≤ nc * (2 * C.N))
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : A * (norm c * norm C.d) ≤ A * (nc * (2 * C.N)) := by
      gcongr
    have hcoef : 2 * A * nc ≤ 8 * A * nc * sc := by nlinarith
    exact hmcard.trans (h1.trans (by nlinarith))
  · have h1 := mul_le_mul_of_nonneg_left hpn hA0
    have hcoef : 4 * A ≤ 8 * A * nc * sc := by nlinarith
    exact hprodcard.trans (h1.trans (by nlinarith [sq_nonneg C.N]))
  · have h1 := mul_le_mul_of_nonneg_left hdprod hA0
    have hcoef : 8 * A * nc ≤ 8 * A * nc * sc := by nlinarith
    exact hcdcard.trans (h1.trans (by nlinarith [show 0 ≤ C.N ^ 3 by positivity]))
  · intro B hB hBM unit
    have hr := hrows C B unit hB
    have ho := mul_le_mul_of_nonneg_left (show 2 * B ≤ 2 * C.M by linarith) hA0
    have hre := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (show 2 * B ≤ 2 * C.M by linarith) hsc0) hA0
    have hcoef1 : 2 * A ≤ 8 * A * nc * sc := by nlinarith
    have hcoef2 : 2 * A * sc ≤ 8 * A * nc * sc := by nlinarith
    exact ⟨hr.1.trans (ho.trans (by nlinarith)), hr.2.trans (hre.trans (by nlinarith))⟩

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitAssembly.LocalTailGeometry

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.Remainders.GeometricBudgetsAndRowRatios
section






section

noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitAssembly.LocalTailRatios
open ExplicitTerms

private lemma ratios_from_squares (T Y Z U H : ℝ)
    (hT : 0 < T) (hY : 0 < Y) (hZ : 0 < Z) (hU : 0 < U) (hH : 1 ≤ H)
    (hzlo : (T*U)^2 ≤ (H*Z)^2)
    (hyhi : (Y*U)^2 ≤ (H*T)^2)
    (hzhi : Z^2 ≤ (H*T*U)^2) :
    U/H ≤ Z/T ∧ U/H ≤ T/Y ∧ U/H ≤ (8*U^2)*T/Z := by
  have hH0 : 0 < H := by linarith
  have hzlo' : T*U ≤ H*Z := (sq_le_sq₀ (by positivity) (by positivity)).mp hzlo
  have hyhi' : Y*U ≤ H*T := (sq_le_sq₀ (by positivity) (by positivity)).mp hyhi
  have hzhi' : Z ≤ H*T*U := (sq_le_sq₀ (by positivity) (by positivity)).mp hzhi
  constructor
  · apply (div_le_div_iff₀ hH0 hT).mpr
    nlinarith
  constructor
  · apply (div_le_div_iff₀ hH0 hY).mpr
    nlinarith
  · apply (div_le_div_iff₀ hH0 hZ).mpr
    nlinarith [mul_le_mul_of_nonneg_left hzhi' hU.le]

private lemma original_squares (M R B U H : ℝ) (hM : 0 < M) (hR : 0 < R)
    (hB : 0 < B) (hU : 0 < U) (hH : 2 ≤ H)
    (hRB : B ≤ R) (hBR : R ≤ 2*B) :
    let T := Real.sqrt (M/R)
    let Y := Real.sqrt (M/(2*B))/U
    let Z := Real.sqrt (M/B)*U
    (T*U)^2 ≤ (H*Z)^2 ∧ (Y*U)^2 ≤ (H*T)^2 ∧ Z^2 ≤ (H*T*U)^2 := by
  dsimp
  have hT := Real.sq_sqrt (div_pos hM hR).le
  have hY := Real.sq_sqrt (div_pos hM (by positivity : 0 < 2*B)).le
  have hZ := Real.sq_sqrt (div_pos hM hB).le
  have hH2 : 2 ≤ H^2 := by nlinarith
  have hMB : 0 < M/B := div_pos hM hB
  have hMR : 0 < M/R := div_pos hM hR
  have hcmp : M/R ≤ M/B := div_le_div_of_nonneg_left hM.le hB hRB
  have hcmp2 : M/B ≤ 2*(M/R) := by
    rw [div_le_iff₀ hB]
    rw [mul_assoc, mul_comm (M/R) B, ← mul_assoc, ← mul_div_assoc,
      le_div_iff₀ hR]
    nlinarith [mul_le_mul_of_nonneg_left hBR hM.le]
  have hcmp3 : M/(2*B) ≤ M/R := div_le_div_of_nonneg_left hM.le hR hBR
  simp only [mul_pow, div_pow, hT, hY, hZ, div_mul_cancel₀ _ (pow_ne_zero 2 hU.ne')]
  constructor
  · calc
      _ ≤ (M/B)*U^2 := mul_le_mul_of_nonneg_right hcmp (sq_nonneg U)
      _ ≤ H^2*((M/B)*U^2) := le_mul_of_one_le_left (by positivity) (by linarith)
  constructor
  · exact hcmp3.trans (le_mul_of_one_le_left hMR.le (by linarith))
  · have hb : M/B ≤ H^2*(M/R) := hcmp2.trans
      (mul_le_mul_of_nonneg_right hH2 hMR.le)
    calc
      _ ≤ (H^2*(M/R))*U^2 := mul_le_mul_of_nonneg_right hb (sq_nonneg U)
      _ = _ := by ring

private lemma reflected_square_ratios (M N d E V R B U q : ℝ)
    (hM : 0 < M) (hN : 0 < N) (hd : 0 < d) (hE : 0 < E) (hV : 0 < V)
    (hR : 0 < R) (hB : 0 < B) (hU : 0 < U) (hq : 1 ≤ q)
    (hVRlo : N^2 ≤ d^2*V) (hVRhi : d^2*V ≤ 4*N^2)
    (hRlo : B ≤ R) (hRhi : R ≤ 2*q*B) :
    let T := Real.sqrt (E*V/M/R)
    let Y := N*Real.sqrt E/(d*Real.sqrt (2*B*M))/U
    let Z := N*Real.sqrt E/(d*Real.sqrt (B*M))*U
    (T*U)^2 ≤ (4*q*Z)^2 ∧ (Y*U)^2 ≤ (4*q*T)^2 ∧ Z^2 ≤ (4*q*T*U)^2 := by
  dsimp
  have hT := Real.sq_sqrt (show 0 ≤ E*V/M/R by positivity)
  have hY := Real.sq_sqrt (show 0 ≤ 2*B*M by positivity)
  have hZ := Real.sq_sqrt (show 0 ≤ B*M by positivity)
  have hEs := Real.sq_sqrt hE.le
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hq2 : 1 ≤ q^2 := by nlinarith
  have hBq : R ≤ 16*q^2*B := hRhi.trans (by nlinarith [mul_nonneg (by linarith : 0 ≤ q-1) hB.le])
  have hcomp : V ≤ 16*q^2*N^2/d^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hd)]
    nlinarith [mul_le_mul_of_nonneg_right hq2 (sq_nonneg N)]
  have hcomp2 : N^2/d^2 ≤ 16*q^2*V := by
    rw [div_le_iff₀ (sq_pos_of_pos hd)]
    nlinarith [mul_le_mul_of_nonneg_right hq2 (mul_nonneg (sq_nonneg d) hV.le)]
  simp only [mul_pow, div_pow, hT, hY, hZ, hEs, div_mul_cancel₀ _ (pow_ne_zero 2 hU.ne')]
  constructor
  · have hb : E*V/M/R ≤ 16*q^2*(N^2*E/(d^2*(B*M))) := by
      have hi := mul_le_mul_of_nonneg_left hcomp (div_pos hE hM).le
      have hj := div_le_div_of_nonneg_left (by positivity : 0 ≤ (E/M)*(16*q^2*N^2/d^2)) hB hRlo
      calc
        _ ≤ ((E/M)*(16*q^2*N^2/d^2))/R := by
          convert div_le_div_of_nonneg_right hi hR.le using 1 <;> ring
        _ ≤ ((E/M)*(16*q^2*N^2/d^2))/B := hj
        _ = _ := by ring
    convert mul_le_mul_of_nonneg_right hb (sq_nonneg U) using 1 <;> ring
  constructor
  · have hb : N^2*E/(d^2*(2*B*M)) ≤ 16*q^2*(E*V/M/R) := by
      have hh : R ≤ 32*q^2*B := hBq.trans (by nlinarith [mul_nonneg (sq_nonneg q) hB.le])
      have hi := mul_le_mul_of_nonneg_right hVRlo (show 0 ≤ E*R by positivity)
      have hj := mul_le_mul_of_nonneg_left hh (show 0 ≤ d^2*V*E by positivity)
      have he : 16*q^2*(E*V/M/R) = (16*q^2*E*V)/(M*R) := by ring
      rw [he]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hbase : N^2*E*R ≤ d^2*V*E*(32*q^2*B) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hbase hM.le]
    convert hb using 1 <;> ring
  · have hb : N^2*E/(d^2*(B*M)) ≤ 16*q^2*(E*V/M/R) := by
      have hi := mul_le_mul_of_nonneg_right hVRlo (show 0 ≤ E*R by positivity)
      have hj := mul_le_mul_of_nonneg_left hBq (show 0 ≤ d^2*V*E by positivity)
      have he : 16*q^2*(E*V/M/R) = (16*q^2*E*V)/(M*R) := by ring
      rw [he]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hbase : N^2*E*R ≤ d^2*V*E*(16*q^2*B) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hbase hM.le]
    convert mul_le_mul_of_nonneg_right hb (sq_nonneg U) using 1 <;> ring

theorem uniform_row_ratios
    {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
    {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (D : Sieve.AllIndexNormalizedFamilyData Q) :
    ∃ H : ℝ, 0 < H ∧ ∀ C : Context Q, C.D = D →
      0 < C.M → 0 < C.N →
      ∀ (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p), p ∈ C.pairs →
      ∀ (B : ℝ) (unit : Bool), 0 < B → (unit = true → B = 1) →
      (∀ r ∈ C.originalRows B unit,
        let T := Real.sqrt (C.M / norm r)
        let v := Real.rpow (C.M * C.N) C.δ / H
        v ≤ C.Z2 B / T ∧ v ≤ T / C.Y2 B ∧ v ≤ C.L2 * T / C.Z2 B) ∧
      (∀ e ∈ C.mobiusDivisors, ∀ r ∈ C.reflectedRows B unit,
        let T := Real.sqrt (C.dualScale e p / norm r)
        let v := Real.rpow (C.M * C.N) C.δ / H
        v ≤ C.Z1 B e / T ∧ v ≤ T / C.Y1 B e ∧ v ≤ C.L1 * T / C.Z1 B e) := by
  let q := LocalTailGeometry.supportedNormBound c
  have hq : 1 ≤ q := LocalTailGeometry.supportedNormBound_one_le c
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  refine ⟨4*q, by positivity, ?_⟩
  intro C hCD hM hN p hp hpair B unit hB hunit
  have hd : 0 < norm C.d := zero_lt_one.trans_le (LocalTailGeometry.norm_one_le C.hd0)
  have hV : 0 < norm (p.1*p.2) := zero_lt_one.trans_le
    (LocalTailGeometry.norm_one_le (mul_ne_zero hp.hu0 hp.hv0))
  let U := Real.rpow (C.M*C.N) C.δ
  have hU : 0 < U := Real.rpow_pos_of_pos (mul_pos hM hN) _
  have hinv : Real.rpow (C.M*C.N) (-C.δ) = 1/U := by
    dsimp [U]
    have he := Real.rpow_neg (mul_pos hM hN).le C.δ
    simpa using he
  have hL : C.L1 = 8*U^2 := by
    unfold Context.L1
    dsimp [U]
    have he := Real.rpow_mul (mul_pos hM hN).le C.δ 2
    have hh : Real.rpow (Real.rpow (C.M*C.N) C.δ) 2 =
      (Real.rpow (C.M*C.N) C.δ)^2 := Real.rpow_two _
    simp only [Real.rpow_eq_pow] at he hh ⊢
    rw [← hh, ← he]
    congr 2
    ring
  have horig {r : Ideal (𝓞 F)} (hr : r ∈ C.originalRows B unit) :
      B ≤ norm r ∧ norm r ≤ 2*B := by
    cases unit
    · have hs := (Sieve.mem_paperShell F (c*C.d) B r).mp (Finset.mem_filter.mp hr).1
      exact ⟨hs.2.2.1.le, hs.2.2.2⟩
    · have he := LocalTailGeometry.unit_row_eq_top hr
      have hb : B=1 := hunit rfl
      simp [he, hb, ExplicitTerms.norm]
  have href {r : Ideal (𝓞 F)} (hr : r ∈ C.reflectedRows B unit) :
      B ≤ norm r ∧ norm r ≤ 2*q*B := by
    obtain ⟨⟨t,r⟩, htr, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨htr, hmask⟩ := Finset.mem_filter.mp htr
    obtain ⟨ht, hr⟩ := Finset.mem_product.mp htr
    have ht1 : 1 ≤ norm t := LocalTailGeometry.norm_one_le
      ((mem_squarefreeBadPool C.D.original_ne_bot).mp ht).1
    have htb : norm t ≤ q := LocalTailGeometry.supported_norm_le ht
    have hrb : B ≤ norm r ∧ norm r ≤ 2*B := by
      cases unit
      · have hs := (Sieve.mem_paperShell F c B r).mp (Finset.mem_filter.mp hr).1
        exact ⟨hs.2.2.1.le, hs.2.2.2⟩
      · have he : r = ⊤ := LocalTailGeometry.unit_row_eq_top hr
        have hb : B=1 := hunit rfl
        simp [he, hb, ExplicitTerms.norm]
    rw [LocalTailGeometry.norm_mul]
    constructor
    · exact hrb.1.trans (le_mul_of_one_le_left (hB.trans_le hrb.1).le ht1)
    · have hb := mul_le_mul htb hrb.2 (LocalTailGeometry.norm_nonneg r) hq0.le
      nlinarith
  have hpairnorm : C.N^2 ≤ (norm C.d)^2*norm (p.1*p.2) ∧
      (norm C.d)^2*norm (p.1*p.2) ≤ 4*C.N^2 := by
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpair).1
    have hus := (Sieve.mem_paperShell F c C.N _).mp (Finset.mem_filter.mp hu).2.1
    have hvs := (Sieve.mem_paperShell F c C.N _).mp (Finset.mem_filter.mp hv).2.1
    have hlo := mul_le_mul hus.2.2.1.le hvs.2.2.1.le hN.le
      (LocalTailGeometry.norm_nonneg _)
    have hhi := mul_le_mul hus.2.2.2 hvs.2.2.2
      (LocalTailGeometry.norm_nonneg _) (by positivity : 0 ≤ 2*C.N)
    simp only [LocalTailGeometry.norm_mul] at ⊢
    simp only [ExplicitTerms.norm, map_mul, Nat.cast_mul] at hlo hhi ⊢
    constructor <;> nlinarith [hlo,hhi]
  constructor
  · intro r hr
    have hn : 0 < norm r := hB.trans_le (horig hr).1
    have hs := original_squares C.M (norm r) B U (4*q) hM hn hB hU
      (by linarith) (horig hr).1 (horig hr).2
    have hy : 0 < Real.sqrt (C.M/(2*B))/U := by positivity
    have hz : 0 < Real.sqrt (C.M/B)*U := by positivity
    have hh := ratios_from_squares _ _ _ U (4*q) (by positivity) hy hz hU
      (by linarith) hs.1 hs.2.1 hs.2.2
    dsimp only
    unfold Context.Y2 Context.Z2 Context.L2
    rw [hL, hinv]
    dsimp [U] at hh
    simpa only [U, Real.rpow_eq_pow, div_eq_mul_inv, one_mul, mul_assoc] using hh
  · intro e he r hr
    have hE : 0 < norm e := zero_lt_one.trans_le
      (LocalTailGeometry.mobius_divisor_norm C he).1
    have hn : 0 < norm r := hB.trans_le (href hr).1
    have hs := reflected_square_ratios C.M C.N (norm C.d) (norm e)
      (norm (p.1*p.2)) (norm r) B U q hM hN hd hE hV hn hB hU hq
      hpairnorm.1 hpairnorm.2 (href hr).1 (href hr).2
    have hh := ratios_from_squares _ _ _ U (4*q) (by positivity) (by positivity)
      (by positivity) hU (by linarith) hs.1 hs.2.1 hs.2.2
    dsimp only
    unfold Context.dualScale Context.Y1 Context.Z1
    rw [hL, hinv]
    dsimp [U] at hh
    simpa only [U, Real.rpow_eq_pow, div_eq_mul_inv, one_mul, mul_assoc] using hh

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitAssembly.LocalTailRatios

end

end

section

noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitAssembly.LocalTailAux
open ExplicitTerms

def tailBudget (p T Y Z L : ℝ) : ℝ :=
  Real.rpow (Z / T) (-p) + Real.rpow (T / Y) (1-p) + Real.rpow (L * T / Z) (1-p)

lemma tailBudget_of_ratio_lower_bounds (a T Y Z L s H : ℝ)
    (ha : 1 < a) (hs : 1 ≤ s) (hH : 0 < H)
    (hT : 0 < T) (hY : 0 < Y) (hZ : 0 < Z) (hL : 0 < L)
    (hZT : s / H ≤ Z / T) (hTY : s / H ≤ T / Y)
    (hLTZ : s / H ≤ L * T / Z) :
    tailBudget a T Y Z L ≤
      (Real.rpow H a + 2 * Real.rpow H (a-1)) * Real.rpow s (1-a) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hr : 0 < s / H := div_pos hs0 hH
  have hpow₁ := Real.rpow_le_rpow_of_nonpos hr hZT (show -a ≤ 0 by linarith)
  have hpow₂ := Real.rpow_le_rpow_of_nonpos hr hTY (show 1-a ≤ 0 by linarith)
  have hpow₃ := Real.rpow_le_rpow_of_nonpos hr hLTZ (show 1-a ≤ 0 by linarith)
  have hneg (b : ℝ) : Real.rpow H (-b) = (Real.rpow H b)⁻¹ := Real.rpow_neg hH.le b
  have he₁ : Real.rpow (s / H) (-a) = Real.rpow H a * Real.rpow s (-a) := by
    have hdiv : Real.rpow (s / H) (-a) = Real.rpow s (-a) / Real.rpow H (-a) :=
      Real.div_rpow hs0.le hH.le (-a)
    rw [hdiv, hneg a, div_inv_eq_mul, mul_comm]
  have he₂ : Real.rpow (s / H) (1-a) = Real.rpow H (a-1) * Real.rpow s (1-a) := by
    have hdiv : Real.rpow (s / H) (1-a) = Real.rpow s (1-a) / Real.rpow H (1-a) :=
      Real.div_rpow hs0.le hH.le (1-a)
    rw [show 1-a = -(a-1) by ring, hneg (a-1), div_inv_eq_mul, mul_comm] at hdiv
    simpa only [show -(a-1) = 1-a by ring] using hdiv
  have hexp := Real.rpow_le_rpow_of_exponent_le hs (show -a ≤ 1-a by linarith)
  have hfirst := hpow₁.trans (he₁.le.trans (mul_le_mul_of_nonneg_left hexp
    (Real.rpow_nonneg hH.le a)))
  unfold tailBudget
  have hsum := add_le_add (add_le_add hfirst (hpow₂.trans_eq he₂)) (hpow₃.trans_eq he₂)
  refine hsum.trans_eq ?_
  simp only [Real.rpow_eq_pow]
  ring

def blockBudget {F : Type} [Field F] [NumberField F]
    {c : Ideal (𝓞 F)} {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (C : Context Q) (a : ℝ) (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p)
    (B : ℝ) (unit : Bool := false) : ℝ :=
  (∑ e ∈ C.mobiusDivisors, ‖C.prefactor e p hp‖ *
    ∑ r ∈ C.reflectedRows B unit,
      ((idealDivisors (p.1 * p.2)).card : ℝ) *
        tailBudget a (Real.sqrt (C.dualScale e p / norm r))
          (C.Y1 B e) (C.Z1 B e) C.L1) +
  (∑ r ∈ C.originalRows B unit,
    ((idealDivisors ((c * C.d) * (p.1 * p.2))).card : ℝ) *
      tailBudget a (Real.sqrt (C.M / norm r)) (C.Y2 B) (C.Z2 B) C.L2)

def pairBudget {F : Type} [Field F] [NumberField F]
    {c : Ideal (𝓞 F)} {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (C : Context Q) (a : ℝ) (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p) : ℝ :=
  blockBudget C a p hp 1 true + ∑ B ∈ dyadicScales C, blockBudget C a p hp B

private lemma blockBudget_bound
    {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
    {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (C : Context Q) (a A U B : ℝ) (unit : Bool)
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p)
    (hM : 1 ≤ C.M) (hN : 1 ≤ C.N) (hA : 1 ≤ A) (hU : 0 ≤ U)
    (hecard : (C.mobiusDivisors.card : ℝ) ≤ A * C.N)
    (hjcard : ((idealDivisors (p.1 * p.2)).card : ℝ) ≤ A * C.N ^ 2)
    (hkcard : ((idealDivisors ((c * C.d) * (p.1 * p.2))).card : ℝ) ≤ A * C.N ^ 3)
    (hrcard : (C.reflectedRows B unit).card ≤ A * C.M)
    (hocard : (C.originalRows B unit).card ≤ A * C.M)
    (htr : ∀ e ∈ C.mobiusDivisors, ∀ r ∈ C.reflectedRows B unit,
      tailBudget a (Real.sqrt (C.dualScale e p / norm r))
        (C.Y1 B e) (C.Z1 B e) C.L1 ≤ U)
    (hto : ∀ r ∈ C.originalRows B unit,
      tailBudget a (Real.sqrt (C.M / norm r)) (C.Y2 B) (C.Z2 B) C.L2 ≤ U) :
    blockBudget C a p hp B unit ≤ (A ^ 3 + A ^ 2) * (C.M * C.N) ^ 5 * U := by
  have hM0 : 0 ≤ C.M := by linarith
  have hN0 : 0 ≤ C.N := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hX : 1 ≤ C.M * C.N := by nlinarith
  have hMX : C.M ≤ C.M * C.N := by nlinarith
  have hNX : C.N ≤ C.M * C.N := by nlinarith
  have hinner : ∀ e ∈ C.mobiusDivisors,
      (∑ r ∈ C.reflectedRows B unit, ((idealDivisors (p.1 * p.2)).card : ℝ) *
        tailBudget a (Real.sqrt (C.dualScale e p / norm r))
          (C.Y1 B e) (C.Z1 B e) C.L1) ≤ A * C.M * (A * C.N ^ 2 * U) := by
    intro e he
    calc
      _ ≤ ∑ r ∈ C.reflectedRows B unit, A * C.N ^ 2 * U := by
        apply Finset.sum_le_sum
        intro r hr
        exact (mul_le_mul_of_nonneg_left (htr e he r hr) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hjcard hU)
      _ = (C.reflectedRows B unit).card * (A * C.N ^ 2 * U) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hrcard (by positivity)
  have href : (∑ e ∈ C.mobiusDivisors, ‖C.prefactor e p hp‖ *
      ∑ r ∈ C.reflectedRows B unit, ((idealDivisors (p.1 * p.2)).card : ℝ) *
        tailBudget a (Real.sqrt (C.dualScale e p / norm r))
          (C.Y1 B e) (C.Z1 B e) C.L1) ≤
      (A * C.N) * (C.M * (A * C.M * (A * C.N ^ 2 * U))) := by
    calc
      _ ≤ ∑ e ∈ C.mobiusDivisors, C.M * (A * C.M * (A * C.N ^ 2 * U)) := by
        apply Finset.sum_le_sum
        intro e he
        exact (mul_le_mul_of_nonneg_left (hinner e he) (_root_.norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (LocalTailGeometry.prefactor_norm_le C hM p hp he)
            (by positivity))
      _ = C.mobiusDivisors.card * (C.M * (A * C.M * (A * C.N ^ 2 * U))) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hecard (by positivity)
  have hori : (∑ r ∈ C.originalRows B unit,
      ((idealDivisors ((c * C.d) * (p.1 * p.2))).card : ℝ) *
        tailBudget a (Real.sqrt (C.M / norm r)) (C.Y2 B) (C.Z2 B) C.L2) ≤
      (A * C.M) * (A * C.N ^ 3 * U) := by
    calc
      _ ≤ ∑ r ∈ C.originalRows B unit, A * C.N ^ 3 * U := by
        apply Finset.sum_le_sum
        intro r hr
        exact (mul_le_mul_of_nonneg_left (hto r hr) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hkcard hU)
      _ = (C.originalRows B unit).card * (A * C.N ^ 3 * U) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hocard (by positivity)
  have hpow : C.M ^ 2 * C.N ^ 3 ≤ (C.M * C.N) ^ 5 := by
    calc
      _ ≤ (C.M * C.N) ^ 2 * (C.M * C.N) ^ 3 := by gcongr
      _ = _ := by ring
  have hpow' : C.M * C.N ^ 3 ≤ (C.M * C.N) ^ 5 := by
    have : C.M * C.N ^ 3 ≤ C.M ^ 2 * C.N ^ 3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith
    exact this.trans hpow
  unfold blockBudget
  refine (add_le_add href hori).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left hpow (show 0 ≤ A ^ 3 * U by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hpow' (show 0 ≤ A ^ 2 * U by positivity)
  nlinarith [h₁, h₂]

theorem geometric_pair_budget
    {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
    {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (D : Sieve.AllIndexNormalizedFamilyData Q)
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) (hδε : δ ≤ ε / 100)
    (a : ℝ) (ha : 1 < a) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ C : Context Q, C.D = D → C.δ = δ →
      1 ≤ C.M → 1 ≤ C.N →
      max 1 (C.N ^ 2 / C.M * Real.rpow (C.M * C.N) ε) ≤ C.K →
      C.K ≤ C.M * Real.rpow (C.M * C.N) (-ε) →
      1 ≤ norm C.d → norm C.d ≤ 2 * C.N →
      ∀ (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p),
        p ∈ C.pairs → pairBudget C a p hp ≤
          G * Real.rpow (C.M * C.N) (10 + 4 * δ - δ * (a-1)) := by
  obtain ⟨H, hH, hrat⟩ := LocalTailRatios.uniform_row_ratios D
  obtain ⟨A, hA, hcards⟩ := LocalTailGeometry.polynomial_card_bounds F c
  let P := Real.rpow H a + 2 * Real.rpow H (a - 1)
  let J := 2 + 1 / Real.log 2
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨(A ^ 3 + A ^ 2) * P * J, by positivity, ?_⟩
  intro C hCD hCδ hM hN hKlo hKhi hd hdN p hp hpair
  have hM0 : 0 < C.M := by linarith
  have hN0 : 0 < C.N := by linarith
  have hX : 1 ≤ C.M * C.N := by nlinarith
  have hX0 : 0 < C.M * C.N := by positivity
  have hK : 1 ≤ C.K := (le_max_left _ _).trans hKlo
  have hpowε : Real.rpow (C.M * C.N) (-ε) ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos hX (by linarith)
  have hKM : C.K ≤ C.M := hKhi.trans (by nlinarith)
  have hkn : (dyadicScales C).card + (1 : ℝ) ≤ J * (C.M * C.N) := by
    have hcard : ((dyadicScales C).card : ℝ) ≤ Vendor.dyadicLength C.K := by
      exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_range _))
    have hlen := Vendor.dyadicLength_small_power (η := (1 : ℝ)) (by norm_num) hK
    have hKX : C.K ≤ C.M * C.N := hKM.trans (by nlinarith)
    have : (Vendor.dyadicLength C.K : ℝ) + 1 ≤ J * C.K := by
      simpa [J] using hlen
    exact (by linarith : ((dyadicScales C).card : ℝ) + 1 ≤ J * C.K).trans
      (mul_le_mul_of_nonneg_left hKX hJ)
  have hS : 1 ≤ Real.rpow (C.M * C.N) δ := Real.one_le_rpow hX hδ.le
  let U := P * Real.rpow (C.M * C.N) (δ * (1 - a))
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have heq : Real.rpow (Real.rpow (C.M * C.N) δ) (1 - a) =
      Real.rpow (C.M * C.N) (δ * (1 - a)) := by
    simpa only [Real.rpow_eq_pow] using (Real.rpow_mul hX0.le δ (1-a)).symm
  have hcard := hcards C hM hN hd hdN hpair
  have hblock : ∀ B : ℝ, 1 ≤ B → B ≤ C.M → ∀ unit : Bool,
      (unit = true → B = 1) → blockBudget C a p hp B unit ≤
        (A ^ 3 + A ^ 2) * (C.M * C.N) ^ 5 * U := by
    intro B hB hBM unit hunit
    have hrat' := hrat C hCD hM0 hN0 p hp hpair B unit (by linarith) hunit
    have htOriginal : ∀ r ∈ C.originalRows B unit,
        tailBudget a (Real.sqrt (C.M / norm r)) (C.Y2 B) (C.Z2 B) C.L2 ≤ U := by
      intro r hr
      have hrnorm := LocalTailGeometry.original_row_norm C B unit hB hr
      have hnr : 0 < norm r := by linarith [hrnorm.1]
      have hy : 0 < C.Y2 B := by unfold Context.Y2; rw [Real.rpow_eq_pow]; positivity
      have hz : 0 < C.Z2 B := by unfold Context.Z2; rw [Real.rpow_eq_pow]; positivity
      have hl : 0 < C.L2 := by unfold Context.L2 Context.L1; rw [Real.rpow_eq_pow]; positivity
      have h := hrat'.1 r hr
      simp only [hCδ] at h
      have hb := tailBudget_of_ratio_lower_bounds a (Real.sqrt (C.M / norm r))
        (C.Y2 B) (C.Z2 B) C.L2 (Real.rpow (C.M * C.N) δ) H ha hS hH
        (by positivity) hy hz hl h.1 h.2.1 h.2.2
      simpa only [heq] using hb
    have htReflected : ∀ e ∈ C.mobiusDivisors, ∀ r ∈ C.reflectedRows B unit,
        tailBudget a (Real.sqrt (C.dualScale e p / norm r))
          (C.Y1 B e) (C.Z1 B e) C.L1 ≤ U := by
      intro e he r hr
      have hen := (LocalTailGeometry.mobius_divisor_norm C he).1
      have hpn := LocalTailGeometry.norm_one_le (mul_ne_zero hp.hu0 hp.hv0)
      have hrn := (LocalTailGeometry.reflected_row_norm C B unit hB hr).1
      have he0 : 0 < norm e := by linarith
      have hp0 : 0 < norm (p.1 * p.2) := by linarith
      have hr0 : 0 < norm r := by linarith
      have hd0 : 0 < norm C.d := by linarith
      have ht : 0 < Real.sqrt (C.dualScale e p / norm r) := by
        unfold Context.dualScale; positivity
      have hy : 0 < C.Y1 B e := by unfold Context.Y1; rw [Real.rpow_eq_pow]; positivity
      have hz : 0 < C.Z1 B e := by unfold Context.Z1; rw [Real.rpow_eq_pow]; positivity
      have hl : 0 < C.L1 := by unfold Context.L1; rw [Real.rpow_eq_pow]; positivity
      have h := hrat'.2 e he r hr
      simp only [hCδ] at h
      have hb := tailBudget_of_ratio_lower_bounds a (Real.sqrt (C.dualScale e p / norm r))
        (C.Y1 B e) (C.Z1 B e) C.L1 (Real.rpow (C.M * C.N) δ) H ha hS hH
        ht hy hz hl h.1 h.2.1 h.2.2
      simpa only [heq] using hb
    exact blockBudget_bound C a A U B unit p hp hM hN hA hU hcard.1 hcard.2.1
      hcard.2.2.1 (hcard.2.2.2 B hB hBM unit).2
      (hcard.2.2.2 B hB hBM unit).1 htReflected htOriginal
  have htotal : pairBudget C a p hp ≤
      ((dyadicScales C).card + (1 : ℝ)) * ((A ^ 3 + A ^ 2) * (C.M * C.N) ^ 5 * U) := by
    unfold pairBudget
    have hsum : (∑ B ∈ dyadicScales C, blockBudget C a p hp B) ≤
        (dyadicScales C).card * ((A ^ 3 + A ^ 2) * (C.M * C.N) ^ 5 * U) := by
      calc
        _ ≤ ∑ B ∈ dyadicScales C, (A ^ 3 + A ^ 2) * (C.M * C.N) ^ 5 * U := by
          apply Finset.sum_le_sum
          intro B hB
          have hsc := LocalTailGeometry.active_scale_bounds C hK hB
          exact hblock B hsc.1 (hsc.2.le.trans hKM) false (by simp)
        _ = _ := by simp
    have hu := hblock 1 le_rfl hM true (by simp)
    nlinarith
  have hexp : 6 + δ * (1 - a) ≤ 10 + 4 * δ - δ * (a - 1) := by linarith
  have hpows : Real.rpow (C.M * C.N) (6 + δ * (1 - a)) ≤
      Real.rpow (C.M * C.N) (10 + 4 * δ - δ * (a - 1)) :=
    Real.rpow_le_rpow_of_exponent_le hX hexp
  calc
    _ ≤ (J * (C.M * C.N)) * ((A ^ 3 + A ^ 2) * (C.M * C.N) ^ 5 * U) :=
      htotal.trans (mul_le_mul_of_nonneg_right hkn (by positivity))
    _ = ((A ^ 3 + A ^ 2) * P * J) * Real.rpow (C.M * C.N) (6 + δ * (1 - a)) := by
      dsimp [U]
      rw [Real.rpow_add hX0, Real.rpow_ofNat]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpows (by positivity)
end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitAssembly.LocalTailAux

end

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.Remainders.PairEnergyAndUniformTailBounds
section







section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/
noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitAssembly
open ExplicitTerms

theorem cutoff_pair_decay
    {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
    {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (D : Sieve.AllIndexNormalizedFamilyData Q) (W : ℝ → ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ C : Context Q, C.D = D → C.W = W →
        1 ≤ C.M → 1 ≤ C.N →
        C.N ^ 2 / C.M * Real.rpow (C.M * C.N) ε ≤ C.K →
        1 ≤ norm C.d → norm C.d ≤ 2 * C.N →
        ∀ (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p),
          p ∈ C.pairs →
          ‖primitiveMobiusTransformTail c C.d C.W C.M C.K p.1 p.2
            (C.primitive p hp)‖ ≤ B * Real.rpow (C.M * C.N) (-2) := by
  by_cases hW : Sieve.SieveWeight W
  · by_cases hF : NumberField.IsTotallyComplex F
    · obtain ⟨A, δ, CW, hA, hδ, _, hδA, horder, hCW, hsmall, hlarge⟩ :=
        TransformTail.chooseOrder hF W hW ε 2 hε (by norm_num)
      obtain ⟨T, hT, hagg⟩ := TransformTail.aggregate c D.original_ne_bot A hA
      let B := T * CW * Real.rpow (4 * (Ideal.absNorm c : ℝ)) ((A : ℝ) - 1)
      have hB : 0 ≤ B := by dsimp [B]; positivity
      refine ⟨2 * B, by positivity, ?_⟩
      intro C hCD hCW' hM hN hK hd1 hdN p hp hpair
      have hM0 : 0 < C.M := by linarith
      have hN0 : 0 < C.N := by linarith
      have hd0 : 0 < norm C.d := by linarith
      have hK0 : 0 < C.K := (mul_pos (div_pos (pow_pos hN0 2) hM0)
        (Real.rpow_pos_of_pos (mul_pos hM0 hN0) ε)).trans_le hK
      have hcols := (Finset.mem_product.mp (Finset.mem_filter.mp hpair).1)
      have hshell : ∀ u ∈ C.columns,
          u ∈ Sieve.paperShell F ⊤ (C.N / (Ideal.absNorm C.d : ℝ)) := by
        intro u hu
        obtain ⟨huad, hus, _⟩ := Finset.mem_filter.mp hu
        have huN := (Sieve.mem_idealAdmissibleFinset F c _ u).mp huad
        have hduN := (Sieve.mem_paperShell F c C.N _).mp hus
        apply (Sieve.mem_paperShell F ⊤ _ u).mpr
        refine ⟨huN.1, by simp, ?_, ?_⟩
        · apply (div_lt_iff₀ hd0).mpr
          change C.N < (Ideal.absNorm u : ℝ) * (Ideal.absNorm C.d : ℝ)
          simpa only [map_mul, Nat.cast_mul,
            mul_comm (Ideal.absNorm C.d : ℝ) (Ideal.absNorm u : ℝ)] using hduN.2.2.1
        · simpa only [ExplicitTerms.norm, mul_div_assoc] using huN.2.2
      let L : Finset (Ideal (𝓞 F)) := {p.1, p.2}
      have hL : L ⊆ Sieve.paperShell F ⊤ (C.N / (Ideal.absNorm C.d : ℝ)) := by
        intro u hu
        simp only [L, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact hshell _ hcols.1
        · exact hshell _ hcols.2
      let θ : Ideal (𝓞 F) → Ideal (𝓞 F) → ℂ := fun u v =>
        if u = p.1 ∧ v = p.2 then 1 else 0
      let η : ∀ u v : Ideal (𝓞 F),
          DedekindZetaZeroFree.RayClassCharacter F (u * v) := fun u v =>
        if h : C.ValidPair (u, v) then C.primitive (u, v) h
        else Sieve.Initial.liftCharacter (by simp [Ideal.dvd_iff_le]) (principalCharacter F)
      have hθ : ∀ u ∈ L, ∀ v ∈ L, ‖θ u v‖ ≤ 1 := by
        intro u _ v _
        dsimp [θ]
        split_ifs <;> norm_num
      obtain ⟨_, hmajor, hblock⟩ := hagg W δ CW hδ hδA hCW.le hsmall hlarge
        C.M C.N C.K hM hN hK0 C.d C.hd0 hd1 hdN L hL (fun _ => 1) θ hθ η
      have hc0 : 0 < (Ideal.absNorm c : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr D.original_ne_bot)
      have habsorb := TransformTail.absorb (Ideal.absNorm c : ℝ) ε 2 T CW
        hc0 hε hT hCW.le A hA horder C.M C.N C.K (norm C.d) hM hN hd1 hK
      have henergy : (∑ u ∈ L, ‖(1 : ℂ)‖ ^ 2) ≤ (2 : ℝ) := by
        have hc : L.card ≤ 2 := (Finset.card_insert_le p.1 {p.2}).trans (by simp)
        simpa only [norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
          using (show (L.card : ℝ) ≤ 2 by exact_mod_cast hc)
      have hnonneg : 0 ≤ (∑ u ∈ L, ‖(1 : ℂ)‖ ^ 2) := by positivity
      have hbound := hblock.trans (hmajor.trans
        (mul_le_mul_of_nonneg_right habsorb hnonneg))
      have heq : TransformTail.blockTail c C.d W C.M C.K L (fun _ => 1) θ η =
          primitiveMobiusTransformTail c C.d C.W C.M C.K p.1 p.2 (C.primitive p hp) := by
        have hηp : η p.1 p.2 = C.primitive p hp := by simp [η, hp]
        have hneq : p.1 ≠ p.2 := by
          intro he
          have htop : p.2 = ⊤ := by simpa only [he, sup_idem] using hp.huv
          exact hp.offDiagonal (by simp [he, htop])
        calc
          _ = TransformTail.mobiusTail c C.d W C.M C.K p.1 p.2 (η p.1 p.2) := by
            simp [TransformTail.blockTail, θ, L, hneq, Ne.symm hneq]
          _ = _ := by rw [hηp, hCW']; rfl
      rw [heq] at hbound
      calc
        _ ≤ B * Real.rpow (C.M * C.N) (-2) * (∑ u ∈ L, ‖(1 : ℂ)‖ ^ 2) := hbound
        _ ≤ B * Real.rpow (C.M * C.N) (-2) * 2 :=
          mul_le_mul_of_nonneg_left henergy (mul_nonneg hB
            (Real.rpow_nonneg (mul_pos hM0 hN0).le _))
        _ = _ := by ring
    · refine ⟨0, le_rfl, ?_⟩
      intro C _ _
      exact (hF C.hF).elim
  · refine ⟨0, le_rfl, ?_⟩
    intro C _ hCW
    exact (hW (hCW ▸ C.hW)).elim

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitAssembly

end

end

section
noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitAssembly
open ExplicitTerms

 theorem column_energy_le {F : Type} [Field F] [NumberField F]
    {c : Ideal (𝓞 F)} {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (C : Context Q) :
    (∑ u ∈ C.columns, ‖C.lam (C.d * u)‖ ^ 2) ≤ Sieve.energy F c C.N C.lam := by
  have hinj : Set.InjOn (fun u => C.d * u) (C.columns : Set (Ideal (𝓞 F))) := by
    intro u hu v hv h
    exact mul_left_cancel₀ C.hd0 h
  have heq := Finset.sum_image (f := fun b => ‖C.lam b‖ ^ 2) hinj
  rw [← heq]
  unfold Sieve.energy
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_filter.mp hu).2.1
  · intro b hb hnot
    positivity

 theorem pair_coefficient_sum_le {F : Type} [Field F] [NumberField F]
    {c : Ideal (𝓞 F)} {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (C : Context Q) :
    (∑ p ∈ C.pairs, ‖C.coefficient p‖) ≤
      (C.columns.card : ℝ) * Sieve.energy F c C.N C.lam := by
  calc
    (∑ p ∈ C.pairs, ‖C.coefficient p‖) ≤
        ∑ p ∈ C.columns ×ˢ C.columns, ‖C.coefficient p‖ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro p hp hn; exact norm_nonneg _
    _ = (∑ u ∈ C.columns, ‖C.lam (C.d * u)‖) ^ 2 := by
      rw [Finset.sum_product]
      simp only [Context.coefficient, norm_mul, norm_star]
      rw [← Finset.sum_mul_sum, pow_two]
    _ ≤ (C.columns.card : ℝ) * (∑ u ∈ C.columns, ‖C.lam (C.d * u)‖ ^ 2) :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (C.columns.card : ℝ) * Sieve.energy F c C.N C.lam :=
      mul_le_mul_of_nonneg_left (column_energy_le C) (Nat.cast_nonneg _)

theorem finite_pair_energy_bound (F : Type) [Field F] [NumberField F] :
    ∃ H : ℝ, 0 < H ∧
      ∀ {c : Ideal (𝓞 F)} {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
        (C : Context Q), 1 ≤ C.N → 1 ≤ norm C.d →
        (∑ p ∈ C.pairs, ‖C.coefficient p‖) ≤
          H * C.N * Sieve.energy F c C.N C.lam := by
  obtain ⟨H, hH, _, hcount⟩ := exists_ideal_count_bound_finset F
  refine ⟨2 * H, by linarith, ?_⟩
  intro c Q C hN hd
  have hbound : (C.columns.card : ℝ) ≤ H * (2 * C.N) := by
    apply hcount (2 * C.N) (by linarith) C.columns
    intro u hu
    have hnorm : (Ideal.absNorm u : ℝ) ≤ 2 * C.N / norm C.d :=
      ((Sieve.mem_idealAdmissibleFinset F c _ u).mp (Finset.mem_filter.mp hu).1).2.2
    exact hnorm.trans ((div_le_iff₀ (by linarith : 0 < norm C.d)).mpr (by nlinarith))
  have henergy : 0 ≤ Sieve.energy F c C.N C.lam := by
    unfold Sieve.energy; positivity
  exact (pair_coefficient_sum_le C).trans
    ((mul_le_mul_of_nonneg_right hbound henergy).trans_eq (by ring))
end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitAssembly

end

end

section
noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitAssembly.LocalTailAux

lemma cutoff_inner_bound (F : Type*) [Field F] [NumberField F]
    (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℝ → ℂ) (P : ℝ), 0 ≤ P →
      (∀ x : ℝ, 0 < x → ‖k x‖ ≤ P * Real.rpow x (-p)) →
      ∀ (T L : ℝ) (d : Ideal (𝓞 F)), 0 < T → 1 ≤ L → d ≠ ⊥ →
        ‖(T / (Ideal.absNorm d : ℝ) : ℂ) *
          ∑' b : Ideal (𝓞 F), ReflectedTails.dualCutoffSummand F k T L d b‖ ≤
          C * P * Real.rpow (L * T / (Ideal.absNorm d : ℝ)) (1-p) := by
  obtain ⟨C, hC, hbound⟩ := PoissonTruncation.exists_scaled_ideal_series_tail_bound F p hp
  refine ⟨C, hC, ?_⟩
  intro k P hP hk T L d hT hL hd
  have hnd : 0 < (Ideal.absNorm d : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hd)
  have hu : 0 < T / (Ideal.absNorm d : ℝ) := div_pos hT hnd
  have hb := (hbound P hP k hk _ hu).2.2.2 L hL
  have heq (b : Ideal (𝓞 F)) : ReflectedTails.dualCutoffSummand F k T L d b =
      if b ≠ ⊥ ∧ L < (Ideal.absNorm b : ℝ)
        then k ((T / (Ideal.absNorm d : ℝ)) * (Ideal.absNorm b : ℝ)) else 0 := by
    unfold ReflectedTails.dualCutoffSummand
    split_ifs <;> congr 1 <;> ring
  have hsum : Summable (fun b : Ideal (𝓞 F) =>
      ‖ReflectedTails.dualCutoffSummand F k T L d b‖) := by
    simpa only [heq, apply_ite norm, norm_zero] using hb.1
  have hi : ‖∑' b : Ideal (𝓞 F), ReflectedTails.dualCutoffSummand F k T L d b‖ ≤
      C * P * Real.rpow (T / (Ideal.absNorm d : ℝ)) (-p) * Real.rpow L (1-p) := by
    refine (norm_tsum_le_tsum_norm hsum).trans ?_
    simpa only [heq, apply_ite norm, norm_zero, Real.rpow_eq_pow] using hb.2.2.1
  rw [norm_mul, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
  refine (mul_le_mul_of_nonneg_left hi hu.le).trans_eq ?_
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  simp only [Real.rpow_eq_pow] at *
  rw [show L * T / (Ideal.absNorm d : ℝ) = L * (T / (Ideal.absNorm d : ℝ)) by ring,
    Real.mul_rpow hL0.le hu.le]
  have he : (T / (Ideal.absNorm d : ℝ)) * (T / (Ideal.absNorm d : ℝ)) ^ (-p) =
      (T / (Ideal.absNorm d : ℝ)) ^ (1-p) := by
    nth_rewrite 1 [← Real.rpow_one (T / (Ideal.absNorm d : ℝ))]
    rw [← Real.rpow_add hu]
    congr 1 <;> ring
  calc
    _ = C * P * L ^ (1-p) *
        ((T / (Ideal.absNorm d : ℝ)) * (T / (Ideal.absNorm d : ℝ)) ^ (-p)) := by ring
    _ = _ := by rw [he]; ring

theorem primal_tail_all_scale (F : Type*) [Field F] [NumberField F]
    (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℝ → ℂ) (P : ℝ), 0 ≤ P →
      (∀ x : ℝ, 0 < x → ‖g x‖ ≤ P * Real.rpow x (-p)) →
      ∀ (T Z : ℝ), 0 < T → 0 < Z →
      ∀ (D : Finset (Ideal (𝓞 F))), (∀ d ∈ D, d ≠ ⊥ ∧ Z < (Ideal.absNorm d : ℝ)) →
      ∀ (a : Ideal (𝓞 F) → ℂ), (∀ d ∈ D, ‖a d‖ ≤ 1) →
        ‖ReflectedTails.primalTail F g T D a‖ ≤
          C * P * (D.card : ℝ) * Real.rpow (Z / T) (-p) := by
  obtain ⟨C, hC, hb⟩ := PoissonTruncation.exists_scaled_ideal_series_tail_bound F p hp
  refine ⟨C, hC, ?_⟩
  intro g P hP hg T Z hT hZ D hD a ha
  have hterm : ∀ d ∈ D, ‖a d * ∑' b, ReflectedTails.primalSummand F g T d b‖ ≤
      C * P * Real.rpow (Z / T) (-p) := by
    intro d hd
    have hn : 0 < (Ideal.absNorm d : ℝ) := hZ.trans (hD d hd).2
    have hu : 0 < (Ideal.absNorm d : ℝ) / T := div_pos hn hT
    have hs := hb P hP g hg _ hu
    have heq (b : Ideal (𝓞 F)) : ReflectedTails.primalSummand F g T d b =
        if b = ⊥ then 0 else g (((Ideal.absNorm d : ℝ) / T) * (Ideal.absNorm b : ℝ)) := by
      unfold ReflectedTails.primalSummand
      split_ifs <;> congr 1 <;> ring
    have hsum : Summable (fun b : Ideal (𝓞 F) => ‖ReflectedTails.primalSummand F g T d b‖) := by
      simpa only [heq] using hs.1
    have hi : ‖∑' b, ReflectedTails.primalSummand F g T d b‖ ≤
        C * P * Real.rpow ((Ideal.absNorm d : ℝ) / T) (-p) := by
      refine (norm_tsum_le_tsum_norm hsum).trans ?_
      simpa only [heq, Real.rpow_eq_pow] using hs.2.2.1
    have hpow := Real.rpow_le_rpow_of_nonpos (div_pos hZ hT)
      (div_le_div_of_nonneg_right (hD d hd).2.le hT.le) (show -p ≤ 0 by linarith)
    calc
      _ = ‖a d‖ * ‖∑' b, ReflectedTails.primalSummand F g T d b‖ := norm_mul _ _
      _ ≤ 1 * (C * P * Real.rpow ((Ideal.absNorm d : ℝ) / T) (-p)) :=
        mul_le_mul (ha d hd) hi (norm_nonneg _) zero_le_one
      _ ≤ C * P * Real.rpow (Z / T) (-p) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hC hP)
  calc
    _ ≤ ∑ d ∈ D, ‖a d * ∑' b, ReflectedTails.primalSummand F g T d b‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ D, C * P * Real.rpow (Z / T) (-p) := Finset.sum_le_sum hterm
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

theorem small_dual_tail_all_scale (F : Type*) [Field F] [NumberField F]
    (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℝ → ℂ) (P : ℝ), 0 ≤ P →
      (∀ x : ℝ, 0 < x → ‖k x‖ ≤ P * Real.rpow x (-p)) →
      ∀ (T Y : ℝ), 0 < T → 0 < Y →
      ∀ (D : Finset (Ideal (𝓞 F))), (∀ d ∈ D, d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ Y) →
      ∀ (a : Ideal (𝓞 F) → ℂ), (∀ d ∈ D, ‖a d‖ ≤ 1) →
        ‖ReflectedTails.smallDualTail F k T D a‖ ≤
          C * P * (D.card : ℝ) * Real.rpow (T / Y) (1-p) := by
  obtain ⟨C, hC, hb⟩ := PoissonTruncation.exists_scaled_ideal_series_tail_bound F p hp
  refine ⟨C, hC, ?_⟩
  intro k P hP hk T Y hT hY D hD a ha
  have hterm : ∀ d ∈ D, ‖a d * (T / (Ideal.absNorm d : ℝ) : ℂ) *
      ∑' b, ReflectedTails.dualSummand F k T d b‖ ≤
      C * P * Real.rpow (T / Y) (1-p) := by
    intro d hd
    have hn : 0 < (Ideal.absNorm d : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (hD d hd).1)
    have hu : 0 < T / (Ideal.absNorm d : ℝ) := div_pos hT hn
    have hs := hb P hP k hk _ hu
    have heq (b : Ideal (𝓞 F)) : ReflectedTails.dualSummand F k T d b =
        if b = ⊥ then 0 else k ((T / (Ideal.absNorm d : ℝ)) * (Ideal.absNorm b : ℝ)) := by
      unfold ReflectedTails.dualSummand
      split_ifs <;> congr 1 <;> ring
    have hsum : Summable (fun b : Ideal (𝓞 F) => ‖ReflectedTails.dualSummand F k T d b‖) := by
      simpa only [heq] using hs.1
    have hi : ‖∑' b, ReflectedTails.dualSummand F k T d b‖ ≤
        C * P * Real.rpow (T / (Ideal.absNorm d : ℝ)) (-p) := by
      refine (norm_tsum_le_tsum_norm hsum).trans ?_
      simpa only [heq, Real.rpow_eq_pow] using hs.2.2.1
    have hip : ‖(T / (Ideal.absNorm d : ℝ) : ℂ) *
        ∑' b, ReflectedTails.dualSummand F k T d b‖ ≤
        C * P * Real.rpow (T / (Ideal.absNorm d : ℝ)) (1-p) := by
      rw [norm_mul, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
      refine (mul_le_mul_of_nonneg_left hi hu.le).trans_eq ?_
      simp only [Real.rpow_eq_pow]
      have he : (T / (Ideal.absNorm d : ℝ)) * (T / (Ideal.absNorm d : ℝ)) ^ (-p) =
          (T / (Ideal.absNorm d : ℝ)) ^ (1-p) := by
        nth_rewrite 1 [← Real.rpow_one (T / (Ideal.absNorm d : ℝ))]
        rw [← Real.rpow_add hu]
        congr 1 <;> ring
      calc
        _ = C * P * ((T / (Ideal.absNorm d : ℝ)) * (T / (Ideal.absNorm d : ℝ)) ^ (-p)) := by ring
        _ = _ := by rw [he]
    have hpow := Real.rpow_le_rpow_of_nonpos (div_pos hT hY)
      (div_le_div_of_nonneg_left hT.le hn (hD d hd).2) (show 1-p ≤ 0 by linarith)
    calc
      _ = ‖a d‖ * ‖(T / (Ideal.absNorm d : ℝ) : ℂ) *
          ∑' b, ReflectedTails.dualSummand F k T d b‖ := by rw [mul_assoc, norm_mul]
      _ ≤ 1 * (C * P * Real.rpow (T / (Ideal.absNorm d : ℝ)) (1-p)) :=
        mul_le_mul (ha d hd) hip (norm_nonneg _) zero_le_one
      _ ≤ C * P * Real.rpow (T / Y) (1-p) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hC hP)
  calc
    _ ≤ ∑ d ∈ D, ‖a d * (T / (Ideal.absNorm d : ℝ) : ℂ) *
        ∑' b, ReflectedTails.dualSummand F k T d b‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ D, C * P * Real.rpow (T / Y) (1-p) := Finset.sum_le_sum hterm
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

theorem dual_cutoff_tail_all_scale (F : Type*) [Field F] [NumberField F]
    (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℝ → ℂ) (P : ℝ), 0 ≤ P →
      (∀ x : ℝ, 0 < x → ‖k x‖ ≤ P * Real.rpow x (-p)) →
      ∀ (T Z L : ℝ), 0 < T → 0 < Z → 1 ≤ L →
      ∀ (D : Finset (Ideal (𝓞 F))), (∀ d ∈ D, d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ Z) →
      ∀ (a : Ideal (𝓞 F) → ℂ), (∀ d ∈ D, ‖a d‖ ≤ 1) →
        ‖ReflectedTails.dualCutoffTail F k T L D a‖ ≤
          C * P * (D.card : ℝ) * Real.rpow (L * T / Z) (1-p) := by
  obtain ⟨C, hC, hb⟩ := cutoff_inner_bound F p hp
  refine ⟨C, hC, ?_⟩
  intro k P hP hk T Z L hT hZ hL D hD a ha
  have hterm : ∀ d ∈ D, ‖a d * (T / (Ideal.absNorm d : ℝ) : ℂ) *
      ∑' b, ReflectedTails.dualCutoffSummand F k T L d b‖ ≤
      C * P * Real.rpow (L * T / Z) (1-p) := by
    intro d hd
    have hn : 0 < (Ideal.absNorm d : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (hD d hd).1)
    have hbase : L * T / Z ≤ L * T / (Ideal.absNorm d : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hn (hD d hd).2
    have hpow := Real.rpow_le_rpow_of_nonpos (div_pos (by positivity) hZ) hbase
      (show 1-p ≤ 0 by linarith)
    calc
      _ = ‖a d‖ * ‖(T / (Ideal.absNorm d : ℝ) : ℂ) *
          ∑' b, ReflectedTails.dualCutoffSummand F k T L d b‖ := by rw [mul_assoc, norm_mul]
      _ ≤ 1 * (C * P * Real.rpow (L * T / (Ideal.absNorm d : ℝ)) (1-p)) :=
        mul_le_mul (ha d hd) (hb k P hP hk T L d hT hL (hD d hd).1)
          (norm_nonneg _) zero_le_one
      _ ≤ C * P * Real.rpow (L * T / Z) (1-p) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hC hP)
  calc
    _ ≤ ∑ d ∈ D, ‖a d * (T / (Ideal.absNorm d : ℝ) : ℂ) *
        ∑' b, ReflectedTails.dualCutoffSummand F k T L d b‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ D, C * P * Real.rpow (L * T / Z) (1-p) := Finset.sum_le_sum hterm
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitAssembly.LocalTailAux

end

end

section

noncomputable section
open scoped NumberField Classical ContDiff
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitAssembly.LocalTailAux
open ExplicitTerms

private lemma global_power_of_two_ended (f : ℝ → ℂ) (P p : ℝ) (hp : 0 < p)
    (n : ℕ) (hn : p ≤ (n : ℝ))
    (hsmall : ∀ x : ℝ, 0 < x → x ≤ 1 → ‖f x‖ ≤ P * Real.rpow x (-p))
    (hlarge : ∀ x : ℝ, 1 ≤ x → ‖f x‖ ≤ P * Real.rpow x (-(n : ℝ)))
    (hP : 0 ≤ P) : ∀ x : ℝ, 0 < x → ‖f x‖ ≤ P * Real.rpow x (-p) := by
  intro x hx
  rcases le_or_gt x 1 with hx1 | hx1
  · exact hsmall x hx hx1
  · exact (hlarge x hx1.le).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1.le (neg_le_neg hn)) hP)

private lemma field_global_power (D : ℝ) (r : ℕ) (f : ℝ → ℂ) (hD : 0 < D)
    (hr : 1 ≤ r) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (p : ℝ) (hp : 0 < p) : ∃ P : ℝ, 0 < P ∧ ∀ x : ℝ, 0 < x →
      ‖DedekindZetaZeroFree.LargeSieve.fieldTransform D r f x‖ ≤ P * Real.rpow x (-p) := by
  obtain ⟨P, hP, hs, hl⟩ := DedekindZetaZeroFree.LargeSieve.fieldTransform_euler_two_ended_bound
    D r f hD hr hf hc 0 ⌈p⌉₊ p hp
  refine ⟨P, hP, global_power_of_two_ended _ P p hp ⌈p⌉₊ (Nat.le_ceil p) ?_ ?_ hP.le⟩
  · simpa using hs
  · simpa using hl

private lemma reflected_global_power (D : ℝ) (r : ℕ) (f : ℝ → ℂ) (a b : ℝ)
    (hD : 0 < D) (hr : 1 ≤ r) (hf : ContDiff ℝ ∞ f)
    (hsupp : Function.support f ⊆ Set.Icc a b) (ha : 0 < a) (hab : a < b)
    (p : ℝ) (hp : 0 < p) : ∃ P : ℝ, 0 < P ∧ ∀ x : ℝ, 0 < x →
      ‖DedekindZetaZeroFree.LargeSieve.SquareSecondPass.reflectedTransform D r f x‖ ≤ P * Real.rpow x (-p) := by
  obtain ⟨P, hP, hs, hl⟩ := DedekindZetaZeroFree.LargeSieve.reflectedSquareTransform_euler_two_ended_bound
    D r f a b hD hr hf hsupp ha hab 0 ⌈p⌉₊ p hp
  refine ⟨P, hP, global_power_of_two_ended _ P p hp ⌈p⌉₊ (Nat.le_ceil p) ?_ ?_ hP.le⟩
  · simpa using hs
  · simpa using hl

private lemma compact_sq (h : ℝ → ℂ) (hc : HasCompactSupport h) :
    HasCompactSupport (fun t : ℝ => h (t ^ 2)) := by
  obtain ⟨r, hr⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hc.isBounded
  apply HasCompactSupport.of_support_subset_isCompact
    (K := Set.Icc (-(|r| + 1)) (|r| + 1)) isCompact_Icc
  intro t ht
  have hmem : t ^ 2 ∈ tsupport h := subset_tsupport h ht
  have hbound : |t ^ 2| ≤ r := by
    have := hr hmem
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have : t ^ 2 ≤ |r| := le_trans (le_abs_self _) (hbound.trans (le_abs_self _))
  constructor <;> nlinarith [sq_nonneg (t + (|r| + 1)),
    sq_nonneg (t - (|r| + 1)), abs_nonneg r]

private lemma square_power (x p : ℝ) (hx : 0 < x) :
    Real.rpow (x ^ 2) (-(p / 2)) = Real.rpow x (-p) := by
  have h : Real.rpow x 2 = x ^ (2 : ℕ) := Real.rpow_two x
  rw [← h]
  have h2 : Real.rpow x (2 * (-(p/2))) =
      Real.rpow (Real.rpow x 2) (-(p/2)) := Real.rpow_mul hx.le 2 (-(p/2))
  rw [← h2]
  congr 1
  ring

theorem kernel_power_certificates
    {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
    {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (W : ℝ → ℝ) (p : ℝ) (hp : 1 < p) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ C : Context Q, C.W = W →
      ∀ x : ℝ, 0 < x →
        ‖C.source (x ^ 2)‖ ≤ P * Real.rpow x (-p) ∧
        ‖C.originalKernel x‖ ≤ P * Real.rpow x (-p) ∧
        ‖SquareSecondPass.weight (principalDiscriminant F) (principalComplexPlaces F)
          C.source x‖ ≤ P * Real.rpow x (-p) ∧
        ‖C.reflectedKernel x‖ ≤ P * Real.rpow x (-p) := by
  by_cases hW : Sieve.SieveWeight W
  · by_cases hF : NumberField.IsTotallyComplex F
    · let f : ℝ → ℂ := fun x => W x
      have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hW.smooth
      have hsupp : Function.support f ⊆ Set.Icc (1/2 : ℝ) (5/2) := by
        intro x hx
        by_contra hn
        exact hx (by simp [f, hW.zero_outside x hn])
      have hfc : HasCompactSupport f :=
        HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
      have hD := principalDiscriminant_pos F
      have hr := principalComplexPlaces_pos F hF
      have hp0 : 0 < p := by linarith
      obtain ⟨P₁, hP₁⟩ := isBounded_iff_forall_norm_le.mp
        (hfc.isCompact_range hf.continuous).isBounded
      have hP₁0 : 0 ≤ P₁ := (norm_nonneg (f 0)).trans (hP₁ _ (Set.mem_range_self 0))
      let P₀ := P₁ * Real.rpow 2 p
      have hP₀0 : 0 ≤ P₀ := by dsimp [P₀]; positivity
      have hsquare : ∀ x : ℝ, 0 < x → ‖f (x ^ 2)‖ ≤ P₀ * Real.rpow x (-p) := by
        intro x hx
        by_cases hx2 : x ≤ 2
        · have hneg : Real.rpow x (-p) = (Real.rpow x p)⁻¹ := Real.rpow_neg hx.le p
          have hdiv : Real.rpow (2 / x) p = Real.rpow 2 p / Real.rpow x p :=
            Real.div_rpow (by norm_num) hx.le p
          have hpow : 1 ≤ Real.rpow 2 p * Real.rpow x (-p) := by
            rw [hneg, ← div_eq_mul_inv, ← hdiv]
            exact Real.one_le_rpow ((one_le_div hx).mpr hx2) hp0.le
          exact (hP₁ _ (Set.mem_range_self _)).trans (by
            calc
              P₁ = P₁ * 1 := (mul_one _).symm
              _ ≤ P₁ * (Real.rpow 2 p * Real.rpow x (-p)) :=
                mul_le_mul_of_nonneg_left hpow hP₁0
              _ = P₀ * Real.rpow x (-p) := by dsimp [P₀]; ring)
        · have hn : x ^ 2 ∉ Set.Icc (1/2 : ℝ) (5/2) := by
            intro h
            have := h.2
            have : 2 < x := lt_of_not_ge hx2
            nlinarith
          rw [show f (x ^ 2) = 0 by simp [f, hW.zero_outside _ hn], norm_zero]
          exact mul_nonneg hP₀0 (Real.rpow_nonneg hx.le _)
      obtain ⟨P₂, hP₂, hb₂⟩ := field_global_power _ _ (fun x => f (x ^ 2)) hD hr
        (hf.comp (contDiff_id.pow 2)) (compact_sq f hfc) p hp0
      obtain ⟨P₃, hP₃, hb₃⟩ := field_global_power _ _ f hD hr hf hfc (p/2) (by positivity)
      obtain ⟨P₄, hP₄, hb₄⟩ := reflected_global_power _ _ f (1/2) (5/2) hD hr hf hsupp
        (by norm_num) (by norm_num) p hp0
      let P := P₀ + P₂ + P₃ + P₄
      have hP : 0 ≤ P := by dsimp [P]; positivity
      refine ⟨P, hP, ?_⟩
      intro C hCW x hx
      have hsource : C.source = f := by funext t; simp [Context.source, f, hCW]
      have he₀ : P₀ ≤ P := by dsimp [P]; linarith
      have he₂ : P₂ ≤ P := by dsimp [P]; linarith
      have he₃ : P₃ ≤ P := by dsimp [P]; linarith
      have he₄ : P₄ ≤ P := by dsimp [P]; linarith
      have hpow0 := Real.rpow_nonneg hx.le (-p)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hsource]
        exact (hsquare x hx).trans (mul_le_mul_of_nonneg_right he₀ hpow0)
      · change ‖fieldTransform _ _ (fun t => C.source (t ^ 2)) x‖ ≤ _
        rw [hsource]
        exact (hb₂ x hx).trans (mul_le_mul_of_nonneg_right he₂ hpow0)
      · rw [hsource]
        have hb := hb₃ (x ^ 2) (sq_pos_of_pos hx)
        rw [square_power x p hx] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right he₃ hpow0)
      · change ‖SquareSecondPass.reflectedTransform _ _ C.source x‖ ≤ _
        rw [hsource]
        exact (hb₄ x hx).trans (mul_le_mul_of_nonneg_right he₄ hpow0)
    · refine ⟨0, le_rfl, ?_⟩
      intro C _
      exact (hF C.hF).elim
  · refine ⟨0, le_rfl, ?_⟩
    intro C hCW
    exact (hW (hCW ▸ C.hW)).elim
end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitAssembly.LocalTailAux

end

end

section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/

noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitAssembly

open ExplicitTerms

def localBlockKernel {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
    {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p)
    (B : ℝ) (unit : Bool := false) : ℂ :=
  (∑ e ∈ C.mobiusDivisors, C.prefactor e p hp *
      ∑ a ∈ C.reflectedRows B unit,
        (C.primitive p hp) a *
          C.reflectedRemainder (p.1 * p.2)
            (Real.sqrt (C.dualScale e p / norm a)) (C.Y1 B e) (C.Z1 B e) C.L1) -
    ∑ a ∈ C.originalRows B unit,
      (C.primitive p hp) a *
        C.originalRemainder (c * C.d * (p.1 * p.2))
          (Real.sqrt (C.M / norm a)) (C.Y2 B) (C.Z2 B) C.L2

def localTailMajorant {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
    {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p) : ℝ :=
  ‖localBlockKernel C p hp 1 true‖ +
    ∑ B ∈ dyadicScales C, ‖localBlockKernel C p hp B‖

private lemma mu_norm {F : Type} [Field F] [NumberField F] (j : Ideal (𝓞 F)) :
    ‖(UniqueFactorizationMonoid.moebius j : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree j
  · rw [Squarefree.moebius_eq h]
    push_cast
    rw [norm_pow]
    simp
  · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree h]
    simp

private lemma three_tail_bound {F : Type} [Field F] [NumberField F]
    (a : ℝ) (ha : 1 < a) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (g k : ℝ → ℂ) (P : ℝ), 0 ≤ P →
      (∀ x, 0 < x → ‖g x‖ ≤ P * Real.rpow x (-a)) →
      (∀ x, 0 < x → ‖k x‖ ≤ P * Real.rpow x (-a)) →
      ∀ (j : Ideal (𝓞 F)), j ≠ ⊥ →
      ∀ (T Y Z L : ℝ), 0 < T → 0 < Y → 0 < Z → 1 ≤ L →
      ‖ReflectedTails.primalTail F g T ((idealDivisors j).filter (fun f => Z < norm f))
          (fun f => (UniqueFactorizationMonoid.moebius f : ℂ)) +
        ReflectedTails.smallDualTail F k T ((idealDivisors j).filter (fun f => norm f ≤ Y))
          (fun f => (UniqueFactorizationMonoid.moebius f : ℂ)) +
        ReflectedTails.dualCutoffTail F k T L
          ((idealDivisors j).filter (fun f => Y < norm f ∧ norm f ≤ Z))
          (fun f => (UniqueFactorizationMonoid.moebius f : ℂ))‖ ≤
      H * P * ((idealDivisors j).card : ℝ) * LocalTailAux.tailBudget a T Y Z L := by
  obtain ⟨Cg, hCg, hg⟩ := LocalTailAux.primal_tail_all_scale F a ha
  obtain ⟨Ck, hCk, hk⟩ := LocalTailAux.small_dual_tail_all_scale F a ha
  obtain ⟨Cl, hCl, hl⟩ := LocalTailAux.dual_cutoff_tail_all_scale F a ha
  refine ⟨Cg + Ck + Cl, by positivity, ?_⟩
  intro g k P hP hgp hkp j hj T Y Z L hT hY hZ hL
  have hgb := hg g P hP hgp T Z hT hZ ((idealDivisors j).filter (fun f => Z < norm f)) (fun f hf =>
    ⟨ne_bot_of_mem_idealDivisors (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2⟩)
    _ (fun f _ => mu_norm f)
  have hkb := hk k P hP hkp T Y hT hY ((idealDivisors j).filter (fun f => norm f ≤ Y)) (fun f hf =>
    ⟨ne_bot_of_mem_idealDivisors (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2⟩)
    _ (fun f _ => mu_norm f)
  have hlb := hl k P hP hkp T Z L hT hZ hL ((idealDivisors j).filter (fun f => Y < norm f ∧ norm f ≤ Z)) (fun f hf =>
    ⟨ne_bot_of_mem_idealDivisors (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2.2⟩)
    _ (fun f _ => mu_norm f)
  have hcard (s : Ideal (𝓞 F) → Prop) [DecidablePred s] :
      (((idealDivisors j).filter s).card : ℝ) ≤ ((idealDivisors j).card : ℝ) := by
    exact_mod_cast Finset.card_filter_le (idealDivisors j) s
  have hbud : ∀ x : ℝ, 0 < x → ∀ q : ℝ, 0 ≤ Real.rpow x q :=
    fun x hx q => Real.rpow_nonneg hx.le q
  have hg' := hgb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hcard _) (mul_nonneg hCg hP))
    (hbud (Z/T) (div_pos hZ hT) (-a)))
  have hk' := hkb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hcard _) (mul_nonneg hCk hP))
    (hbud (T/Y) (div_pos hT hY) (1-a)))
  have hl' := hlb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hcard _) (mul_nonneg hCl hP))
    (hbud (L*T/Z) (div_pos (mul_pos (zero_lt_one.trans_le hL) hT) hZ) (1-a)))
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hg' hk') hl').trans ?_)
  unfold LocalTailAux.tailBudget
  have h1 := hbud (Z/T) (div_pos hZ hT) (-a)
  have h2 := hbud (T/Y) (div_pos hT hY) (1-a)
  have h3 := hbud (L*T/Z) (div_pos (mul_pos (zero_lt_one.trans_le hL) hT) hZ) (1-a)
  have hm : 0 ≤ P * ((idealDivisors j).card : ℝ) := by positivity
  nlinarith [mul_nonneg (mul_nonneg hCg hm) h2, mul_nonneg (mul_nonneg hCg hm) h3,
    mul_nonneg (mul_nonneg hCk hm) h1, mul_nonneg (mul_nonneg hCk hm) h3,
    mul_nonneg (mul_nonneg hCl hm) h1, mul_nonneg (mul_nonneg hCl hm) h2]

private lemma norm_pos {F : Type} [Field F] [NumberField F] {j : Ideal (𝓞 F)}
    (hj : j ≠ ⊥) : 0 < norm j := by
  unfold ExplicitTerms.norm
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hj)

private lemma original_row_pos {F : Type} [Field F] [NumberField F]
    {c : Ideal (𝓞 F)} {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (C : Context Q) (B : ℝ) (unit : Bool) {r : Ideal (𝓞 F)}
    (hr : r ∈ C.originalRows B unit) : 0 < norm r := by
  cases unit
  · have hs := ((Sieve.mem_paperShell F (c * C.d) B r).mp (Finset.mem_filter.mp hr).1).1
    exact norm_pos hs.ne_zero
  · have he : r = ⊤ := Finset.mem_singleton.mp (Finset.mem_filter.mp hr).1
    simp [he, ExplicitTerms.norm]

private lemma reflected_row_pos {F : Type} [Field F] [NumberField F]
    {c : Ideal (𝓞 F)} {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (C : Context Q) (B : ℝ) (unit : Bool) {r : Ideal (𝓞 F)}
    (hr : r ∈ C.reflectedRows B unit) : 0 < norm r := by
  obtain ⟨tr, ht, rfl⟩ := Finset.mem_image.mp hr
  exact norm_pos (Finset.mem_filter.mp ht).2.2.2

private lemma thresholds_pos {F : Type} [Field F] [NumberField F]
    {c : Ideal (𝓞 F)} {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (C : Context Q) (hM : 1 ≤ C.M) (hN : 1 ≤ C.N) (hδ : 0 < C.δ)
    (B : ℝ) (hB : 0 < B) :
    (0 < C.Y2 B ∧ 0 < C.Z2 B ∧ 1 ≤ C.L2) ∧
    ∀ e ∈ C.mobiusDivisors, 0 < C.Y1 B e ∧ 0 < C.Z1 B e := by
  have hd := norm_pos C.hd0
  have hM0 : 0 < C.M := zero_lt_one.trans_le hM
  have hN0 : 0 < C.N := zero_lt_one.trans_le hN
  have hMN : 1 ≤ C.M * C.N := one_le_mul_of_one_le_of_one_le hM hN
  have hL : 1 ≤ C.L2 := by
    have hp := Real.one_le_rpow hMN (show 0 ≤ 2 * C.δ by positivity)
    unfold Context.L2 Context.L1
    simp only [Real.rpow_eq_pow]
    linarith
  refine ⟨⟨?_, ?_, hL⟩, ?_⟩
  · unfold Context.Y2
    simp only [Real.rpow_eq_pow]
    positivity
  · unfold Context.Z2
    simp only [Real.rpow_eq_pow]
    positivity
  · intro e he
    have he0 := norm_pos (ne_bot_of_mem_idealDivisors he)
    constructor
    · unfold Context.Y1
      simp only [Real.rpow_eq_pow]
      positivity
    · unfold Context.Z1
      simp only [Real.rpow_eq_pow]
      positivity

private lemma local_block_budget {F : Type} [Field F] [NumberField F]
    {c : Ideal (𝓞 F)} {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (W : ℝ → ℝ) (a : ℝ) (ha : 1 < a) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ C : Context Q, C.W = W →
      1 ≤ C.M → 1 ≤ C.N → 0 < C.δ →
      ∀ (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p)
        (B : ℝ) (unit : Bool), 0 < B →
        ‖localBlockKernel C p hp B unit‖ ≤ J * LocalTailAux.blockBudget C a p hp B unit := by
  obtain ⟨H, hH, ht⟩ := three_tail_bound (F := F) a ha
  obtain ⟨P, hP, hcert⟩ := LocalTailAux.kernel_power_certificates (Q := Q) W a ha
  refine ⟨H * P, mul_nonneg hH hP, ?_⟩
  intro C hW hM hN hδ p hp B unit hB
  have hthr := thresholds_pos C hM hN hδ B hB
  have hpc : p.1 * p.2 ≠ ⊥ := mul_ne_zero hp.hu0 hp.hv0
  have hc0 : c ≠ ⊥ := C.D.original_ne_bot
  have hj : (c * C.d) * (p.1 * p.2) ≠ ⊥ := mul_ne_zero (mul_ne_zero hc0 C.hd0) hpc
  have horig (r : Ideal (𝓞 F)) (hr : r ∈ C.originalRows B unit) :
      ‖C.originalRemainder ((c * C.d) * (p.1 * p.2)) (Real.sqrt (C.M / norm r))
        (C.Y2 B) (C.Z2 B) C.L2‖ ≤
      H * P * ((idealDivisors ((c * C.d) * (p.1 * p.2))).card : ℝ) *
        LocalTailAux.tailBudget a (Real.sqrt (C.M / norm r)) (C.Y2 B) (C.Z2 B) C.L2 := by
    exact ht _ _ P hP (fun x hx => (hcert C hW x hx).1)
      (fun x hx => (hcert C hW x hx).2.1) _ hj _ _ _ _
      (Real.sqrt_pos.mpr (div_pos (zero_lt_one.trans_le hM) (original_row_pos C B unit hr)))
      hthr.1.1 hthr.1.2.1 hthr.1.2.2
  have href (e : Ideal (𝓞 F)) (he : e ∈ C.mobiusDivisors)
      (r : Ideal (𝓞 F)) (hr : r ∈ C.reflectedRows B unit) :
      ‖C.reflectedRemainder (p.1 * p.2) (Real.sqrt (C.dualScale e p / norm r))
        (C.Y1 B e) (C.Z1 B e) C.L1‖ ≤
      H * P * ((idealDivisors (p.1 * p.2)).card : ℝ) *
        LocalTailAux.tailBudget a (Real.sqrt (C.dualScale e p / norm r)) (C.Y1 B e) (C.Z1 B e) C.L1 := by
    have hs : 0 < C.dualScale e p := by
      unfold Context.dualScale
      exact div_pos (mul_pos (norm_pos (ne_bot_of_mem_idealDivisors he)) (norm_pos hpc))
        (zero_lt_one.trans_le hM)
    have h := ht _ _ P hP (fun x hx => (hcert C hW x hx).2.2.1)
      (fun x hx => (hcert C hW x hx).2.2.2) _ hpc _ _ _ _
      (Real.sqrt_pos.mpr (div_pos hs (reflected_row_pos C B unit hr)))
      (hthr.2 e he).1 (hthr.2 e he).2 hthr.1.2.2
    convert h using 1 <;> simp only [Context.reflectedRemainder, ReflectedCoprimeTruncation.remainder,
      ReflectedTails.dualCutoffTail, ReflectedTails.dualCutoffSummand, Context.reflectedKernel,
      ExplicitTerms.norm, Complex.ofReal_div, Complex.ofReal_natCast, Context.L2]
    rfl
  have hchar (r : Ideal (𝓞 F)) : ‖C.primitive p hp r‖ ≤ 1 := RayOperations.norm_le_one _ _
  have hrbound :
      ‖∑ e ∈ C.mobiusDivisors, C.prefactor e p hp *
        ∑ r ∈ C.reflectedRows B unit, C.primitive p hp r *
          C.reflectedRemainder (p.1*p.2) (Real.sqrt (C.dualScale e p / norm r))
            (C.Y1 B e) (C.Z1 B e) C.L1‖ ≤
      H * P * (∑ e ∈ C.mobiusDivisors, ‖C.prefactor e p hp‖ *
        ∑ r ∈ C.reflectedRows B unit, ((idealDivisors (p.1*p.2)).card : ℝ) *
          LocalTailAux.tailBudget a (Real.sqrt (C.dualScale e p / norm r))
            (C.Y1 B e) (C.Z1 B e) C.L1) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [norm_mul]
    have hb := mul_le_mul (hchar r) (href e he r hr) (norm_nonneg _) zero_le_one
    simp only [one_mul] at hb
    have hh := mul_le_mul_of_nonneg_left hb (norm_nonneg (C.prefactor e p hp))
    convert hh using 1 <;> ring
  have hobound :
      ‖∑ r ∈ C.originalRows B unit, C.primitive p hp r *
        C.originalRemainder ((c*C.d)*(p.1*p.2)) (Real.sqrt (C.M / norm r))
          (C.Y2 B) (C.Z2 B) C.L2‖ ≤
      H * P * (∑ r ∈ C.originalRows B unit,
        ((idealDivisors ((c*C.d)*(p.1*p.2))).card : ℝ) *
          LocalTailAux.tailBudget a (Real.sqrt (C.M / norm r)) (C.Y2 B) (C.Z2 B) C.L2) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
    rw [norm_mul]
    have hh := mul_le_mul (hchar r) (horig r hr) (norm_nonneg _) zero_le_one
    simpa only [one_mul, mul_assoc] using hh
  exact (norm_sub_le _ _).trans ((add_le_add hrbound hobound).trans_eq (by
    unfold LocalTailAux.blockBudget
    ring))

theorem uniform_local_tail_pair
    {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
    {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (D : Sieve.AllIndexNormalizedFamilyData Q) (W : ℝ → ℝ)
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) (hδε : δ ≤ ε / 100) :
    ∃ B, 0 ≤ B ∧
      ∀ C : Context Q, C.D = D → C.W = W → C.δ = δ →
        1 ≤ C.M → 1 ≤ C.N →
        max 1 (C.N ^ 2 / C.M * Real.rpow (C.M * C.N) ε) ≤ C.K →
        C.K ≤ C.M * Real.rpow (C.M * C.N) (-ε) →
        1 ≤ norm C.d → norm C.d ≤ 2 * C.N →
        ∀ (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p),
          p ∈ C.pairs → localTailMajorant C p hp ≤ B * Real.rpow (C.M * C.N) (-2) := by
  let a : ℝ := 1 + (12 + 4 * δ) / δ
  have ha : 1 < a := by
    dsimp [a]
    have : 0 < (12 + 4 * δ) / δ := div_pos (by positivity) hδ
    linarith
  have hexp : 10 + 4 * δ - δ * (a-1) = -2 := by
    dsimp [a]
    field_simp
    <;> ring
  obtain ⟨J, hJ, hblock⟩ := local_block_budget (Q := Q) W a ha
  obtain ⟨G, hG, hgeom⟩ := LocalTailAux.geometric_pair_budget D ε hε δ hδ hδε a ha
  refine ⟨J * G, mul_nonneg hJ hG, ?_⟩
  intro C hD hW heδ hM hN hKlo hKhi hd1 hd2 p hp hpair
  have hcδ : 0 < C.δ := by rw [heδ]; exact hδ
  have hmajor : localTailMajorant C p hp ≤ J * LocalTailAux.pairBudget C a p hp := by
    unfold localTailMajorant LocalTailAux.pairBudget
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (hblock C hW hM hN hcδ p hp 1 true (by norm_num))
      (Finset.sum_le_sum fun B hB => ?_)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
    exact hblock C hW hM hN hcδ p hp _ false (pow_pos (by norm_num) _)
  have hg := hgeom C hD heδ hM hN hKlo hKhi hd1 hd2 p hp hpair
  rw [hexp] at hg
  exact hmajor.trans ((mul_le_mul_of_nonneg_left hg hJ).trans_eq (by ring))

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitAssembly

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

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitAssembly

open ExplicitTerms

section FiniteAlgebra
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

private theorem R_pairSum (C : Context Q) (B : ℝ) (unit : Bool) :
    R C B unit = C.pairSum (fun p hp => C.coefficient p * localBlockKernel C p hp B unit) := by
  unfold R Context.pairSum localBlockKernel
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs <;> simp [mul_sub]

private theorem pairSum_norm_le (C : Context Q)
    (f : (p : Ideal (𝓞 F) × Ideal (𝓞 F)) → C.ValidPair p → ℂ) :
    ‖C.pairSum f‖ ≤ ∑ p ∈ C.pairs, if hp : C.ValidPair p then ‖f p hp‖ else 0 := by
  unfold Context.pairSum
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs <;> simp

private theorem R_norm_le (C : Context Q) (B : ℝ) (unit : Bool) :
    ‖R C B unit‖ ≤ ∑ p ∈ C.pairs,
      if hp : C.ValidPair p then
        ‖C.coefficient p‖ * ‖localBlockKernel C p hp B unit‖ else 0 := by
  rw [R_pairSum]
  simpa only [norm_mul] using pairSum_norm_le C
    (fun p hp => C.coefficient p * localBlockKernel C p hp B unit)

private theorem total_norm_le (C : Context Q) :
    ‖totalRemainder C‖ ≤ ∑ p ∈ C.pairs,
      if hp : C.ValidPair p then ‖C.coefficient p‖ *
        (‖primitiveMobiusTransformTail c C.d C.W C.M C.K p.1 p.2
            (C.primitive p hp)‖ + localTailMajorant C p hp) else 0 := by
  have hcut := pairSum_norm_le C (fun p hp => C.coefficient p *
    primitiveMobiusTransformTail c C.d C.W C.M C.K p.1 p.2 (C.primitive p hp))
  simp only [norm_mul] at hcut
  have hloc := R_norm_le C 1 true
  have hsum := Finset.sum_le_sum (fun B (_ : B ∈ dyadicScales C) => R_norm_le C B false)
  unfold totalRemainder
  calc
    ‖cutoffRemainder C + R C 1 true + ∑ B ∈ dyadicScales C, R C B‖ ≤
      ‖cutoffRemainder C‖ + ‖R C 1 true‖ + ∑ B ∈ dyadicScales C, ‖R C B‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sum_le _ _))
    _ ≤ _ := add_le_add (add_le_add hcut hloc) hsum
    _ = _ := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hv : C.ValidPair p
      · simp only [dif_pos hv, localTailMajorant, mul_add, Finset.mul_sum, add_assoc]
      · simp only [dif_neg hv, Finset.sum_const_zero, add_zero]

end FiniteAlgebra

theorem uniform_remainder_small_delta
    {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
    {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (D : Sieve.AllIndexNormalizedFamilyData Q) (W : ℝ → ℝ)
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) (hδε : δ ≤ ε / 100) :
    ∃ A : ℝ, 0 < A ∧
      ∀ C : Context Q, C.D = D → C.W = W → C.δ = δ →
        1 ≤ C.M → 1 ≤ C.N →
        max 1 (C.N ^ 2 / C.M * Real.rpow (C.M * C.N) ε) ≤ C.K →
        C.K ≤ C.M * Real.rpow (C.M * C.N) (-ε) →
        1 ≤ norm C.d → norm C.d ≤ 2 * C.N →
        ‖totalRemainder C‖ ≤ A * Sieve.energy F c C.N C.lam := by
  obtain ⟨Bc, hBc, hcut⟩ := cutoff_pair_decay D W ε hε
  obtain ⟨Bl, hBl, hloc⟩ := uniform_local_tail_pair D W ε hε δ hδ hδε
  obtain ⟨H, hH, hpair⟩ := finite_pair_energy_bound F
  let A := (Bc + Bl) * H + 1
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro C hD hW hdelta hM hN hK hKup hd hdN
  have hKlo : C.N ^ 2 / C.M * Real.rpow (C.M * C.N) ε ≤ C.K :=
    (le_max_right _ _).trans hK
  have hS : 1 ≤ C.M * C.N := one_le_mul_of_one_le_of_one_le hM hN
  have hSpos : 0 < C.M * C.N := by linarith
  have hSN : C.N ≤ C.M * C.N := by nlinarith
  have hpower : Real.rpow (C.M * C.N) (-2) * C.N ≤ 1 := by
    have hpow : Real.rpow (C.M * C.N) (-2) = ((C.M * C.N) ^ 2)⁻¹ :=
      (Real.rpow_neg hSpos.le (2 : ℝ)).trans
        (congrArg Inv.inv (Real.rpow_two (C.M * C.N)))
    rw [hpow]
    apply (inv_mul_le_iff₀ (pow_pos hSpos 2)).mpr
    nlinarith
  have henergy : 0 ≤ Sieve.energy F c C.N C.lam := by
    unfold Sieve.energy; positivity
  have hB : 0 ≤ Bc + Bl := add_nonneg hBc hBl
  have hpow0 : 0 ≤ Real.rpow (C.M * C.N) (-2) := Real.rpow_nonneg hSpos.le _
  calc
    ‖totalRemainder C‖ ≤ ∑ p ∈ C.pairs,
        if hp : C.ValidPair p then ‖C.coefficient p‖ *
          (‖primitiveMobiusTransformTail c C.d C.W C.M C.K p.1 p.2
              (C.primitive p hp)‖ + localTailMajorant C p hp) else 0 := total_norm_le C
    _ ≤ ∑ p ∈ C.pairs, ‖C.coefficient p‖ *
        ((Bc + Bl) * Real.rpow (C.M * C.N) (-2)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hv : C.ValidPair p := (Finset.mem_filter.mp hp).2
      rw [dif_pos hv]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [add_mul] using add_le_add
        (hcut C hD hW hM hN hKlo hd hdN p hv hp)
        (hloc C hD hW hdelta hM hN hK hKup hd hdN p hv hp)
    _ = ((Bc + Bl) * Real.rpow (C.M * C.N) (-2)) *
        (∑ p ∈ C.pairs, ‖C.coefficient p‖) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p hp; ring
    _ ≤ ((Bc + Bl) * Real.rpow (C.M * C.N) (-2)) *
        (H * C.N * Sieve.energy F c C.N C.lam) :=
      mul_le_mul_of_nonneg_left (hpair C hN hd) (mul_nonneg hB hpow0)
    _ = ((Bc + Bl) * H * Sieve.energy F c C.N C.lam) *
        (Real.rpow (C.M * C.N) (-2) * C.N) := by ring
    _ ≤ ((Bc + Bl) * H * Sieve.energy F c C.N C.lam) * 1 :=
      mul_le_mul_of_nonneg_left hpower (by positivity)
    _ ≤ A * Sieve.energy F c C.N C.lam := by
      dsimp [A]; nlinarith

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitAssembly

end

end

end
