-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import DZ436.P0397
public import DZ436.P0383
public import DZ436.P0379
public import DZ436.P0409
public import DZ436.P0394
public import DZ436.P0372
public import DZ436.P0302
public import DZ436.P0416
public import DZ436.P0362
public import DZ436.P0284
public import DZ436.P0292
public import DZ436.P0242
public import DZ436.P0294
public import DZ436.P0240
public import DZ436.P0228
public import DZ436.P0323
public import DZ436.P0296
public import DZ436.P0367

@[expose] public section

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.FiniteDisjointSupportInequality
section






/-
https://github.com/openai/math
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/OAI/NumberTheory/DirichletL/QuadraticSieve/CoprimeBilinearBound.lean.
-/

namespace DedekindZetaZeroFree.LargeSieve.Vendor.CoprimeBilinear

noncomputable section
open scoped Classical BigOperators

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

private lemma masked_coefficient_energy {P L : Type*} [DecidableEq P] [Fintype L]
    (B : Finset P) (left : L → Finset P) (hl : ∀ j, left j ⊆ B) (a : L → ℂ) :
    (∑ D ∈ B.powerset, ∑ j, ‖(if D ⊆ left j then a j else 0 : ℂ)‖ ^ 2)
      = ∑ j, (2 : ℝ) ^ (left j).card * ‖a j‖ ^ 2 := by
  have hterm : ∀ (D : Finset P) (j : L),
      ‖(if D ⊆ left j then a j else 0 : ℂ)‖ ^ 2 = if D ⊆ left j then ‖a j‖ ^ 2 else 0 := by
    intro D j
    by_cases h : D ⊆ left j <;> simp [h]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hstep : (∑ D ∈ B.powerset, (if D ⊆ left j then ‖a j‖ ^ 2 else 0 : ℝ))
      = (∑ D ∈ B.powerset, (if D ⊆ left j then (1 : ℝ) else 0)) * ‖a j‖ ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro D _
    split_ifs <;> ring
  rw [hstep]
  have hfilt : B.powerset.filter (fun D => D ⊆ left j) = (left j).powerset := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨fun x hx => hl j (h hx), h⟩⟩
  rw [Finset.sum_boole, hfilt, Finset.card_powerset]
  push_cast
  ring

theorem disjoint_bilinear_expansion
    {P L T : Type*} [DecidableEq P] [Fintype L] [Fintype T]
    (ambient : Finset P) (s : L → Finset P) (t : T → Finset P)
    (hs : ∀ l, s l ⊆ ambient) (ht : ∀ k, t k ⊆ ambient)
    (z : L → ℂ) (v : T → ℂ) :
    (∑ l, ∑ k, if Disjoint (s l) (t k) then z l * star (v k) else 0) =
      ∑ D ∈ ambient.powerset, (-1 : ℂ) ^ D.card *
        ((∑ l, if D ⊆ s l then z l else 0) *
          star (∑ k, if D ⊆ t k then v k else 0)) := by
  have hp (l : L) (k : T) :
      (if Disjoint (s l) (t k) then z l * star (v k) else 0) =
      ∑ D ∈ ambient.powerset, (-1 : ℂ) ^ D.card *
        (if D ⊆ s l ∧ D ⊆ t k then z l * star (v k) else 0) := by
    calc
      (if Disjoint (s l) (t k) then z l * star (v k) else 0)
          = (if Disjoint (s l) (t k) then (1 : ℂ) else 0) * (z l * star (v k)) := by
            split_ifs <;> simp
      _ = (∑ D ∈ ambient.powerset, (-1 : ℂ) ^ D.card *
            (if D ⊆ s l ∧ D ⊆ t k then 1 else 0)) * (z l * star (v k)) := by
            rw [disjoint_indicator_expansion ambient (s l) (t k) (hs l) (ht k)]
      _ = ∑ D ∈ ambient.powerset, (-1 : ℂ) ^ D.card *
            (if D ⊆ s l ∧ D ⊆ t k then z l * star (v k) else 0) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro D _
            split_ifs <;> simp
  simp_rw [hp]
  calc
    _ = ∑ l, ∑ D ∈ ambient.powerset, ∑ k, (-1 : ℂ) ^ D.card *
        (if D ⊆ s l ∧ D ⊆ t k then z l * star (v k) else 0) := by
      apply Finset.sum_congr rfl
      intro l _
      exact Finset.sum_comm
    _ = ∑ D ∈ ambient.powerset, ∑ l, ∑ k, (-1 : ℂ) ^ D.card *
        (if D ⊆ s l ∧ D ⊆ t k then z l * star (v k) else 0) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro D _
      simp_rw [← Finset.mul_sum]
      congr 1
      have hstar : star (∑ k, if D ⊆ t k then v k else 0)
          = ∑ k, if D ⊆ t k then star (v k) else 0 := by
        rw [star_sum]
        apply Finset.sum_congr rfl
        intro k _
        split_ifs <;> simp
      rw [hstar, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      by_cases hl : D ⊆ s l <;> by_cases hk : D ⊆ t k <;> simp [hl, hk]

theorem coprime_bilinear_operator_bound
    {R L T P : Type*} [Fintype R] [Fintype L] [Fintype T]
    [Fintype P] [DecidableEq P]
    (s : L → Finset P) (t : T → Finset P)
    (A : R → L → ℂ) (B : R → T → ℂ)
    (UA UB : ℝ) (hUA : 0 ≤ UA) (hUB : 0 ≤ UB)
    (hA : ∀ x : L → ℂ,
      (∑ r, ‖∑ l, A r l * x l‖ ^ 2) ≤ UA * ∑ l, ‖x l‖ ^ 2)
    (hB : ∀ y : T → ℂ,
      (∑ r, ‖∑ k, B r k * y k‖ ^ 2) ≤ UB * ∑ k, ‖y k‖ ^ 2)
    (x : L → ℂ) (y : T → ℂ) :
    (∑ r, ‖∑ l, ∑ k, if Disjoint (s l) (t k) then
      (A r l * x l) * star (B r k * y k) else 0‖) ^ 2 ≤
      UA * UB * (∑ l, (2 : ℝ) ^ (s l).card * ‖x l‖ ^ 2) *
        (∑ k, (2 : ℝ) ^ (t k).card * ‖y k‖ ^ 2) := by
  let ambient : Finset P := (Finset.univ.biUnion s) ∪ (Finset.univ.biUnion t)
  have hs : ∀ l, s l ⊆ ambient := fun l =>
    le_trans (Finset.subset_biUnion_of_mem s (Finset.mem_univ l)) Finset.subset_union_left
  have ht : ∀ k, t k ⊆ ambient := fun k =>
    le_trans (Finset.subset_biUnion_of_mem t (Finset.mem_univ k)) Finset.subset_union_right
  let X (D : Finset P) (r : R) : ℂ := ∑ l, A r l * (if D ⊆ s l then x l else 0)
  let Y (D : Finset P) (r : R) : ℂ := ∑ k, B r k * (if D ⊆ t k then y k else 0)
  have heq (r : R) :
      (∑ l, ∑ k, if Disjoint (s l) (t k) then
        (A r l * x l) * star (B r k * y k) else 0) =
        ∑ D ∈ ambient.powerset, (-1 : ℂ) ^ D.card * (X D r * star (Y D r)) := by
    rw [disjoint_bilinear_expansion ambient s t hs ht (fun l => A r l * x l)
      (fun k => B r k * y k)]
    simp only [X, Y, mul_ite, mul_zero]
  have hnorm :
      (∑ r, ‖∑ l, ∑ k, if Disjoint (s l) (t k) then
        (A r l * x l) * star (B r k * y k) else 0‖) ≤
        ∑ D ∈ ambient.powerset, ∑ r, ‖X D r‖ * ‖Y D r‖ := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro r _
    rw [heq r]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro D _
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_star]
    exact le_rfl
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq
    (ambient.powerset ×ˢ (Finset.univ : Finset R))
    (fun di => ‖X di.1 di.2‖) (fun di => ‖Y di.1 di.2‖)
  simp only [Finset.sum_product] at hCS
  have hX : (∑ D ∈ ambient.powerset, ∑ r, ‖X D r‖ ^ 2) ≤
      UA * ∑ l, (2 : ℝ) ^ (s l).card * ‖x l‖ ^ 2 := by
    calc
      _ ≤ ∑ D ∈ ambient.powerset, UA * ∑ l, ‖(if D ⊆ s l then x l else 0 : ℂ)‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro D _
        exact hA (fun l => if D ⊆ s l then x l else 0)
      _ = _ := by rw [← Finset.mul_sum, masked_coefficient_energy ambient s hs x]
  have hY : (∑ D ∈ ambient.powerset, ∑ r, ‖Y D r‖ ^ 2) ≤
      UB * ∑ k, (2 : ℝ) ^ (t k).card * ‖y k‖ ^ 2 := by
    calc
      _ ≤ ∑ D ∈ ambient.powerset, UB * ∑ k, ‖(if D ⊆ t k then y k else 0 : ℂ)‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro D _
        exact hB (fun k => if D ⊆ t k then y k else 0)
      _ = _ := by rw [← Finset.mul_sum, masked_coefficient_energy ambient t ht y]
  have hmain : UA * UB * (∑ l, (2 : ℝ) ^ (s l).card * ‖x l‖ ^ 2) *
        (∑ k, (2 : ℝ) ^ (t k).card * ‖y k‖ ^ 2)
      = (UA * ∑ l, (2 : ℝ) ^ (s l).card * ‖x l‖ ^ 2) *
        (UB * ∑ k, (2 : ℝ) ^ (t k).card * ‖y k‖ ^ 2) := by ring
  rw [hmain]
  refine (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hnorm 2).trans
    (hCS.trans (mul_le_mul hX hY ?_ ?_))
  · exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  · exact mul_nonneg hUA (Finset.sum_nonneg (fun _ _ => mul_nonneg (by norm_num) (sq_nonneg _)))

end
end DedekindZetaZeroFree.LargeSieve.Vendor.CoprimeBilinear

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.DivisorIncidenceRectangles
section







/-
https://github.com/openai/math
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/OAI/NumberTheory/DirichletL/QuadraticSieve/CoprimeBilinearBound.lean.
-/

namespace DedekindZetaZeroFree.LargeSieve.Vendor.DivisorBlocks

noncomputable section
open scoped NumberField Classical BigOperators

theorem divisor_block_bound
    {R L T P D E : Type*}
    [Fintype R] [Fintype L] [Fintype T] [Fintype P] [DecidableEq P]
    [Fintype D] [Fintype E]
    (s : L → Finset P) (t : T → Finset P)
    (IL : D → L → Prop) (IR : E → T → Prop)
    (A : D → R → L → ℂ) (B : E → R → T → ℂ)
    (UA UB : ℝ) (hUA : 0 ≤ UA) (hUB : 0 ≤ UB)
    (hA : ∀ d (z : L → ℂ),
      (∑ r, ‖∑ l, A d r l * z l‖ ^ 2) ≤ UA * ∑ l, ‖z l‖ ^ 2)
    (hB : ∀ e (v : T → ℂ),
      (∑ r, ‖∑ k, B e r k * v k‖ ^ 2) ≤ UB * ∑ k, ‖v k‖ ^ 2)
    (x : L → ℂ) (y : T → ℂ) :
    (∑ d, ∑ e, ∑ r, ‖∑ l, ∑ k, if Disjoint (s l) (t k) then
      (A d r l * (if IL d l then x l else 0)) *
        star (B e r k * (if IR e k then y k else 0)) else 0‖) ^ 2 ≤
      (Fintype.card D : ℝ) * (Fintype.card E : ℝ) * UA * UB *
        (∑ l, (2 : ℝ) ^ (s l).card *
          ((Finset.univ.filter (fun d => IL d l)).card : ℝ) * ‖x l‖ ^ 2) *
        (∑ k, (2 : ℝ) ^ (t k).card *
          ((Finset.univ.filter (fun e => IR e k)).card : ℝ) * ‖y k‖ ^ 2) := by
  classical
  set V : D → E → ℝ := fun d e => ∑ r, ‖∑ l, ∑ k, if Disjoint (s l) (t k) then
      (A d r l * (if IL d l then x l else 0)) *
        star (B e r k * (if IR e k then y k else 0)) else 0‖ with hV

  have hcell : ∀ d e, V d e ^ 2 ≤ UA * UB *
      (∑ l, (2 : ℝ) ^ (s l).card * (if IL d l then ‖x l‖ ^ 2 else 0)) *
      (∑ k, (2 : ℝ) ^ (t k).card * (if IR e k then ‖y k‖ ^ 2 else 0)) := by
    intro d e
    have h := DedekindZetaZeroFree.LargeSieve.Vendor.CoprimeBilinear.coprime_bilinear_operator_bound
      s t (A d) (B e) UA UB hUA hUB (hA d) (hB e)
      (fun l => if IL d l then x l else 0) (fun k => if IR e k then y k else 0)
    have h2 : (∑ l, (2 : ℝ) ^ (s l).card * ‖(if IL d l then x l else 0 : ℂ)‖ ^ 2) =
        ∑ l, (2 : ℝ) ^ (s l).card * (if IL d l then ‖x l‖ ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      split <;> simp
    have h3 : (∑ k, (2 : ℝ) ^ (t k).card * ‖(if IR e k then y k else 0 : ℂ)‖ ^ 2) =
        ∑ k, (2 : ℝ) ^ (t k).card * (if IR e k then ‖y k‖ ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      split <;> simp
    rw [h2, h3] at h
    simpa only [hV] using h

  have hcs : (∑ d, ∑ e, V d e) ^ 2 ≤
      ((Fintype.card D : ℝ) * (Fintype.card E : ℝ)) * (∑ d, ∑ e, V d e ^ 2) := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (D × E)))
      (f := fun p : D × E => V p.1 p.2)
    simp only [Finset.card_univ, Fintype.card_prod, Nat.cast_mul] at h
    rw [Fintype.sum_prod_type] at h
    rw [Fintype.sum_prod_type] at h
    exact h

  have hsumsq : (∑ d, ∑ e, V d e ^ 2) ≤ UA * UB *
      (∑ d, ∑ l, (2 : ℝ) ^ (s l).card * (if IL d l then ‖x l‖ ^ 2 else 0)) *
      (∑ e, ∑ k, (2 : ℝ) ^ (t k).card * (if IR e k then ‖y k‖ ^ 2 else 0)) := by
    have hstep : (∑ d, ∑ e, UA * UB *
            (∑ l, (2 : ℝ) ^ (s l).card * (if IL d l then ‖x l‖ ^ 2 else 0)) *
            (∑ k, (2 : ℝ) ^ (t k).card * (if IR e k then ‖y k‖ ^ 2 else 0))) =
        UA * UB *
            (∑ d, ∑ l, (2 : ℝ) ^ (s l).card * (if IL d l then ‖x l‖ ^ 2 else 0)) *
            (∑ e, ∑ k, (2 : ℝ) ^ (t k).card * (if IR e k then ‖y k‖ ^ 2 else 0)) := by
      rw [← Fintype.sum_mul_sum (fun d => UA * UB *
            (∑ l, (2 : ℝ) ^ (s l).card * (if IL d l then ‖x l‖ ^ 2 else 0)))
            (fun e => ∑ k, (2 : ℝ) ^ (t k).card * (if IR e k then ‖y k‖ ^ 2 else 0))]
      rw [← Finset.mul_sum Finset.univ
        (fun d => ∑ l, (2 : ℝ) ^ (s l).card * (if IL d l then ‖x l‖ ^ 2 else 0)) (UA * UB)]
    calc (∑ d, ∑ e, V d e ^ 2)
        ≤ ∑ d, ∑ e, UA * UB *
            (∑ l, (2 : ℝ) ^ (s l).card * (if IL d l then ‖x l‖ ^ 2 else 0)) *
            (∑ k, (2 : ℝ) ^ (t k).card * (if IR e k then ‖y k‖ ^ 2 else 0)) :=
          Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun e _ => hcell d e
      _ = _ := hstep

  have hLd : (∑ d, ∑ l, (2 : ℝ) ^ (s l).card * (if IL d l then ‖x l‖ ^ 2 else 0)) =
      ∑ l, (2 : ℝ) ^ (s l).card *
        ((Finset.univ.filter (fun d => IL d l)).card : ℝ) * ‖x l‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hinner : (∑ d, (if IL d l then ‖x l‖ ^ 2 else 0)) =
        ((Finset.univ.filter (fun d => IL d l)).card : ℝ) * ‖x l‖ ^ 2 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum Finset.univ
      (fun d => if IL d l then ‖x l‖ ^ 2 else 0) ((2 : ℝ) ^ (s l).card), hinner]
    ring
  have hRe : (∑ e, ∑ k, (2 : ℝ) ^ (t k).card * (if IR e k then ‖y k‖ ^ 2 else 0)) =
      ∑ k, (2 : ℝ) ^ (t k).card *
        ((Finset.univ.filter (fun e => IR e k)).card : ℝ) * ‖y k‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hinner : (∑ e, (if IR e k then ‖y k‖ ^ 2 else 0)) =
        ((Finset.univ.filter (fun e => IR e k)).card : ℝ) * ‖y k‖ ^ 2 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum Finset.univ
      (fun e => if IR e k then ‖y k‖ ^ 2 else 0) ((2 : ℝ) ^ (t k).card), hinner]
    ring
  have hmain : (∑ d, ∑ e, V d e) ^ 2 ≤
      (Fintype.card D : ℝ) * (Fintype.card E : ℝ) * UA * UB *
        (∑ d, ∑ l, (2 : ℝ) ^ (s l).card * (if IL d l then ‖x l‖ ^ 2 else 0)) *
        (∑ e, ∑ k, (2 : ℝ) ^ (t k).card * (if IR e k then ‖y k‖ ^ 2 else 0)) := by
    calc (∑ d, ∑ e, V d e) ^ 2
        ≤ ((Fintype.card D : ℝ) * (Fintype.card E : ℝ)) * (∑ d, ∑ e, V d e ^ 2) := hcs
      _ ≤ ((Fintype.card D : ℝ) * (Fintype.card E : ℝ)) * (UA * UB *
            (∑ d, ∑ l, (2 : ℝ) ^ (s l).card * (if IL d l then ‖x l‖ ^ 2 else 0)) *
            (∑ e, ∑ k, (2 : ℝ) ^ (t k).card * (if IR e k then ‖y k‖ ^ 2 else 0))) :=
          mul_le_mul_of_nonneg_left hsumsq (by positivity)
      _ = _ := by ring
  simpa only [hV, hLd, hRe] using hmain

end
end DedekindZetaZeroFree.LargeSieve.Vendor.DivisorBlocks

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.Divisors.IdealDivisorRectangleOperatorBound
section







noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Sieve.DivisorSeparation

def idealDivisorRectangle (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (S T R U V : Finset (Ideal (𝓞 F)))
    (x y : Ideal (𝓞 F) → ℂ) : ℝ :=
  ∑ d ∈ S, ∑ e ∈ T, ∑ a ∈ R,
    ‖∑ u ∈ U, ∑ v ∈ V,
      if u ⊔ v = ⊤ ∧ d ∣ u ∧ e ∣ v then
        x u * (starRingEnd ℂ) (y v) * (Q.χ u) a *
          (starRingEnd ℂ) ((Q.χ v) a)
      else 0‖

private lemma rectangle_support_disjoint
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

set_option maxHeartbeats 2000000 in

theorem rectangle_operator_bound
    {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (S T R U V : Finset (Ideal (𝓞 F)))
    (hU : ∀ u ∈ U, u ≠ ⊥) (hV : ∀ v ∈ V, v ≠ ⊥)
    (UA UB : ℝ) (hUA : 0 ≤ UA) (hUB : 0 ≤ UB)
    (hA : ∀ d ∈ S, ∀ z : Ideal (𝓞 F) → ℂ,
      (∑ a ∈ R, ‖∑ u ∈ U,
        if d ∣ u then z u * (Q.χ u) a else 0‖ ^ 2) ≤
      UA * (∑ u ∈ U, ‖z u‖ ^ 2))
    (hB : ∀ e ∈ T, ∀ z : Ideal (𝓞 F) → ℂ,
      (∑ a ∈ R, ‖∑ v ∈ V,
        if e ∣ v then z v * (Q.χ v) a else 0‖ ^ 2) ≤
      UB * (∑ v ∈ V, ‖z v‖ ^ 2))
    (x y : Ideal (𝓞 F) → ℂ) :
    idealDivisorRectangle F c Q S T R U V x y ^ 2 ≤
      (S.card : ℝ) * (T.card : ℝ) * UA * UB *
        (∑ u ∈ U,
          (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors u).toFinset.card *
            ((S.filter (fun d => d ∣ u)).card : ℝ) * ‖x u‖ ^ 2) *
        (∑ v ∈ V,
          (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors v).toFinset.card *
            ((T.filter (fun e => e ∣ v)).card : ℝ) * ‖y v‖ ^ 2) := by
  classical
  let supp : Ideal (𝓞 F) → Finset (Ideal (𝓞 F)) :=
    fun u => (UniqueFactorizationMonoid.normalizedFactors u).toFinset
  let P := U.biUnion supp ∪ V.biUnion supp
  have hpU : ∀ u ∈ U, supp u ⊆ P := by
    intro u hu
    exact Finset.subset_union_left.trans' (Finset.subset_biUnion_of_mem supp hu)
  have hpV : ∀ v ∈ V, supp v ⊆ P := by
    intro v hv
    exact Finset.subset_union_right.trans' (Finset.subset_biUnion_of_mem supp hv)
  let s : U → Finset P := fun u => (supp u).subtype (fun p => p ∈ P)
  let t : V → Finset P := fun v => (supp v).subtype (fun p => p ∈ P)
  have hs : ∀ u : U, (s u).card = (supp u).card := by
    intro u
    dsimp [s]
    rw [Finset.card_subtype, Finset.filter_eq_self.mpr (hpU u u.property)]
  have ht : ∀ v : V, (t v).card = (supp v).card := by
    intro v
    dsimp [t]
    rw [Finset.card_subtype, Finset.filter_eq_self.mpr (hpV v v.property)]
  have hdisj : ∀ (u : U) (v : V), Disjoint (s u) (t v) ↔ (u : Ideal (𝓞 F)) ⊔ v = ⊤ := by
    intro u v
    rw [rectangle_support_disjoint (hU u u.property) (hV v v.property)]
    change Disjoint (s u) (t v) ↔ Disjoint (supp u) (supp v)
    simp only [Finset.disjoint_left]
    constructor
    · intro h p hu hv
      exact @h ⟨p, hpU u u.property hu⟩ (Finset.mem_subtype.mpr hu)
        (Finset.mem_subtype.mpr hv)
    · intro h p hu hv
      exact @h p (Finset.mem_subtype.mp hu) (Finset.mem_subtype.mp hv)
  let A : S → R → U → ℂ := fun d a u => if (d : Ideal (𝓞 F)) ∣ u then (Q.χ u) a else 0
  let B : T → R → V → ℂ := fun e a v => if (e : Ideal (𝓞 F)) ∣ v then (Q.χ v) a else 0
  have hAA : ∀ d (z : U → ℂ),
      (∑ a : R, ‖∑ u : U, A d a u * z u‖ ^ 2) ≤ UA * ∑ u : U, ‖z u‖ ^ 2 := by
    intro d z
    let zz : Ideal (𝓞 F) → ℂ := fun u => if hu : u ∈ U then z ⟨u, hu⟩ else 0
    have hz : ∀ u : U, zz u = z u := by intro u; simp [zz, u.property]
    have hh := hA d d.property zz
    rw [← Finset.sum_coe_sort R, ← Finset.sum_coe_sort U] at hh
    simp_rw [← Finset.sum_coe_sort U] at hh
    simpa only [hz, A, ite_mul, mul_ite, zero_mul, mul_zero, mul_comm] using hh
  have hBB : ∀ e (z : V → ℂ),
      (∑ a : R, ‖∑ v : V, B e a v * z v‖ ^ 2) ≤ UB * ∑ v : V, ‖z v‖ ^ 2 := by
    intro e z
    let zz : Ideal (𝓞 F) → ℂ := fun v => if hv : v ∈ V then z ⟨v, hv⟩ else 0
    have hz : ∀ v : V, zz v = z v := by intro v; simp [zz, v.property]
    have hh := hB e e.property zz
    rw [← Finset.sum_coe_sort R, ← Finset.sum_coe_sort V] at hh
    simp_rw [← Finset.sum_coe_sort V] at hh
    simpa only [hz, B, ite_mul, mul_ite, zero_mul, mul_zero, mul_comm] using hh
  have h := DedekindZetaZeroFree.LargeSieve.Vendor.DivisorBlocks.divisor_block_bound s t
    (fun (d : S) (u : U) => (d : Ideal (𝓞 F)) ∣ u)
    (fun (e : T) (v : V) => (e : Ideal (𝓞 F)) ∣ v)
    A B UA UB hUA hUB hAA hBB (fun u => x u) (fun v => y v)
  have hcS : ∀ u : U,
      (Finset.univ.filter (fun d : S => (d : Ideal (𝓞 F)) ∣ u)).card =
      (S.filter (fun d => d ∣ (u : Ideal (𝓞 F)))).card := by
    intro u
    simp only [Finset.card_filter]
    exact Finset.sum_coe_sort _ (fun d => if d ∣ _ then (1 : ℕ) else 0)
  have hcT : ∀ v : V,
      (Finset.univ.filter (fun e : T => (e : Ideal (𝓞 F)) ∣ v)).card =
      (T.filter (fun e => e ∣ (v : Ideal (𝓞 F)))).card := by
    intro v
    simp only [Finset.card_filter]
    exact Finset.sum_coe_sort _ (fun d => if d ∣ _ then (1 : ℕ) else 0)
  simp_rw [hs, ht, hcS, hcT] at h
  have hentry : ∀ (d : S) (e : T) (a : R) (u : U) (v : V),
      (if Disjoint (s u) (t v) then
        (A d a u * (if (d : Ideal (𝓞 F)) ∣ u then x u else 0)) *
          star (B e a v * (if (e : Ideal (𝓞 F)) ∣ v then y v else 0)) else 0) =
      (if (u : Ideal (𝓞 F)) ⊔ v = ⊤ ∧ (d : Ideal (𝓞 F)) ∣ u ∧ (e : Ideal (𝓞 F)) ∣ v then
        x u * (starRingEnd ℂ) (y v) * (Q.χ u) a *
          (starRingEnd ℂ) ((Q.χ v) a) else 0) := by
    intro d e a u v
    simp only [hdisj]
    by_cases huv : (u : Ideal (𝓞 F)) ⊔ v = ⊤ <;>
      by_cases hd : (d : Ideal (𝓞 F)) ∣ u <;>
      by_cases he : (e : Ideal (𝓞 F)) ∣ v <;>
      simp [A, B, huv, hd, he, star_mul, mul_comm, mul_left_comm, mul_assoc]
  simp_rw [hentry] at h
  simp only [Fintype.card_coe] at h
  unfold idealDivisorRectangle
  simp_rw [← Finset.sum_coe_sort V (fun v => _),
    ← Finset.sum_coe_sort U (fun u => _),
    ← Finset.sum_coe_sort R (fun a => _),
    ← Finset.sum_coe_sort T (fun e => _),
    ← Finset.sum_coe_sort S (fun d => _)]
  exact h

end DedekindZetaZeroFree.LargeSieve.Sieve.DivisorSeparation

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.CoprimeForms.WeightedEnergyAndPrimeSupportCost
section






noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.Sieve.GcdTail

open scoped NumberField Classical

def primeSupportCost {F : Type} [Field F] [NumberField F]
    (u : Ideal (𝓞 F)) : ℝ :=
  (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors u).toFinset.card

def maskedRowWeight {F : Type} [Field F] [NumberField F]
    (W : ℝ → ℝ) (q d : Ideal (𝓞 F)) (M : ℝ)
    (rowMask : Ideal (𝓞 F) → ℝ) (a : Ideal (𝓞 F)) : ℝ :=
  if a ⊔ (q * d) = ⊤ then W ((Ideal.absNorm a : ℝ) / M) * rowMask a else 0

def weightedEnergy {F : Type} [Field F] [NumberField F]
    {R : Type*} (rows : Finset R) (cols : Finset (Ideal (𝓞 F)))
    (w : R → ℝ) (A : R → Ideal (𝓞 F) → ℂ)
    (alpha : Ideal (𝓞 F) → ℂ) : ℝ :=
  ∑ r ∈ rows, w r * ‖∑ u ∈ cols, A r u * alpha u‖ ^ 2

def coprimeForm {F : Type} [Field F] [NumberField F]
    {R : Type*} (rows : Finset R) (cols : Finset (Ideal (𝓞 F)))
    (w : R → ℝ) (A : R → Ideal (𝓞 F) → ℂ)
    (alpha : Ideal (𝓞 F) → ℂ) : ℂ :=
  ∑ r ∈ rows, (w r : ℂ) *
    ∑ u ∈ cols, ∑ v ∈ cols,
      if u ⊔ v = ⊤ then (A r u * alpha u) * star (A r v * alpha v) else 0

end DedekindZetaZeroFree.LargeSieve.Sieve.GcdTail

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.CoprimeForms.PrimeSupportEpsilonEnergyBound
section







noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.Sieve.GcdTail

open scoped NumberField Classical

private lemma primeSupportCost_le_divisorCount {F : Type} [Field F] [NumberField F]
    (u : Ideal (𝓞 F)) (hu : u ≠ ⊥) :
    primeSupportCost u ≤ (DedekindZetaZeroFree.LargeSieve.idealDivisorCount u : ℝ) := by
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
  have hcost : primeSupportCost u = (2 : ℝ) ^ S.card := by
    rw [primeSupportCost, hS, ← hm]
  rw [hcost]
  have hpc : ((S.powerset.card : ℕ) : ℝ) = (2 : ℝ) ^ S.card := by
    rw [Finset.card_powerset]
    push_cast
    ring
  rw [← hpc]
  exact_mod_cast hcard

theorem support_cost_energy_bound
    (F : Type) [Field F] [NumberField F] (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (c : Ideal (𝓞 F)) (N X : ℝ), 1 ≤ N → 0 < X → X ≤ N →
      ∀ alpha : Ideal (𝓞 F) → ℂ,
        (∑ u ∈ paperShell F c X, primeSupportCost u * ‖alpha u‖ ^ 2) ≤
          C * Real.rpow N ε * energy F c X alpha := by
  obtain ⟨C₀, hC₀1, hC₀⟩ := DedekindZetaZeroFree.LargeSieve.ideal_divisor_count_le_rpow F ε hε
  refine ⟨C₀ * Real.rpow 2 ε, mul_nonneg (le_trans zero_le_one hC₀1)
    (Real.rpow_nonneg (by norm_num) ε), ?_⟩
  intro c N X hN hX hXN alpha
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hC₀0 : (0 : ℝ) ≤ C₀ := le_trans zero_le_one hC₀1
  have hterm : ∀ u ∈ paperShell F c X,
      primeSupportCost u * ‖alpha u‖ ^ 2 ≤
        (C₀ * Real.rpow 2 ε * Real.rpow N ε) * ‖alpha u‖ ^ 2 := by
    intro u hu
    have hmem := (mem_paperShell F c X u).mp hu
    have hune : u ≠ ⊥ := by
      have := hmem.1.ne_zero
      simpa [Ideal.zero_eq_bot] using this
    have hnormle : (Ideal.absNorm u : ℝ) ≤ 2 * N := by
      have h2 : (Ideal.absNorm u : ℝ) ≤ 2 * X := hmem.2.2.2
      nlinarith [hXN]
    have hrpow : (Ideal.absNorm u : ℝ) ^ ε ≤ (2 * N) ^ ε :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hnormle hε.le
    have hcost : primeSupportCost u ≤ C₀ * Real.rpow 2 ε * Real.rpow N ε := by
      calc primeSupportCost u ≤ (DedekindZetaZeroFree.LargeSieve.idealDivisorCount u : ℝ) :=
            primeSupportCost_le_divisorCount u hune
        _ ≤ C₀ * (Ideal.absNorm u : ℝ) ^ ε := hC₀ u
        _ ≤ C₀ * (2 * N) ^ ε := mul_le_mul_of_nonneg_left hrpow hC₀0
        _ = C₀ * Real.rpow 2 ε * Real.rpow N ε := by
              rw [Real.mul_rpow (by norm_num) hNpos.le, mul_assoc]
              rfl
    exact mul_le_mul_of_nonneg_right hcost (sq_nonneg _)
  calc (∑ u ∈ paperShell F c X, primeSupportCost u * ‖alpha u‖ ^ 2)
      ≤ ∑ u ∈ paperShell F c X,
          (C₀ * Real.rpow 2 ε * Real.rpow N ε) * ‖alpha u‖ ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (C₀ * Real.rpow 2 ε * Real.rpow N ε) * energy F c X alpha := by
        simp only [energy, Finset.mul_sum]

end DedekindZetaZeroFree.LargeSieve.Sieve.GcdTail

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.ReflectedPrimalTail
section







noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.ReflectedTails

def primalSummand (F : Type*) [Field F] [NumberField F]
    (g : ℝ → ℂ) (T : ℝ) (d b : Ideal (𝓞 F)) : ℂ :=
  if b = ⊥ then 0 else g ((Ideal.absNorm d : ℝ) * (Ideal.absNorm b : ℝ) / T)

def primalTail (F : Type*) [Field F] [NumberField F]
    (g : ℝ → ℂ) (T : ℝ) (D : Finset (Ideal (𝓞 F)))
    (a : Ideal (𝓞 F) → ℂ) : ℂ :=
  ∑ d ∈ D, a d * ∑' b : Ideal (𝓞 F), primalSummand F g T d b

end DedekindZetaZeroFree.LargeSieve.ReflectedTails

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.ReflectedSmallDualTail
section







noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.ReflectedTails

def dualSummand (F : Type*) [Field F] [NumberField F]
    (k : ℝ → ℂ) (T : ℝ) (d b : Ideal (𝓞 F)) : ℂ :=
  if b = ⊥ then 0 else k (T * (Ideal.absNorm b : ℝ) / (Ideal.absNorm d : ℝ))

def smallDualTail (F : Type*) [Field F] [NumberField F]
    (k : ℝ → ℂ) (T : ℝ) (D : Finset (Ideal (𝓞 F)))
    (a : Ideal (𝓞 F) → ℂ) : ℂ :=
  ∑ d ∈ D, a d * (T / (Ideal.absNorm d : ℝ) : ℂ) *
    ∑' b : Ideal (𝓞 F), dualSummand F k T d b

end DedekindZetaZeroFree.LargeSieve.ReflectedTails

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.ReflectedCoprimeTruncation
section









noncomputable section
open scoped NumberField Classical ContDiff Topology
open MeasureTheory Filter

namespace DedekindZetaZeroFree.LargeSieve.ReflectedCoprimeTruncation

variable {F : Type} [Field F] [NumberField F]

def mass (W : ℝ → ℂ) : ℂ := ∫ t in Set.Ioi (0 : ℝ), W (t ^ 2)

def rho (m : Ideal (𝓞 F)) : ℂ :=
  ∑ d ∈ idealDivisors m,
    (UniqueFactorizationMonoid.moebius d : ℂ) / (Ideal.absNorm d : ℂ)

def originCoefficient (data : PrincipalHeckeData F) (W : ℝ → ℂ) : ℂ :=
  -(2 : ℂ) ^ (principalComplexPlaces F - 1) * SquareSecondPass.kappa data * mellin W 1

def originalSum (F : Type) [Field F] [NumberField F]
    (W : ℝ → ℂ) (T : ℝ) (m : Ideal (𝓞 F)) : ℂ :=
  ∑' I : Ideal (𝓞 F), if I ≠ ⊥ ∧ I ⊔ m = ⊤ then
    SquareSecondPass.weight (principalDiscriminant F) (principalComplexPlaces F) W
      ((Ideal.absNorm I : ℝ) / T) else 0

def truncatedMainTerm (data : PrincipalHeckeData F) (W : ℝ → ℂ)
    (m : Ideal (𝓞 F)) (T Y Z L : ℝ) : ℂ :=
  SquareSecondPass.kappa data * (T : ℂ) * mass W * rho m -
  SquareSecondPass.kappa data * (T : ℂ) * mass W *
    (∑ d ∈ (idealDivisors m).filter (fun d => Z < (Ideal.absNorm d : ℝ)),
      (UniqueFactorizationMonoid.moebius d : ℂ) / (Ideal.absNorm d : ℂ)) +
  originCoefficient data W *
    (∑ d ∈ (idealDivisors m).filter (fun d => (Ideal.absNorm d : ℝ) ≤ Z),
      (UniqueFactorizationMonoid.moebius d : ℂ)) +
  ∑ d ∈ (idealDivisors m).filter
      (fun d => Y < (Ideal.absNorm d : ℝ) ∧ (Ideal.absNorm d : ℝ) ≤ Z),
    (UniqueFactorizationMonoid.moebius d : ℂ) *
      ((T : ℂ) / (Ideal.absNorm d : ℂ)) *
      ∑ b ∈ (boundedNormIdeals F L).filter (fun b => b ≠ ⊥),
        SquareSecondPass.reflectedTransform (principalDiscriminant F)
          (principalComplexPlaces F) W
          (T * (Ideal.absNorm b : ℝ) / (Ideal.absNorm d : ℝ))

def remainder (F : Type) [Field F] [NumberField F]
    (W : ℝ → ℂ) (m : Ideal (𝓞 F)) (T Y Z L : ℝ) : ℂ :=
  ReflectedTails.primalTail F
    (SquareSecondPass.weight (principalDiscriminant F) (principalComplexPlaces F) W) T
    ((idealDivisors m).filter (fun d => Z < (Ideal.absNorm d : ℝ)))
    (fun d => (UniqueFactorizationMonoid.moebius d : ℂ)) +
  ReflectedTails.smallDualTail F
    (SquareSecondPass.reflectedTransform (principalDiscriminant F)
      (principalComplexPlaces F) W) T
    ((idealDivisors m).filter (fun d => (Ideal.absNorm d : ℝ) ≤ Y))
    (fun d => (UniqueFactorizationMonoid.moebius d : ℂ)) +
  ∑ d ∈ (idealDivisors m).filter
      (fun d => Y < (Ideal.absNorm d : ℝ) ∧ (Ideal.absNorm d : ℝ) ≤ Z),
    (UniqueFactorizationMonoid.moebius d : ℂ) *
      ((T : ℂ) / (Ideal.absNorm d : ℂ)) *
      ∑' b : Ideal (𝓞 F), if b ≠ ⊥ ∧ L < (Ideal.absNorm b : ℝ) then
        SquareSecondPass.reflectedTransform (principalDiscriminant F)
          (principalComplexPlaces F) W
          (T * (Ideal.absNorm b : ℝ) / (Ideal.absNorm d : ℝ)) else 0

theorem mass_eq_half_mellin (W : ℝ → ℂ) (a b : ℝ)
    (hW : ContDiff ℝ ∞ W) (hsupp : Function.support W ⊆ Set.Icc a b)
    (ha : 0 < a) (hab : a < b) :
    IntegrableOn (fun t : ℝ => W (t ^ 2)) (Set.Ioi 0) ∧
      mass W = (1 / 2 : ℂ) * mellin W (1 / 2) := by
  have hc : HasCompactSupport W :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  refine ⟨compact_comp_sq_integrableOn W hW hc, ?_⟩
  have hm : mass W = mellin (fun t : ℝ => W (t ^ (2 : ℝ))) (1 : ℂ) := by
    simp only [mass, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
    rw [sub_self, Complex.cpow_zero, one_smul, Real.rpow_ofNat]
  rw [hm, mellin_comp_rpow W (1 : ℂ) (2 : ℝ)]
  norm_num

theorem kernel_eq_mellinInv (D : ℝ) (r : ℕ) (W : ℝ → ℂ) (a b : ℝ)
    (hD : 0 < D) (hr : 1 ≤ r) (hW : ContDiff ℝ ∞ W)
    (hsupp : Function.support W ⊆ Set.Icc a b) (ha : 0 < a) (hab : a < b)
    (c x : ℝ) (hc : 0 < c) (hx : 0 < x) :
    Complex.VerticalIntegrable (reflectedSquareSpectrum D r W) c ∧
      SquareSecondPass.reflectedTransform D r W x =
        mellinInv c (reflectedSquareSpectrum D r W) x := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hCpos, hC⟩ :=
      reflectedSquareSpectrum_rapid_bound D r W a b c c 2 hD hr hW hsupp ha hab hc (le_refl c)
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I))
        volume := by
      have hdiff : DifferentiableOn ℂ (reflectedSquareSpectrum D r W) {s : ℂ | 0 < s.re} :=
        reflectedSquareSpectrum_differentiableOn D r W a b hD hr hW hsupp ha hab
      have hcont : Continuous
          (fun t : ℝ => reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I)) :=
        hdiff.continuousOn.comp_continuous (by fun_prop) (fun t => by simp [hc])
      exact hcont.aestronglyMeasurable
    have hgi : Integrable (fun t : ℝ => C * (1 + t ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul C
    rw [Complex.VerticalIntegrable]
    refine Integrable.mono' hgi hmeas ?_
    filter_upwards with t
    have h := hC c (Set.left_mem_Icc.mpr (le_refl c)) t
    have h1 : (1 : ℝ) + t ^ 2 ≤ (1 + |t|) ^ 2 := by
      nlinarith [abs_nonneg t, sq_abs t]
    have hpos : 0 < (1 : ℝ) + t ^ 2 := by positivity
    have hpos2 : 0 < (1 + |t|) ^ 2 := by positivity
    have hle : ‖reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C / (1 + |t|) ^ 2 := (le_div_iff₀ hpos2).mpr (by rw [mul_comm]; exact h)
    have hcmp : C / (1 + |t|) ^ 2 ≤ C * (1 + t ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos h1) hCpos.le
    exact hle.trans hcmp
  · have := EulerIter_reflectedSquareTransform_eq_mellinInv D r W a b hD hr hW hsupp ha hab
      0 c x hc hx
    simp only [Vendor.EulerIter_zero] at this
    rw [this]
    have hfun : (fun s : ℂ => (-s) ^ (0 : ℕ) * reflectedSquareSpectrum D r W s) =
        reflectedSquareSpectrum D r W := by
      funext s; simp
    rw [hfun]

theorem absolutely_summable (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) (W : ℝ → ℂ) (a b : ℝ)
    (hW : ContDiff ℝ ∞ W) (hsupp : Function.support W ⊆ Set.Icc a b)
    (ha : 0 < a) (hab : a < b) (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (T : ℝ) (hT : 0 < T) :
    Summable (fun I : Ideal (𝓞 F) => if I ≠ ⊥ ∧ I ⊔ m = ⊤ then
      ‖SquareSecondPass.weight (principalDiscriminant F) (principalComplexPlaces F) W
        ((Ideal.absNorm I : ℝ) / T)‖ else 0) ∧
    ∀ d ∈ idealDivisors m,
      Summable (fun I : Ideal (𝓞 F) =>
        ‖ReflectedTails.primalSummand F
          (SquareSecondPass.weight (principalDiscriminant F) (principalComplexPlaces F) W)
          T d I‖) ∧
      Summable (fun I : Ideal (𝓞 F) =>
        ‖ReflectedTails.dualSummand F
          (SquareSecondPass.reflectedTransform (principalDiscriminant F)
            (principalComplexPlaces F) W) T d I‖) := by
  have hc : HasCompactSupport W :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  have hs (X : ℝ) (hX : 0 < X) :=
    (SquarePoisson.reflected_and_ideal_estimates
      (principalDiscriminant F) (principalComplexPlaces F) W
      (principalDiscriminant_pos F) (principalComplexPlaces_pos F hF) hW hc).2 F X hX
  refine ⟨Summable.of_nonneg_of_le (fun I => by split_ifs <;> positivity) ?_ (hs T hT).1, ?_⟩
  · intro I
    by_cases hI : I = ⊥
    · simp [hI]
    · simp only [if_neg hI]
      split_ifs <;> try simp
      exact le_refl _
  · intro d hd
    have hd0 : 0 < (Ideal.absNorm d : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (fun h =>
        ne_bot_of_mem_idealDivisors hd (Ideal.absNorm_eq_zero_iff.mp h))
    have hscale := hs (T / (Ideal.absNorm d : ℝ)) (div_pos hT hd0)
    constructor
    · convert hscale.1 using 1
      funext I
      simp only [ReflectedTails.primalSummand]
      split_ifs <;> try simp only [norm_zero]
      congr 2
      field_simp
    · convert hscale.2 using 1
      funext I
      simp only [ReflectedTails.dualSummand]
      split_ifs <;> try simp only [norm_zero]
      congr 2
      ring

private lemma dual_split (F : Type) [Field F] [NumberField F]
    (k : ℝ → ℂ) (T L : ℝ) (d : Ideal (𝓞 F))
    (hs : Summable (ReflectedTails.dualSummand F k T d)) :
    (∑' b, ReflectedTails.dualSummand F k T d b) =
      (∑ b ∈ (boundedNormIdeals F L).filter (fun b => b ≠ ⊥),
        k (T * (Ideal.absNorm b : ℝ) / (Ideal.absNorm d : ℝ))) +
      ∑' b, ReflectedTails.dualCutoffSummand F k T L d b := by
  classical
  let s := (boundedNormIdeals F L).filter (fun b => b ≠ ⊥)
  have heq : (fun b => ReflectedTails.dualCutoffSummand F k T L d b) =
      (fun b => if b ∈ s then 0 else ReflectedTails.dualSummand F k T d b) := by
    funext b
    simp only [s, Finset.mem_filter, mem_boundedNormIdeals,
      ReflectedTails.dualCutoffSummand, ReflectedTails.dualSummand]
    by_cases hb : b = ⊥ <;> by_cases hL : (Ideal.absNorm b : ℝ) ≤ L <;>
      simp [hb, hL, not_lt_of_ge, lt_of_not_ge]
  have ht : (∑' b, if b ∈ s then 0 else ReflectedTails.dualSummand F k T d b) =
      ∑' b : {b // b ∉ s}, ReflectedTails.dualSummand F k T d b := by
    convert (tsum_subtype ({b | b ∉ s} : Set (Ideal (𝓞 F)))
      (ReflectedTails.dualSummand F k T d)).symm using 1 <;>
      try simp only [Set.indicator, Set.mem_setOf_eq, ite_not]
  rw [heq, ht, ← hs.sum_add_tsum_subtype_compl s]
  congr 1
  exact Finset.sum_congr rfl (fun b hb => by
    simp [ReflectedTails.dualSummand, (Finset.mem_filter.mp hb).2])

private lemma sum_cut {α : Type*} (s : Finset α) (n : α → ℝ) (Z : ℝ)
    (f : α → ℂ) :
    ∑ d ∈ s, f d = (∑ d ∈ s.filter (fun d => n d ≤ Z), f d) +
      ∑ d ∈ s.filter (fun d => Z < n d), f d := by
  simpa only [not_le] using (Finset.sum_filter_add_sum_filter_not s (fun d => n d ≤ Z) f).symm

private lemma sum_band {α : Type*} (s : Finset α) (n : α → ℝ) (Y Z : ℝ)
    (hYZ : Y ≤ Z) (f : α → ℂ) :
    (∑ d ∈ s.filter (fun d => n d ≤ Z), f d) =
      (∑ d ∈ s.filter (fun d => n d ≤ Y), f d) +
      ∑ d ∈ s.filter (fun d => Y < n d ∧ n d ≤ Z), f d := by
  have h := sum_cut (s.filter (fun d => n d ≤ Z)) n Y f
  have h₁ : (s.filter (fun d => n d ≤ Z)).filter (fun d => n d ≤ Y) =
      s.filter (fun d => n d ≤ Y) := by
    ext d; simp only [Finset.mem_filter]; constructor
    · tauto
    · intro hd; exact ⟨⟨hd.1, hd.2.trans hYZ⟩, hd.2⟩
  have h₂ : (s.filter (fun d => n d ≤ Z)).filter (fun d => Y < n d) =
      s.filter (fun d => Y < n d ∧ n d ≤ Z) := by
    ext d; simp only [Finset.mem_filter]; tauto
  rwa [h₁, h₂] at h

lemma originalSum_eq_truncatedMainTerm_add_remainder
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (W : ℝ → ℂ) (a b : ℝ) (hW : ContDiff ℝ ∞ W)
    (hsupp : Function.support W ⊆ Set.Icc a b) (ha : 0 < a) (hab : a < b)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (T Y Z L : ℝ) (hT : 0 < T) (hYZ : Y ≤ Z) :
    originalSum F W T m =
      truncatedMainTerm (principalHeckeData F hF) W m T Y Z L +
      remainder F W m T Y Z L := by
  let data := principalHeckeData F hF
  let g := SquareSecondPass.weight (principalDiscriminant F) (principalComplexPlaces F) W
  let k := SquareSecondPass.reflectedTransform (principalDiscriminant F) (principalComplexPlaces F) W
  let mu := fun d : Ideal (𝓞 F) => (UniqueFactorizationMonoid.moebius d : ℂ)
  let q := fun d : Ideal (𝓞 F) => mu d / (Ideal.absNorm d : ℂ)
  let du := fun d : Ideal (𝓞 F) => mu d * ((T : ℂ) / (Ideal.absNorm d : ℂ)) *
    ∑' I, ReflectedTails.dualSummand F k T d I
  let A := SquareSecondPass.kappa data * (T : ℂ) * mass W
  let R := originCoefficient data W
  have hc : HasCompactSupport W := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  have hmass := (mass_eq_half_mellin W a b hW hsupp ha hab).2
  have hfull : originalSum F W T m =
      A * (∑ d ∈ idealDivisors m, q d) + R * (∑ d ∈ idealDivisors m, mu d) +
      ∑ d ∈ idealDivisors m, du d := by
    have h := SquareSecondPass.coprime_poisson F hF W hW hc T hT m hm
    dsimp [originalSum, A, R, q, mu, du, data, k, ReflectedTails.dualSummand,
      originCoefficient, SquareSecondPass.coprimeOrigin]
    rw [hmass]
    dsimp only [SquareSecondPass.coprimeOrigin] at h
    convert h using 1 <;> ring
  have hlarge : ReflectedTails.primalTail F g T
      ((idealDivisors m).filter (fun d => Z < (Ideal.absNorm d : ℝ))) mu =
      A * (∑ d ∈ (idealDivisors m).filter (fun d => Z < (Ideal.absNorm d : ℝ)), q d) +
      R * (∑ d ∈ (idealDivisors m).filter (fun d => Z < (Ideal.absNorm d : ℝ)), mu d) +
      ∑ d ∈ (idealDivisors m).filter (fun d => Z < (Ideal.absNorm d : ℝ)), du d := by
    simp only [ReflectedTails.primalTail, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 : 0 < (Ideal.absNorm d : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (fun h =>
        ne_bot_of_mem_idealDivisors (Finset.mem_filter.mp hd).1 (Ideal.absNorm_eq_zero_iff.mp h))
    have hp := SquareSecondPass.principal_poisson F hF W hW hc
      (T / (Ideal.absNorm d : ℝ)) (div_pos hT hd0)
    have heq : (∑' I, ReflectedTails.primalSummand F g T d I) =
      ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else g ((Ideal.absNorm I : ℝ) / (T / (Ideal.absNorm d : ℝ))) := by
      apply tsum_congr; intro I; simp only [ReflectedTails.primalSummand]
      split_ifs <;> try rfl
      congr 1; field_simp
    rw [heq]
    change mu d * _ = _
    rw [show (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else g ((Ideal.absNorm I : ℝ) / (T / (Ideal.absNorm d : ℝ)))) = _ from hp]
    dsimp [A, q, R, du, data, k, ReflectedTails.dualSummand, originCoefficient]
    rw [hmass]
    simp only [Complex.ofReal_div, Complex.ofReal_natCast]
    have heqdual : (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
        SquareSecondPass.reflectedTransform (principalDiscriminant F) (principalComplexPlaces F) W
          (T / (Ideal.absNorm d : ℝ) * (Ideal.absNorm I : ℝ))) =
        ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else
        SquareSecondPass.reflectedTransform (principalDiscriminant F) (principalComplexPlaces F) W
          (T * (Ideal.absNorm I : ℝ) / (Ideal.absNorm d : ℝ)) := by
      apply tsum_congr; intro I; congr 1; congr 1; ring
    rw [heqdual]; ring
  have hdusplit : (∑ d ∈ (idealDivisors m).filter
      (fun d => Y < (Ideal.absNorm d : ℝ) ∧ (Ideal.absNorm d : ℝ) ≤ Z), du d) =
      (∑ d ∈ (idealDivisors m).filter
        (fun d => Y < (Ideal.absNorm d : ℝ) ∧ (Ideal.absNorm d : ℝ) ≤ Z),
        mu d * ((T : ℂ) / (Ideal.absNorm d : ℂ)) *
          ∑ b ∈ (boundedNormIdeals F L).filter (fun b => b ≠ ⊥),
            k (T * (Ideal.absNorm b : ℝ) / (Ideal.absNorm d : ℝ))) +
      ReflectedTails.dualCutoffTail F k T L
        ((idealDivisors m).filter (fun d => Y < (Ideal.absNorm d : ℝ) ∧ (Ideal.absNorm d : ℝ) ≤ Z)) mu := by
    simp only [ReflectedTails.dualCutoffTail, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro d hd
    have hs := ((absolutely_summable F hF W a b hW hsupp ha hab m hm T hT).2
      d (Finset.mem_filter.mp hd).1).2.of_norm
    dsimp [du]
    rw [dual_split F k T L d hs]
    ring
  have hq := sum_cut (idealDivisors m) (fun d => (Ideal.absNorm d : ℝ)) Z q
  have hmu := sum_cut (idealDivisors m) (fun d => (Ideal.absNorm d : ℝ)) Z mu
  have hdu := sum_cut (idealDivisors m) (fun d => (Ideal.absNorm d : ℝ)) Z du
  have hband := sum_band (idealDivisors m) (fun d => (Ideal.absNorm d : ℝ)) Y Z hYZ du
  rw [hfull, hmu, hdu, hband, hdusplit]
  change _ = A * (∑ d ∈ idealDivisors m, q d) - A * _ + R * _ + _ +
    (ReflectedTails.primalTail F g T _ mu + ReflectedTails.smallDualTail F k T _ mu + _)
  rw [hlarge]
  simp only [ReflectedTails.smallDualTail, Complex.ofReal_div, Complex.ofReal_natCast]
  dsimp only [ReflectedTails.dualCutoffTail, ReflectedTails.dualCutoffSummand, du, q, mu, k]
  simp only [Complex.ofReal_natCast]
  ring

end DedekindZetaZeroFree.LargeSieve.ReflectedCoprimeTruncation

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.DoubleReflectionBounds
section









noncomputable section
open scoped NumberField Classical ContDiff Topology
open MeasureTheory Filter

namespace DedekindZetaZeroFree.LargeSieve

theorem bilinear_middle_double_reflection_bounds
    (D : ℝ) (r : ℕ) (W : ℝ → ℂ) (a b : ℝ)
    (hD : 0 < D) (hr : 1 ≤ r) (hW : ContDiff ℝ ∞ W)
    (hsupp : Function.support W ⊆ Set.Icc a b) (ha : 0 < a) (hab : a < b) :
    (∀ (u v : ℝ) (n : ℕ), 0 < u → u ≤ v →
      ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc u v, ∀ t : ℝ,
        (1 + |t|) ^ n *
          ‖reflectedSquareSpectrum D r W ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C) ∧
    (∀ c x : ℝ, 0 < c → 0 < x →
      Integrable (fun t : ℝ =>
        reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) ∧
      SquareSecondPass.reflectedTransform D r W x =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ,
          reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I) *
            (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) ∧
    ContDiffOn ℝ ∞ (SquareSecondPass.reflectedTransform D r W) (Set.Ioi 0) ∧
    (∀ (j : ℕ) (c : ℝ), 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      ‖Vendor.EulerIter j (SquareSecondPass.reflectedTransform D r W) x‖ ≤
        C * Real.rpow x (-c)) ∧
    (∀ z : ℂ, 0 < z.re →
      MellinConvergent (SquareSecondPass.reflectedTransform D r W) z ∧
      mellin (SquareSecondPass.reflectedTransform D r W) z =
        reflectedSquareSpectrum D r W z) := by
  refine ⟨fun u v n hu huv =>
      reflectedSquareSpectrum_rapid_bound D r W a b u v n hD hr hW hsupp ha hab hu huv, ?_,
    reflectedSquareTransform_contDiffOn D r W a b hD hr hW hsupp ha hab, ?_, ?_⟩
  · intro c x hc hx
    have hK := ReflectedCoprimeTruncation.kernel_eq_mellinInv D r W a b hD hr hW hsupp ha hab
      c x hc hx
    have hvi : Complex.VerticalIntegrable (reflectedSquareSpectrum D r W) c := hK.1
    have htr : SquareSecondPass.reflectedTransform D r W x =
        mellinInv c (reflectedSquareSpectrum D r W) x := hK.2
    have hcont : Continuous (fun t : ℝ => (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) :=
      (by fun_prop : Continuous (fun t : ℝ => -((c : ℂ) + (t : ℂ) * Complex.I))).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    have hint : Integrable (fun t : ℝ =>
        reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) := by
      refine Integrable.mono'
        (g := fun t : ℝ => x ^ (-c) *
          ‖reflectedSquareSpectrum D r W ((c : ℂ) + (t : ℂ) * Complex.I)‖)
        (hvi.norm.const_mul _) (hvi.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
      filter_upwards with t
      have hre : (-((c : ℂ) + (t : ℂ) * Complex.I)).re = -c := by
        simp [Complex.add_re, Complex.mul_re]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]
      exact le_of_eq (mul_comm _ _)
    refine ⟨hint, ?_⟩
    rw [htr, Vendor.mellinInv_eq_verticalIntegral c (reflectedSquareSpectrum D r W) hx,
      Vendor.verticalIntegral]
    rw [show (1 / (2 * Real.pi) : ℂ) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ by push_cast; ring]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    ring
  · intro j c hc
    obtain ⟨C, hC, h1, h2⟩ :=
      reflectedSquareTransform_euler_two_ended_bound D r W a b hD hr hW hsupp ha hab j
        (Nat.ceil c + 1) c hc
    refine ⟨C, hC, fun x hx => ?_⟩
    rcases le_total x 1 with hx1 | hx1
    · exact h1 x hx hx1
    · refine (h2 x hx1).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      have : c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
      push_cast
      linarith
  · intro z hz
    have hf_loc : LocallyIntegrableOn (SquareSecondPass.reflectedTransform D r W) (Set.Ioi 0) :=
      (reflectedSquareTransform_contDiffOn D r W a b hD hr hW hsupp ha hab).continuousOn.locallyIntegrableOn
        measurableSet_Ioi
    obtain ⟨C, _hC, hbot, htop⟩ :=
      reflectedSquareTransform_euler_two_ended_bound D r W a b hD hr hW hsupp ha hab
        0 (Nat.ceil z.re + 1) (z.re / 2) (by linarith)
    simp only [Vendor.EulerIter_zero] at hbot htop
    have hf : MellinConvergent (SquareSecondPass.reflectedTransform D r W) z := by
      refine mellinConvergent_of_isBigO_rpow (a := (Nat.ceil z.re + 1 : ℝ)) (b := z.re / 2)
        hf_loc ?_ ?_ ?_ ?_
      · refine Asymptotics.IsBigO.of_bound C ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) _)]
        simpa using htop x hx1
      · have h1 := Nat.le_ceil z.re
        have h2 : z.re < (Nat.ceil z.re : ℝ) + 1 := by linarith
        simpa using h2
      · refine Asymptotics.IsBigO.of_bound C ?_
        filter_upwards [self_mem_nhdsWithin,
          (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
          with x hx hx1
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
        exact hbot x hx hx1.le
      · linarith
    refine ⟨hf, ?_⟩
    apply Vendor.mellin_eq_of_eq_mellinInv (SquareSecondPass.reflectedTransform D r W)
      (reflectedSquareSpectrum D r W) z.re z rfl hf
    · exact (reflectedSquareSpectrum_differentiableOn D r W a b hD hr hW hsupp ha hab).continuousOn.comp_continuous
        (by fun_prop) (fun t => by simpa using hz)
    · exact (ReflectedCoprimeTruncation.kernel_eq_mellinInv D r W a b hD hr hW hsupp ha hab
        z.re 1 hz (by norm_num)).1
    · intro x hx
      exact (ReflectedCoprimeTruncation.kernel_eq_mellinInv D r W a b hD hr hW hsupp ha hab
        z.re x hz hx).2

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.LogarithmicKernelSeparation
section








section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped ContDiff

namespace DedekindZetaZeroFree.LargeSieve.KernelSeparation

def logLocalized (χ ψ : ℝ → ℂ) (K : ℝ → ℂ) (scale : ℝ) (p : ℝ × ℝ) : ℂ :=
  χ p.1 * ψ p.2 * K (scale * Real.exp ((p.1 + p.2) / 2))

theorem logLocalized_smooth_support (R : ℝ) (χ ψ K : ℝ → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    (hsχ : Function.support χ ⊆ Set.Icc (-R) R)
    (hsψ : Function.support ψ ⊆ Set.Icc (-R) R)
    (hK : ContDiffOn ℝ ∞ K (Set.Ioi 0))
    (scale : ℝ) (hscale : 0 < scale) :
    ContDiff ℝ ∞ (logLocalized χ ψ K scale) ∧
    Function.support (logLocalized χ ψ K scale) ⊆
      Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
  have harg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => scale * Real.exp ((p.1 + p.2) / 2)) := by
    fun_prop
  have hKcomp : ContDiff ℝ ∞
      (fun p : ℝ × ℝ => K (scale * Real.exp ((p.1 + p.2) / 2))) :=
    hK.comp_contDiff harg (fun p => mul_pos hscale (Real.exp_pos _))
  have hχ1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => χ p.1) := hχ.comp contDiff_fst
  have hψ2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ψ p.2) := hψ.comp contDiff_snd
  constructor
  · change ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
        χ p.1 * ψ p.2 * K (scale * Real.exp ((p.1 + p.2) / 2)))
    exact hχ1.mul hψ2 |>.mul hKcomp
  · intro p hp
    have hχne : χ p.1 ≠ 0 := by
      intro h
      exact hp (by simp [logLocalized, h])
    have hψne : ψ p.2 ≠ 0 := by
      intro h
      exact hp (by simp [logLocalized, h])
    exact ⟨hsχ (Function.mem_support.mpr hχne), hsψ (Function.mem_support.mpr hψne)⟩

end DedekindZetaZeroFree.LargeSieve.KernelSeparation

end

end

section

noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.KernelSeparation

theorem boxJet_le_nine_mul (R : ℝ) (hR : 0 ≤ R) (H : ℝ × ℝ → ℂ)
    (L : ℝ) (hL : 0 ≤ L)
    (hbound : ∀ i ≤ 2, ∀ j ≤ 2, ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R,
      ‖DedekindZetaZeroFree.LargeSieve.Vendor.BoxFourier.mixedDeriv i j H x y‖ ≤ L) :
    DedekindZetaZeroFree.LargeSieve.Vendor.BoxFourier.boxJet R H ≤ 9 * L := by
  have hterm : ∀ i ∈ Finset.range 3, ∀ j ∈ Finset.range 3,
      sSup {v : ℝ | ∃ x ∈ Set.Icc (-R) R, ∃ y ∈ Set.Icc (-R) R,
        v = ‖DedekindZetaZeroFree.LargeSieve.Vendor.BoxFourier.mixedDeriv i j H x y‖} ≤ L := by
    intro i hi j hj
    refine csSup_le ?_ ?_
    · exact ⟨‖DedekindZetaZeroFree.LargeSieve.Vendor.BoxFourier.mixedDeriv i j H 0 0‖,
        0, Set.mem_Icc.mpr ⟨by linarith, hR⟩, 0, Set.mem_Icc.mpr ⟨by linarith, hR⟩, rfl⟩
    rintro v ⟨x, hx, y, hy, rfl⟩
    exact hbound i (by have := Finset.mem_range.mp hi; omega)
      j (by have := Finset.mem_range.mp hj; omega) x hx y hy
  rw [DedekindZetaZeroFree.LargeSieve.Vendor.BoxFourier.boxJet]
  calc ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
        sSup {v : ℝ | ∃ x ∈ Set.Icc (-R) R, ∃ y ∈ Set.Icc (-R) R,
          v = ‖DedekindZetaZeroFree.LargeSieve.Vendor.BoxFourier.mixedDeriv i j H x y‖}
      ≤ ∑ _i ∈ Finset.range 3, ∑ _j ∈ Finset.range 3, L := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        exact hterm i hi j hj
    _ = 9 * L := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

end DedekindZetaZeroFree.LargeSieve.KernelSeparation

end

end

section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped ContDiff

namespace DedekindZetaZeroFree.LargeSieve.KernelSeparation

private lemma partial_smooth (H : ℝ × ℝ → ℂ) (hH : ContDiff ℝ ∞ H) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv n (fun t => H (p.1,t)) p.2) := by
  induction n with
  | zero => simpa using hH
  | succ n ih =>
    have hh : ContDiff ℝ ∞ (Function.uncurry (fun (p : ℝ × ℝ) (t : ℝ) =>
        iteratedDeriv n (fun u => H (p.1,u)) t)) := by
      exact ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
    have hd := hh.fderiv_apply (g := fun p : ℝ × ℝ => p.2)
      (k := fun _ => (1 : ℝ)) contDiff_snd contDiff_const (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
    simpa only [iteratedDeriv_succ, deriv] using hd

private lemma mixed_smooth (H : ℝ × ℝ → ℂ) (hH : ContDiff ℝ ∞ H) (i j : ℕ) :
    Continuous (fun p : ℝ × ℝ => DedekindZetaZeroFree.LargeSieve.Vendor.LogLocalizedJets.mixed i j H p.1 p.2) := by
  have hj := partial_smooth H hH j
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv j (fun t => H (p.2,t)) p.1) :=
    hj.comp (contDiff_snd.prodMk contDiff_fst)
  have hi := partial_smooth _ hs i
  exact (hi.comp (contDiff_snd.prodMk contDiff_fst)).continuous

theorem logLocalized_mixed_derivative_bound
    (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (χ ψ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (K : ℝ → ℂ) (B : ℝ),
      ContDiffOn ℝ ∞ K (Set.Ioi 0) → 0 ≤ B →
      (∀ j ≤ 4, ∀ x : ℝ, 0 < x →
        ‖DedekindZetaZeroFree.LargeSieve.Vendor.EulerIter j K x‖ ≤ B * Real.rpow x (-c)) →
      ∀ scale : ℝ, 0 < scale →
      ∀ i ≤ 2, ∀ j ≤ 2, ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R,
        ‖DedekindZetaZeroFree.LargeSieve.Vendor.BoxFourier.mixedDeriv i j (logLocalized χ ψ K scale) x y‖ ≤
          A * B * Real.rpow scale (-c) := by
  obtain ⟨A, hA, hbound⟩ := DedekindZetaZeroFree.LargeSieve.Vendor.LogLocalizedJets.uniform_jet_bound R c hR hc χ ψ hχ hψ
  refine ⟨A, hA, ?_⟩
  intro K B hK hB hEuler scale hs i hi j hj x hx y hy
  let H := DedekindZetaZeroFree.LargeSieve.Vendor.LogLocalizedJets.localized χ ψ K scale
  have hH : ContDiff ℝ ∞ H := by
    have hk : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
        K (scale * Real.exp ((p.1 + p.2) / 2))) := by
      apply hK.comp_contDiff
      · fun_prop
      · intro p; exact mul_pos hs (Real.exp_pos _)
    exact (hχ.comp contDiff_fst).mul (hψ.comp contDiff_snd) |>.mul hk
  let T := fun a b : ℕ => {z : ℝ | ∃ u ∈ Set.Icc (-R) R,
      ∃ v ∈ Set.Icc (-R) R, z = ‖DedekindZetaZeroFree.LargeSieve.Vendor.LogLocalizedJets.mixed a b H u v‖}
  have hbdd : BddAbove (T i j) := by
    have hbox : IsCompact (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) :=
      isCompact_Icc.prod isCompact_Icc
    have hcpt := hbox.image (mixed_smooth H hH i j).norm
    have heq : T i j = (fun p : ℝ × ℝ =>
        ‖DedekindZetaZeroFree.LargeSieve.Vendor.LogLocalizedJets.mixed i j H p.1 p.2‖) ''
        (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) := by
      ext z
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        exact ⟨(u,v), ⟨hu,hv⟩, rfl⟩
      · rintro ⟨⟨u,v⟩, ⟨hu,hv⟩, rfl⟩
        exact ⟨u,hu,v,hv,rfl⟩
    rw [heq]
    exact hcpt.bddAbove
  have hnonneg : ∀ a b, 0 ≤ sSup (T a b) := by
    intro a b
    apply Real.sSup_nonneg
    rintro z ⟨u,hu,v,hv,rfl⟩
    exact norm_nonneg _
  have hp : ‖DedekindZetaZeroFree.LargeSieve.Vendor.LogLocalizedJets.mixed i j H x y‖ ≤
      DedekindZetaZeroFree.LargeSieve.Vendor.LogLocalizedJets.jet R H := by
    calc
      _ ≤ sSup (T i j) := le_csSup hbdd ⟨x,hx,y,hy,rfl⟩
      _ ≤ ∑ b ∈ Finset.range 3, sSup (T i b) :=
        Finset.single_le_sum (fun b _ => hnonneg i b) (Finset.mem_range.mpr (by omega))
      _ ≤ ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3, sSup (T a b) :=
        Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => hnonneg a b))
          (Finset.mem_range.mpr (by omega))
      _ = _ := rfl
  exact hp.trans (hbound K B hK hB hEuler scale hs)

end DedekindZetaZeroFree.LargeSieve.KernelSeparation

end

end

section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped Classical ContDiff NumberField
open MeasureTheory
open scoped FourierTransform SchwartzMap

namespace DedekindZetaZeroFree.LargeSieve.Vendor.KernelSeparation

def phase (t x : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (x : ℂ))

def coefficient (H : ℝ × ℝ → ℂ) (t s : ℝ) : ℂ :=
  ∫ x : ℝ, ∫ y : ℝ, H (x, y) * phase (-t) x * phase (-s) y

def fourierL1 (H : ℝ × ℝ → ℂ) : ℝ :=
  ∫ t : ℝ, ∫ s : ℝ, ‖coefficient H t s‖

def mixedDeriv (i j : ℕ) (H : ℝ × ℝ → ℂ) (x y : ℝ) : ℂ :=
  iteratedDeriv i (fun u : ℝ => iteratedDeriv j (fun v : ℝ => H (u, v)) y) x

def boxJet (R : ℝ) (H : ℝ × ℝ → ℂ) : ℝ :=
  ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
    sSup {v : ℝ | ∃ x ∈ Set.Icc (-R) R, ∃ y ∈ Set.Icc (-R) R,
      v = ‖mixedDeriv i j H x y‖}

 abbrev P := WithLp 2 (ℝ × ℝ)
 def f (H : ℝ × ℝ → ℂ) : P → ℂ := fun p => H p.ofLp
 def sm (H : ℝ × ℝ → ℂ) (hH : ContDiff ℝ ∞ H)
    (hc : HasCompactSupport H) : 𝓢(P, ℂ) :=
  (hc.comp_homeomorph (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph).toSchwartzMap
    (hH.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff)
private lemma ff (H : ℝ × ℝ → ℂ) (hH : ContDiff ℝ ∞ H)
    (hc : HasCompactSupport H) : Integrable (𝓕 (f H)) := by
  exact ((𝓕 (sm H hH hc) : 𝓢(P,ℂ))).integrable
private lemma np (t x : ℝ) : ‖phase t x‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp
private lemma kernel (p q : P) :
    Complex.exp (↑(-2 * Real.pi * inner ℝ p q) * Complex.I) =
      phase (-q.ofLp.1) p.ofLp.1 * phase (-q.ofLp.2) p.ofLp.2 := by
  simp only [phase, ← Complex.exp_add]
  congr 1
  simp only [WithLp.prod_inner_apply, Real.inner_apply]
  push_cast
  ring
private lemma coef (H : ℝ × ℝ → ℂ) (hH : ContDiff ℝ ∞ H)
    (hc : HasCompactSupport H) (t s : ℝ) :
    coefficient H t s = 𝓕 (f H) ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (t,s)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  have he : MeasurePreserving (e : P → ℝ × ℝ) volume (volume.prod volume) :=
    WithLp.volume_preserving_ofLp ℝ ℝ
  have hi : Integrable (fun p : ℝ × ℝ => H p * phase (-t) p.1 * phase (-s) p.2)
      (volume.prod volume) := by
    refine Integrable.mono' (hH.continuous.integrable_of_hasCompactSupport hc).norm ?_ ?_
    · apply Continuous.aestronglyMeasurable
      dsimp [phase]
      fun_prop
    · filter_upwards with p
      simp only [norm_mul, np, mul_one, le_refl]
  rw [Real.fourier_eq']
  simp_rw [kernel]
  simp only [smul_eq_mul]
  change coefficient H t s = ∫ p : P, (phase (-t) p.ofLp.1 * phase (-s) p.ofLp.2) * H p.ofLp
  rw [show (∫ p : P, (phase (-t) p.ofLp.1 * phase (-s) p.ofLp.2) * H p.ofLp) =
      ∫ p : P, (fun q : ℝ × ℝ => H q * phase (-t) q.1 * phase (-s) q.2) (e p) by
    apply integral_congr_ae
    filter_upwards with p
    change phase (-t) p.ofLp.1 * phase (-s) p.ofLp.2 * H p.ofLp =
      H p.ofLp * phase (-t) p.ofLp.1 * phase (-s) p.ofLp.2
    ring]
  rw [he.integral_comp e.toHomeomorph.measurableEmbedding (fun q => H q * phase (-t) q.1 * phase (-s) q.2), integral_prod _ hi]
  rfl
private lemma ikernel (p q : P) :
    Complex.exp (↑(2 * Real.pi * inner ℝ p q) * Complex.I) =
      phase q.ofLp.1 p.ofLp.1 * phase q.ofLp.2 p.ofLp.2 := by
  simp only [phase, ← Complex.exp_add]
  congr 1
  simp only [WithLp.prod_inner_apply, Real.inner_apply]
  push_cast
  ring

theorem compact_smooth_fourier
    (H : ℝ × ℝ → ℂ) (hH : ContDiff ℝ ∞ H) (hcomp : HasCompactSupport H) :
    Integrable (fun p : ℝ × ℝ => coefficient H p.1 p.2) (volume.prod volume) ∧
    Integrable (fun t : ℝ => ∫ s : ℝ, ‖coefficient H t s‖) ∧
    0 ≤ fourierL1 H ∧
    (∀ x y : ℝ,
      Integrable (fun p : ℝ × ℝ => coefficient H p.1 p.2 * phase p.1 x * phase p.2 y)
        (volume.prod volume) ∧
      H (x, y) = ∫ t : ℝ, ∫ s : ℝ, coefficient H t s * phase t x * phase s y) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  have he : MeasurePreserving (e : P → ℝ × ℝ) volume (volume.prod volume) :=
    WithLp.volume_preserving_ofLp ℝ ℝ
  have eap (p : P) : e p = p.ofLp := rfl
  have esp (q : ℝ × ℝ) : (e.symm q).ofLp = q := e.apply_symm_apply q
  have eps (p : P) : e.symm p.ofLp = p := e.symm_apply_apply p
  have hint : Integrable (fun p : ℝ × ℝ => coefficient H p.1 p.2)
      (volume.prod volume) := by
    apply (he.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mp
    convert ff H hH hcomp using 1
    ext p
    change coefficient H (e p).1 (e p).2 = 𝓕 (f H) p
    rw [eap]
    have hz := coef H hH hcomp p.ofLp.1 p.ofLp.2
    change coefficient H p.ofLp.1 p.ofLp.2 = 𝓕 (f H) (e.symm p.ofLp) at hz
    simpa only [eps] using hz
  refine ⟨hint, hint.integral_norm_prod_left, ?_, fun x y => ?_⟩
  · exact integral_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _))
  have hbound : Integrable
      (fun p : ℝ × ℝ => coefficient H p.1 p.2 * phase p.1 x * phase p.2 y)
      (volume.prod volume) := by
    refine Integrable.mono' hint.norm ?_ ?_
    · apply Continuous.aestronglyMeasurable
      have hh : Continuous (fun p : ℝ × ℝ => coefficient H p.1 p.2) := by
        have heq : (fun p : ℝ × ℝ => coefficient H p.1 p.2) = (𝓕 (sm H hH hcomp) : 𝓢(P,ℂ)) ∘ e.symm := by
          funext p
          exact coef H hH hcomp p.1 p.2
        rw [heq]
        exact (𝓕 (sm H hH hcomp) : 𝓢(P,ℂ)).continuous.comp e.symm.continuous
      dsimp [phase]
      fun_prop
    · filter_upwards with p
      simp only [norm_mul, np, mul_one, le_refl]
  refine ⟨hbound, ?_⟩
  have hinv : 𝓕⁻ (𝓕 (f H)) = f H :=
    (sm H hH hcomp).continuous.fourierInv_fourier_eq (sm H hH hcomp).integrable (ff H hH hcomp)
  have hfwd : Integrable (fun p : ℝ × ℝ =>
      coefficient H p.1 p.2 * phase p.1 x * phase p.2 y) (volume.prod volume) := hbound
  rw [← integral_prod _ hfwd]
  have htw : (fun p : ℝ × ℝ => coefficient H p.1 p.2 * phase p.1 x * phase p.2 y) ∘ e =
      fun p : P => (𝓕 (f H)) p * Complex.exp (↑(2 * Real.pi * inner ℝ p (e.symm (x,y))) * Complex.I) := by
    funext p
    simp only [Function.comp_apply]
    have hp : 𝓕 (f H) p = coefficient H p.ofLp.1 p.ofLp.2 := by
      have hz := (coef H hH hcomp p.ofLp.1 p.ofLp.2).symm
      change 𝓕 (f H) (e.symm p.ofLp) = coefficient H p.ofLp.1 p.ofLp.2 at hz
      simpa only [eps] using hz
    rw [hp, ikernel]
    rw [eap, esp]
    have hp1 : phase p.ofLp.1 x = phase x p.ofLp.1 := by unfold phase; congr 1; ring
    have hp2 : phase p.ofLp.2 y = phase y p.ofLp.2 := by unfold phase; congr 1; ring
    rw [hp1, hp2, mul_assoc]
  rw [← he.integral_comp e.toHomeomorph.measurableEmbedding _]
  change H (x,y) = ∫ p : P, ((fun p : ℝ × ℝ => coefficient H p.1 p.2 * phase p.1 x * phase p.2 y) ∘ e) p
  rw [htw]
  have hz := congrFun hinv (e.symm (x,y))
  rw [Real.fourierInv_eq'] at hz
  convert hz.symm using 1
  · change H (x,y) = H (e.symm (x,y)).ofLp
    rw [esp]
  · congr 1
    ext p
    simp only [smul_eq_mul, mul_comm]

theorem fourierL1_le_boxJet (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ × ℝ → ℂ,
      ContDiff ℝ ∞ H →
      Function.support H ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R →
      fourierL1 H ≤ C * boxJet R H := by
  obtain ⟨C, hC, hbound⟩ := DedekindZetaZeroFree.LargeSieve.Vendor.BoxFourier.coefficient_box_bound R hR
  refine ⟨C * Real.pi ^ 2, mul_pos hC (sq_pos_of_pos Real.pi_pos), ?_⟩
  intro H hH hsupp
  have hpoint (t s : ℝ) : ‖coefficient H t s‖ ≤
      (C * boxJet R H * (1 + t ^ 2)⁻¹) * (1 + s ^ 2)⁻¹ := by
    have hp : 0 < (1 + t ^ 2) * (1 + s ^ 2) := by positivity
    have h := hbound H hH hsupp t s
    change (1 + t ^ 2) * (1 + s ^ 2) * ‖coefficient H t s‖ ≤ C * boxJet R H at h
    have hd : ‖coefficient H t s‖ ≤ C * boxJet R H / ((1 + t ^ 2) * (1 + s ^ 2)) :=
      (le_div_iff₀ hp).mpr (by nlinarith [h])
    simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm] using hd
  have hinner (t : ℝ) : (∫ s : ℝ, ‖coefficient H t s‖) ≤
      C * boxJet R H * (1 + t ^ 2)⁻¹ * Real.pi := by
    calc
      _ ≤ ∫ s : ℝ, (C * boxJet R H * (1 + t ^ 2)⁻¹) * (1 + s ^ 2)⁻¹ := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun s => norm_nonneg _))
          (integrable_inv_one_add_sq.const_mul _) (Filter.Eventually.of_forall (hpoint t))
      _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
  calc
    fourierL1 H ≤ ∫ t : ℝ, C * boxJet R H * (1 + t ^ 2)⁻¹ * Real.pi := by
      apply integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun t => integral_nonneg (fun s => norm_nonneg _)))
        ((integrable_inv_one_add_sq.const_mul _).mul_const _)
        (Filter.Eventually.of_forall hinner)
    _ = (C * Real.pi ^ 2) * boxJet R H := by
      rw [integral_mul_const, integral_const_mul, integral_univ_inv_one_add_sq]
      ring

def logLocalized (χ ψ : ℝ → ℂ) (K : ℝ → ℂ) (scale : ℝ) (p : ℝ × ℝ) : ℂ :=
  χ p.1 * ψ p.2 * K (scale * Real.exp ((p.1 + p.2) / 2))

theorem logLocalized_uniform_fourier_bound
    (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (χ ψ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    (hsχ : Function.support χ ⊆ Set.Icc (-R) R)
    (hsψ : Function.support ψ ⊆ Set.Icc (-R) R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ → ℂ) (B : ℝ),
      ContDiffOn ℝ ∞ K (Set.Ioi 0) → 0 ≤ B →
      (∀ j ≤ 4, ∀ x : ℝ, 0 < x → ‖DedekindZetaZeroFree.LargeSieve.Vendor.EulerIter j K x‖ ≤ B * Real.rpow x (-c)) →
      ∀ scale : ℝ, 0 < scale →
        ContDiff ℝ ∞ (logLocalized χ ψ K scale) ∧
        Function.support (logLocalized χ ψ K scale) ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R ∧
        boxJet R (logLocalized χ ψ K scale) ≤ C * B * Real.rpow scale (-c) ∧
        fourierL1 (logLocalized χ ψ K scale) ≤ C * B * Real.rpow scale (-c) := by
  obtain ⟨A, hA, hderiv⟩ := DedekindZetaZeroFree.LargeSieve.KernelSeparation.logLocalized_mixed_derivative_bound
    R c hR hc χ ψ hχ hψ
  obtain ⟨F, hF, hfourier⟩ := fourierL1_le_boxJet R hR
  let C := max (9 * A) (F * (9 * A))
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro K B hK hB hEuler scale hscale
  obtain ⟨hsmooth, hsupp⟩ := DedekindZetaZeroFree.LargeSieve.KernelSeparation.logLocalized_smooth_support
    R χ ψ K hχ hψ hsχ hsψ hK scale hscale
  change ContDiff ℝ ∞ (logLocalized χ ψ K scale) at hsmooth
  change Function.support (logLocalized χ ψ K scale) ⊆
    Set.Icc (-R) R ×ˢ Set.Icc (-R) R at hsupp
  have hjet : boxJet R (logLocalized χ ψ K scale) ≤
      (9 * A) * B * Real.rpow scale (-c) := by
    have hj := DedekindZetaZeroFree.LargeSieve.KernelSeparation.boxJet_le_nine_mul R hR.le
      (DedekindZetaZeroFree.LargeSieve.KernelSeparation.logLocalized χ ψ K scale)
      (A * B * Real.rpow scale (-c))
      (mul_nonneg (mul_nonneg hA.le hB) (Real.rpow_nonneg hscale.le _))
      (hderiv K B hK hB hEuler scale hscale)
    change boxJet R (logLocalized χ ψ K scale) ≤
      9 * (A * B * Real.rpow scale (-c)) at hj
    simpa only [mul_assoc] using hj
  have hnonneg : 0 ≤ B * Real.rpow scale (-c) :=
    mul_nonneg hB (Real.rpow_nonneg hscale.le _)
  refine ⟨hsmooth, hsupp, ?_, ?_⟩
  · exact hjet.trans (by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right (le_max_left (9 * A) (F * (9 * A))) hnonneg)
  · calc
      fourierL1 (logLocalized χ ψ K scale) ≤ F * boxJet R (logLocalized χ ψ K scale) :=
        hfourier _ hsmooth hsupp
      _ ≤ F * ((9 * A) * B * Real.rpow scale (-c)) :=
        mul_le_mul_of_nonneg_left hjet hF.le
      _ ≤ C * B * Real.rpow scale (-c) := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right (le_max_right (9 * A) (F * (9 * A))) hnonneg

end DedekindZetaZeroFree.LargeSieve.Vendor.KernelSeparation

end

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.MiddleLogarithmicKernelEnvelope
section






noncomputable section

open scoped Classical ContDiff
open MeasureTheory

namespace DedekindZetaZeroFree.LargeSieve

namespace MiddleLogKernel

def normalizedKernel (K : ℝ → ℂ) (χ : ℝ → ℝ) (h b x y : ℝ) : ℂ :=
  ((χ x * χ y * h * Real.exp ((x + y) / 2) : ℝ) : ℂ) *
    K (b * h * Real.exp ((x + y) / 2))

def fourierCoefficient (K : ℝ → ℂ) (χ : ℝ → ℝ) (h b t s : ℝ) : ℂ :=
  ∫ p : ℝ × ℝ,
    normalizedKernel K χ h b p.1 p.2 *
      Complex.exp (-((2 * Real.pi * (t * p.1 + s * p.2) : ℝ) : ℂ) * Complex.I)

end MiddleLogKernel

namespace MiddleLogKernel

open Vendor.KernelSeparation

 def weightedCutoff (χ : ℝ → ℝ) (x : ℝ) : ℂ :=
  (χ x : ℂ) * (Real.exp (x / 2) : ℂ)
private lemma weightedCutoff_smooth (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (weightedCutoff χ) := by
  unfold weightedCutoff
  have he : ContDiff ℝ ∞ (fun x : ℝ => Real.exp (x / 2)) :=
    Real.contDiff_exp.comp (contDiff_id.div_const 2)
  exact (Complex.ofRealCLM.contDiff.comp hχ).mul (Complex.ofRealCLM.contDiff.comp he)
private lemma weightedCutoff_support (χ : ℝ → ℝ) (R : ℝ)
    (hs : Function.support χ ⊆ Set.Icc (-R) R) :
    Function.support (weightedCutoff χ) ⊆ Set.Icc (-R) R := by
  intro x hx
  apply hs
  contrapose! hx
  have hx0 : χ x = 0 := by simpa only [Function.mem_support, not_not] using hx
  simp [weightedCutoff, Function.mem_support, hx0]
private lemma normalized_eq (K : ℝ → ℂ) (χ : ℝ → ℝ) (h b x y : ℝ) :
    MiddleLogKernel.normalizedKernel K χ h b x y =
      (h : ℂ) * logLocalized (weightedCutoff χ) (weightedCutoff χ) K (b*h) (x,y) := by
  simp only [MiddleLogKernel.normalizedKernel, logLocalized, weightedCutoff]
  rw [show (x+y)/2 = x/2 + y/2 by ring, Real.exp_add]
  push_cast
  ring
private lemma phase_pair (t s x y : ℝ) :
    phase (-t) x * phase (-s) y =
      Complex.exp (-((2 * Real.pi * (t*x+s*y) : ℝ) : ℂ) * Complex.I) := by
  rw [phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring
private lemma normalized_coefficient (K : ℝ → ℂ) (χ : ℝ → ℝ) (h b t s : ℝ)
    (hInt : Integrable (logLocalized (weightedCutoff χ) (weightedCutoff χ) K (b*h))) :
    MiddleLogKernel.fourierCoefficient K χ h b t s =
      (h : ℂ) * coefficient (logLocalized (weightedCutoff χ) (weightedCutoff χ) K (b*h)) t s := by
  let H := logLocalized (weightedCutoff χ) (weightedCutoff χ) K (b*h)
  have hp : Continuous (fun p : ℝ × ℝ => phase (-t) p.1 * phase (-s) p.2) := by
    dsimp [phase]
    fun_prop
  have hInt' : Integrable (fun p : ℝ × ℝ => H p * phase (-t) p.1 * phase (-s) p.2) := by
    refine Integrable.mono' hInt.norm ?_ ?_
    · exact (hInt.aestronglyMeasurable.mul hp.aestronglyMeasurable).congr
        (Filter.Eventually.of_forall (fun p => by dsimp [H]; ring))
    · filter_upwards with p
      simp [norm_mul, phase, Complex.norm_exp, H]
  simp only [MiddleLogKernel.fourierCoefficient, normalized_eq, ← phase_pair]
  rw [show (fun p : ℝ × ℝ => (h : ℂ) * H p * (phase (-t) p.1 * phase (-s) p.2)) =
      (fun p : ℝ × ℝ => (h : ℂ) * (H p * phase (-t) p.1 * phase (-s) p.2)) by ext; ring,
    integral_const_mul]
  congr 1
  rw [Measure.volume_eq_prod]
  exact integral_prod _ (by simpa only [Measure.volume_eq_prod] using hInt')

private lemma phase_positive_pair (t s x y : ℝ) :
    phase t x * phase s y =
      Complex.exp (((2 * Real.pi * (t*x+s*y) : ℝ) : ℂ) * Complex.I) := by
  rw [phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end MiddleLogKernel

open MiddleLogKernel Vendor.KernelSeparation

private lemma fixed_box_fourier :
    ∀ R : ℝ, 0 < R → ∃ A : ℝ, 0 < A ∧ ∀ H : ℝ × ℝ → ℂ,
      ContDiff ℝ ∞ H → Function.support H ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R →
      (∀ t s : ℝ, ‖coefficient H t s‖ ≤ A * boxJet R H / ((1+t^2)*(1+s^2))) ∧
      fourierL1 H ≤ A * Real.pi ^ 2 * boxJet R H := by
  intro R hR
  obtain ⟨A₁, hA₁, hpraw⟩ := Vendor.BoxFourier.coefficient_box_bound R hR
  have hp : ∀ H : ℝ × ℝ → ℂ, ContDiff ℝ ∞ H →
      Function.support H ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R →
      ∀ t s : ℝ, ‖coefficient H t s‖ ≤ A₁ * boxJet R H / ((1+t^2)*(1+s^2)) := by
    intro H hH hs t s
    apply (le_div_iff₀ (by positivity : 0 < (1+t^2)*(1+s^2))).2
    have ht := hpraw H hH hs t s
    change (1+t^2)*(1+s^2)*‖coefficient H t s‖ ≤ A₁*boxJet R H at ht
    nlinarith
  obtain ⟨A₂, hA₂, hL⟩ := fourierL1_le_boxJet R hR
  refine ⟨max A₁ A₂, lt_of_lt_of_le hA₁ (le_max_left _ _), ?_⟩
  intro H hH hs
  have hc : HasCompactSupport H :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) hs
  have h0 : 0 ≤ boxJet R H := by
    have hL0 := (compact_smooth_fourier H hH hc).2.2.1
    have hLH := hL H hH hs
    nlinarith
  constructor
  · intro t s
    exact (hp H hH hs t s).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) h0) (by positivity))
  · have hpi : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hm : A₂ ≤ max A₁ A₂ * Real.pi ^ 2 := by
      have hmax : 0 ≤ max A₁ A₂ := (lt_of_lt_of_le hA₁ (le_max_left _ _)).le
      nlinarith [le_max_right A₁ A₂]
    exact (hL H hH hs).trans (mul_le_mul_of_nonneg_right hm h0)

theorem bilinear_middle_log_kernel_envelope
    (D : ℝ) (r : ℕ) (W : ℝ → ℂ) (α β : ℝ)
    (hD : 0 < D) (hr : 1 ≤ r) (hW : ContDiff ℝ ∞ W)
    (hsupp : Function.support W ⊆ Set.Icc α β) (hα : 0 < α) (hαβ : α < β)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχ_one : ∀ x ∈ Set.Icc 0 (Real.log 2), χ x = 1)
    (hχ_supp : Function.support χ ⊆ Set.Icc (-1) (1 + Real.log 2)) :
    let K := SquareSecondPass.reflectedTransform D r W
    ∃ C : ℝ, 0 < C ∧ ∀ θ b h : ℝ,
      1 ≤ θ → 1 ≤ b →
      1 / (Real.sqrt 2 * θ) ≤ h → h ≤ Real.sqrt 2 * θ →
      (∀ t s : ℝ,
        ‖MiddleLogKernel.fourierCoefficient K χ h b t s‖ ≤
          C * θ * b⁻¹ ^ 2 / ((1 + t ^ 2) * (1 + s ^ 2))) ∧
      Integrable (fun p : ℝ × ℝ =>
        MiddleLogKernel.normalizedKernel K χ h b p.1 p.2) ∧
      Integrable (fun p : ℝ × ℝ =>
        MiddleLogKernel.fourierCoefficient K χ h b p.1 p.2) ∧
      (∀ x y : ℝ,
        MiddleLogKernel.normalizedKernel K χ h b x y =
          ∫ p : ℝ × ℝ,
            MiddleLogKernel.fourierCoefficient K χ h b p.1 p.2 *
              Complex.exp
                (((2 * Real.pi * (p.1 * x + p.2 * y) : ℝ) : ℂ) * Complex.I)) ∧
      (∫ p : ℝ × ℝ,
        ‖MiddleLogKernel.fourierCoefficient K χ h b p.1 p.2‖) ≤
          C * Real.pi ^ 2 * θ * b⁻¹ ^ 2 := by
  dsimp only
  let K := SquareSecondPass.reflectedTransform D r W
  have hbounds := bilinear_middle_double_reflection_bounds D r W α β hD hr hW hsupp hα hαβ
  choose E hEpos hE using fun j : ℕ => hbounds.2.2.2.1 j 2 (by norm_num)
  let B := ∑ j ∈ Finset.range 5, E j
  have hBle : ∀ j ≤ 4, E j ≤ B := by
    intro j hj
    apply Finset.single_le_sum (fun i hi => (hEpos i).le)
    simp only [Finset.mem_range]
    omega
  have hBpos : 0 < B := lt_of_lt_of_le (hEpos 0) (hBle 0 (by omega))
  have hEB : ∀ j ≤ 4, ∀ x : ℝ, 0 < x → ‖Vendor.EulerIter j K x‖ ≤ B * Real.rpow x (-2) := by
    intro j hj x hx
    exact (hE j x hx).trans (mul_le_mul_of_nonneg_right (hBle j hj) (Real.rpow_nonneg hx.le _))
  have hχs : Function.support χ ⊆ Set.Icc (-2) 2 := by
    intro x hx
    have hmem := hχ_supp hx
    have hlog : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    constructor <;> linarith [hmem.1, hmem.2]
  have hwc := weightedCutoff_smooth χ hχ
  have hwcs := weightedCutoff_support χ 2 hχs
  obtain ⟨L, hL, hloc⟩ := logLocalized_uniform_fourier_bound 2 2 (by norm_num) (by norm_num)
    (weightedCutoff χ) (weightedCutoff χ) hwc hwc hwcs hwcs
  obtain ⟨A, hA, hfour⟩ := fixed_box_fourier 2 (by norm_num)
  refine ⟨A*L*B*Real.sqrt 2, by positivity, ?_⟩
  intro θ b h hθ hb hl hu
  have hθ0 : 0 < θ := by linarith
  have hb0 : 0 < b := by linarith
  have hh : 0 < h := lt_of_lt_of_le (by positivity) hl
  have hi : h⁻¹ ≤ Real.sqrt 2 * θ := by
    simpa only [one_div] using (one_div_le hh (by positivity)).2 hl
  let H := logLocalized (weightedCutoff χ) (weightedCutoff χ) K (b*h)
  obtain ⟨hH, hsH, hjet, hL1⟩ := hloc K B hbounds.2.2.1 hBpos.le hEB (b*h) (mul_pos hb0 hh)
  have hc : HasCompactSupport H :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) hsH
  have hint : Integrable H := hH.continuous.integrable_of_hasCompactSupport hc
  have hft := compact_smooth_fourier H hH hc
  have hcoef : ∀ t s, MiddleLogKernel.fourierCoefficient K χ h b t s = (h:ℂ)*coefficient H t s :=
    fun t s => normalized_coefficient K χ h b t s hint
  have hnorm : ∀ t s, ‖MiddleLogKernel.fourierCoefficient K χ h b t s‖ = h * ‖coefficient H t s‖ := by
    intro t s
    rw [hcoef, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have hjet_scaled : h * (A * boxJet 2 H) ≤ (A*L*B*Real.sqrt 2)*θ*b⁻¹ ^ 2 := by
    calc
      h * (A * boxJet 2 H) ≤ h * (A * (L*B*Real.rpow (b*h) (-2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjet hA.le) hh.le
      _ = (A*L*B*b⁻¹ ^ 2)*h⁻¹ := by
        have hrpow : Real.rpow (b*h) (-2) = (b*h)⁻¹ ^ 2 :=
          (Real.rpow_neg_eq_inv_rpow (b*h) 2).trans (Real.rpow_two _)
        rw [hrpow, mul_inv_rev]
        field_simp
        <;> ring
      _ ≤ (A*L*B*Real.sqrt 2)*θ*b⁻¹ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hi (show 0 ≤ A*L*B*b⁻¹ ^ 2 by positivity)
        nlinarith
  have hfourH := hfour H hH hsH
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t s
    change ‖MiddleLogKernel.fourierCoefficient K χ h b t s‖ ≤ _
    rw [hnorm]
    have hden : 0 ≤ (1+t^2)*(1+s^2) := by positivity
    calc h * ‖coefficient H t s‖
        ≤ h * (A * boxJet 2 H / ((1+t^2)*(1+s^2))) :=
          mul_le_mul_of_nonneg_left (hfourH.1 t s) hh.le
      _ = h * (A * boxJet 2 H) / ((1+t^2)*(1+s^2)) := by ring
      _ ≤ (A*L*B*Real.sqrt 2)*θ*b⁻¹ ^ 2 / ((1+t^2)*(1+s^2)) :=
        div_le_div_of_nonneg_right hjet_scaled hden
  · have := hint.const_mul (h:ℂ)
    exact this.congr (Filter.Eventually.of_forall (fun p => (normalized_eq K χ h b p.1 p.2).symm))
  · have hfint : Integrable (fun p : ℝ × ℝ => coefficient H p.1 p.2) := by
      simpa only [Measure.volume_eq_prod] using hft.1
    exact (hfint.const_mul (h:ℂ)).congr (Filter.Eventually.of_forall (fun p => (hcoef p.1 p.2).symm))
  · intro x y
    change MiddleLogKernel.normalizedKernel K χ h b x y = _
    rw [normalized_eq]
    change (h:ℂ) * H (x,y) =
      ∫ p : ℝ × ℝ, MiddleLogKernel.fourierCoefficient K χ h b p.1 p.2 *
        Complex.exp (((2*Real.pi*(p.1*x+p.2*y) : ℝ) : ℂ) * Complex.I)
    rw [(hft.2.2.2 x y).2, ← integral_prod _ (hft.2.2.2 x y).1]
    rw [← integral_const_mul, Measure.volume_eq_prod]
    simp_rw [hcoef]
    apply integral_congr_ae
    filter_upwards with p
    rw [← phase_positive_pair]
    ring
  · change (∫ p : ℝ × ℝ, ‖MiddleLogKernel.fourierCoefficient K χ h b p.1 p.2‖) ≤ _
    simp_rw [hnorm]
    rw [integral_const_mul, Measure.volume_eq_prod, integral_prod _ hft.1.norm]
    change h * fourierL1 H ≤ _
    have hs := mul_le_mul_of_nonneg_left hfourH.2 hh.le
    have hs' := mul_le_mul_of_nonneg_right hjet_scaled (sq_nonneg Real.pi)
    nlinarith

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.EndpointExtension
section







namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}

private lemma one_le_dyadicScale (i : ℕ) : 1 ≤ dyadicScale i := by
  cases i with
  | zero => simp [dyadicScale]
  | succ k => simp only [dyadicScale]; exact one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num)

private lemma dyadicScale_nonneg (i : ℕ) : 0 ≤ dyadicScale i :=
  le_trans zero_le_one (one_le_dyadicScale i)

private lemma rpow_one_eq_one (η : ℝ) : Real.rpow (1 : ℝ) η = 1 := by
  rw [Real.rpow_eq_pow, Real.one_rpow]

private lemma rpow_nonneg' (x : ℝ) (hx : 0 ≤ x) (y : ℝ) : 0 ≤ Real.rpow x y := by
  rw [Real.rpow_eq_pow]; exact Real.rpow_nonneg hx y

private lemma one_le_rpow' (x : ℝ) (hx : 1 ≤ x) (y : ℝ) (hy : 0 ≤ y) : 1 ≤ Real.rpow x y := by
  rw [Real.rpow_eq_pow]; exact Real.one_le_rpow hx hy

private lemma rpow_ge_self (x : ℝ) (hx : 1 ≤ x) (a : ℝ) (ha : 1 ≤ a) : x ≤ Real.rpow x a := by
  have h := Real.rpow_le_rpow_of_exponent_le hx ha
  rw [Real.rpow_one] at h
  rwa [← Real.rpow_eq_pow] at h

private lemma card_idealDyadicBlock_le (A : ℝ) (hA1 : 1 ≤ A)
    (hAset : ∀ X : ℝ, 1 ≤ X → ∀ s : Finset (Ideal (𝓞 F)),
      (∀ I ∈ s, (Ideal.absNorm I : ℝ) ≤ X) → (s.card : ℝ) ≤ A * X)
    (i : ℕ) : ((idealDyadicBlock F c i).card : ℝ) ≤ A * (2 * dyadicScale i) := by
  cases i with
  | zero =>
    have h1 : ((idealDyadicBlock F c 0).card : ℝ) = 1 := by simp [idealDyadicBlock]
    rw [h1]; simp only [dyadicScale]; linarith
  | succ k =>
    have hk : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
      have := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := k)
      linarith
    have h := hAset (2 * (2 : ℝ) ^ k) hk
      (paperShell F c ((2 : ℝ) ^ k))
      (fun I hI => ((mem_paperShell F c ((2 : ℝ) ^ k) I).mp hI).2.2.2)
    simpa [idealDyadicBlock, dyadicScale] using h

private lemma mem_block_squarefree (j : ℕ) {b : Ideal (𝓞 F)}
    (hb : b ∈ idealDyadicBlock F c j) : Squarefree b ∧ b ⊔ c = ⊤ := by
  cases j with
  | zero =>
    simp only [idealDyadicBlock, Finset.mem_singleton] at hb
    subst hb
    exact ⟨by rw [show (⊤ : Ideal (𝓞 F)) = 1 by simp]; exact squarefree_one, by simp⟩
  | succ k =>
    have hb' : b ∈ paperShell F c ((2 : ℝ) ^ k) := by simpa [idealDyadicBlock] using hb
    obtain ⟨h1, h2, -, -⟩ := (mem_paperShell F c ((2 : ℝ) ^ k) b).mp hb'
    exact ⟨h1, h2⟩

private lemma norm_row_le_card_mul (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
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

private lemma sum_sq_le_card_mul_energy (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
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

private lemma arith_zero_row (C A η α : ℝ) (hA1 : 1 ≤ A) (hC : 2 * A ≤ C) (hη : 0 < η)
    (hα1 : 1 ≤ α) (x : ℝ) (hx1 : 1 ≤ x) (E : ℝ) (hE0 : 0 ≤ E) :
    2 * A * x * E ≤ C * Real.rpow x η * (1 + Real.rpow x α) * E := by
  have hC0 : 0 ≤ C := by linarith
  have hx0 : 0 ≤ x := le_trans zero_le_one hx1
  have hX : 1 ≤ Real.rpow x η := one_le_rpow' x hx1 η hη.le
  have hY : x ≤ Real.rpow x α := rpow_ge_self x hx1 α hα1
  have hY0 : 0 ≤ Real.rpow x α := rpow_nonneg' x hx0 α
  have h1Y0 : 0 ≤ 1 + Real.rpow x α := by linarith
  have h1 : 2 * A * x ≤ C * x := mul_le_mul_of_nonneg_right hC hx0
  have h2 : C * x ≤ C * (1 + Real.rpow x α) :=
    mul_le_mul_of_nonneg_left (by linarith) hC0
  have h3 : C * (1 + Real.rpow x α) ≤ C * Real.rpow x η * (1 + Real.rpow x α) := by
    have hCX : C ≤ C * Real.rpow x η := by
      simpa using mul_le_mul_of_nonneg_left hX hC0
    exact mul_le_mul_of_nonneg_right hCX h1Y0
  exact mul_le_mul_of_nonneg_right (le_trans h1 (le_trans h2 h3)) hE0

private lemma arith_zero_col (C A η α : ℝ) (hA1 : 1 ≤ A) (hC : 2 * A ≤ C) (hη : 0 < η)
    (hα1 : 1 ≤ α) (m : ℝ) (hm1 : 1 ≤ m) (E : ℝ) (hE0 : 0 ≤ E) :
    2 * A * m * E ≤ C * Real.rpow m η * (m + 1) * E := by
  have hC0 : 0 ≤ C := by linarith
  have hm0 : 0 ≤ m := le_trans zero_le_one hm1
  have hX : 1 ≤ Real.rpow m η := one_le_rpow' m hm1 η hη.le
  have hm10 : 0 ≤ m + 1 := by linarith
  have h1 : 2 * A * m ≤ C * m := mul_le_mul_of_nonneg_right hC hm0
  have h2 : C * m ≤ C * (m + 1) := mul_le_mul_of_nonneg_left (by linarith) hC0
  have h3 : C * (m + 1) ≤ C * Real.rpow m η * (m + 1) := by
    have hCX : C ≤ C * Real.rpow m η := by
      simpa using mul_le_mul_of_nonneg_left hX hC0
    exact mul_le_mul_of_nonneg_right hCX hm10
  exact mul_le_mul_of_nonneg_right (le_trans h1 (le_trans h2 h3)) hE0

theorem bilinear_endpoint_exponent_extension
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (α : ℝ) (hα : α ∈ Set.Icc (1 : ℝ) 2)
    (hExponent : HasSieveExponent F c Q α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (i j : ℕ) (R S : Finset (Ideal (𝓞 F))),
        R ⊆ idealDyadicBlock F c i → S ⊆ idealDyadicBlock F c j →
        ∀ lam : Ideal (𝓞 F) → ℂ,
          ∑ a ∈ R, ‖∑ b ∈ S, lam b * (Q.χ b) a‖ ^ 2 ≤
            C * Real.rpow (dyadicScale i * dyadicScale j) η *
              (dyadicScale i + Real.rpow (dyadicScale j) α) *
                ∑ b ∈ S, ‖lam b‖ ^ 2 := by
  obtain ⟨A, hA1, -, hAset⟩ := exists_ideal_count_bound_finset F
  intro η hη
  obtain ⟨Cexp, -, hCexpb⟩ := hExponent η hη
  have hα1 : 1 ≤ α := hα.1
  have hC1 : (1 : ℝ) ≤ max (2 * A) Cexp :=
    le_trans (by linarith : (1 : ℝ) ≤ 2 * A) (le_max_left _ _)
  refine ⟨max (2 * A) Cexp, hC1, ?_⟩
  intro i j R S hR hS lam
  rcases i with _ | i' <;> rcases j with _ | j'
  ·
    have hR1 : (R.card : ℝ) ≤ 1 := by
      have hsub : R ⊆ ({⊤} : Finset (Ideal (𝓞 F))) := by simpa [idealDyadicBlock] using hR
      calc (R.card : ℝ) ≤ (({⊤} : Finset (Ideal (𝓞 F))).card : ℝ) :=
            by exact_mod_cast Finset.card_le_card hsub
        _ = 1 := by simp
    have hS1 : (S.card : ℝ) ≤ 1 := by
      have hsub : S ⊆ ({⊤} : Finset (Ideal (𝓞 F))) := by simpa [idealDyadicBlock] using hS
      calc (S.card : ℝ) ≤ (({⊤} : Finset (Ideal (𝓞 F))).card : ℝ) :=
            by exact_mod_cast Finset.card_le_card hsub
        _ = 1 := by simp
    have hSsf : ∀ b ∈ S, Squarefree b ∧ b ⊔ c = ⊤ := fun b hb => mem_block_squarefree 0 (hS hb)
    have hE0 : 0 ≤ ∑ b ∈ S, ‖lam b‖ ^ 2 := Finset.sum_nonneg (fun b _ => by positivity)
    have hprod : (R.card : ℝ) * (S.card : ℝ) ≤ 1 :=
      mul_le_one₀ hR1 (Nat.cast_nonneg _) hS1
    have hstep : ∑ a ∈ R, ‖∑ b ∈ S, lam b * (Q.χ b) a‖ ^ 2 ≤ 1 * ∑ b ∈ S, ‖lam b‖ ^ 2 :=
      le_trans (sum_sq_le_card_mul_energy Q R S lam hSsf)
        (mul_le_mul_of_nonneg_right hprod hE0)
    rw [one_mul] at hstep
    refine le_trans hstep ?_
    have h2C : (1 : ℝ) ≤ max (2 * A) Cexp * 1 * (1 + 1) := by
      have : (1 : ℝ) ≤ max (2 * A) Cexp := hC1
      nlinarith
    calc ∑ b ∈ S, ‖lam b‖ ^ 2 = 1 * ∑ b ∈ S, ‖lam b‖ ^ 2 := by rw [one_mul]
      _ ≤ (max (2 * A) Cexp * 1 * (1 + 1)) * ∑ b ∈ S, ‖lam b‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h2C hE0
      _ = max (2 * A) Cexp * Real.rpow (dyadicScale 0 * dyadicScale 0) η *
            (dyadicScale 0 + Real.rpow (dyadicScale 0) α) * ∑ b ∈ S, ‖lam b‖ ^ 2 := by
          simp only [dyadicScale, one_mul, rpow_one_eq_one]
  ·
    have hR1 : (R.card : ℝ) ≤ 1 := by
      have hsub : R ⊆ ({⊤} : Finset (Ideal (𝓞 F))) := by simpa [idealDyadicBlock] using hR
      calc (R.card : ℝ) ≤ (({⊤} : Finset (Ideal (𝓞 F))).card : ℝ) :=
            by exact_mod_cast Finset.card_le_card hsub
        _ = 1 := by simp
    have hScard : (S.card : ℝ) ≤ A * (2 * dyadicScale (j' + 1)) :=
      le_trans (by exact_mod_cast Finset.card_le_card hS)
        (card_idealDyadicBlock_le A hA1 hAset (j' + 1))
    have hSsf : ∀ b ∈ S, Squarefree b ∧ b ⊔ c = ⊤ := fun b hb => mem_block_squarefree (j' + 1) (hS hb)
    have hE0 : 0 ≤ ∑ b ∈ S, ‖lam b‖ ^ 2 := Finset.sum_nonneg (fun b _ => by positivity)
    have hprod : (R.card : ℝ) * (S.card : ℝ) ≤ 2 * A * dyadicScale (j' + 1) := by
      calc (R.card : ℝ) * (S.card : ℝ) ≤ 1 * (A * (2 * dyadicScale (j' + 1))) :=
            mul_le_mul hR1 hScard (Nat.cast_nonneg _) zero_le_one
        _ = 2 * A * dyadicScale (j' + 1) := by ring
    have hstep : ∑ a ∈ R, ‖∑ b ∈ S, lam b * (Q.χ b) a‖ ^ 2
        ≤ 2 * A * dyadicScale (j' + 1) * ∑ b ∈ S, ‖lam b‖ ^ 2 :=
      le_trans (sum_sq_le_card_mul_energy Q R S lam hSsf)
        (mul_le_mul_of_nonneg_right hprod hE0)
    refine le_trans hstep ?_
    simp only [dyadicScale, one_mul]
    exact arith_zero_row (max (2 * A) Cexp) A η α hA1 (le_max_left _ _) hη hα1
      (2 ^ j') (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := j')) _ hE0
  ·
    have hS1 : (S.card : ℝ) ≤ 1 := by
      have hsub : S ⊆ ({⊤} : Finset (Ideal (𝓞 F))) := by simpa [idealDyadicBlock] using hS
      calc (S.card : ℝ) ≤ (({⊤} : Finset (Ideal (𝓞 F))).card : ℝ) :=
            by exact_mod_cast Finset.card_le_card hsub
        _ = 1 := by simp
    have hRcard : (R.card : ℝ) ≤ A * (2 * dyadicScale (i' + 1)) :=
      le_trans (by exact_mod_cast Finset.card_le_card hR)
        (card_idealDyadicBlock_le A hA1 hAset (i' + 1))
    have hSsf : ∀ b ∈ S, Squarefree b ∧ b ⊔ c = ⊤ := fun b hb => mem_block_squarefree 0 (hS hb)
    have hE0 : 0 ≤ ∑ b ∈ S, ‖lam b‖ ^ 2 := Finset.sum_nonneg (fun b _ => by positivity)
    have hprod : (R.card : ℝ) * (S.card : ℝ) ≤ 2 * A * dyadicScale (i' + 1) := by
      have hb0 : 0 ≤ A * (2 * dyadicScale (i' + 1)) := by
        have hA0 : 0 ≤ A := le_trans zero_le_one hA1
        have := dyadicScale_nonneg (i' + 1)
        positivity
      calc (R.card : ℝ) * (S.card : ℝ) ≤ (A * (2 * dyadicScale (i' + 1))) * 1 :=
            mul_le_mul hRcard hS1 (Nat.cast_nonneg _) hb0
        _ = 2 * A * dyadicScale (i' + 1) := by ring
    have hstep : ∑ a ∈ R, ‖∑ b ∈ S, lam b * (Q.χ b) a‖ ^ 2
        ≤ 2 * A * dyadicScale (i' + 1) * ∑ b ∈ S, ‖lam b‖ ^ 2 :=
      le_trans (sum_sq_le_card_mul_energy Q R S lam hSsf)
        (mul_le_mul_of_nonneg_right hprod hE0)
    refine le_trans hstep ?_
    simp only [dyadicScale, mul_one, rpow_one_eq_one]
    exact arith_zero_col (max (2 * A) Cexp) A η α hA1 (le_max_left _ _) hη hα1
      (2 ^ i') (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := i')) _ hE0
  ·
    have hR' : R ⊆ paperShell F c (dyadicScale (i' + 1)) := by
      simpa [idealDyadicBlock, dyadicScale] using hR
    have hS' : S ⊆ paperShell F c (dyadicScale (j' + 1)) := by
      simpa [idealDyadicBlock, dyadicScale] using hS
    have hfilt : (paperShell F c (dyadicScale (j' + 1))).filter (fun b => b ∈ S) = S := by
      rw [Finset.filter_mem_eq_inter]
      exact (Finset.inter_eq_right).2 hS'
    have hrow : ∀ a : Ideal (𝓞 F),
        (∑ b ∈ S, lam b * (Q.χ b) a) =
          rowSum Q (dyadicScale (j' + 1)) (fun b => if b ∈ S then lam b else 0) a := by
      intro a
      rw [rowSum]
      have hcong : (∑ b ∈ paperShell F c (dyadicScale (j' + 1)),
            (if b ∈ S then lam b else 0) * (Q.χ b) a)
          = ∑ b ∈ paperShell F c (dyadicScale (j' + 1)),
              (if b ∈ S then lam b * (Q.χ b) a else 0) := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        by_cases hb : b ∈ S <;> simp [hb]
      rw [hcong, ← Finset.sum_filter, hfilt]
    have henergy : energy F c (dyadicScale (j' + 1)) (fun b => if b ∈ S then lam b else 0)
        = ∑ b ∈ S, ‖lam b‖ ^ 2 := by
      rw [energy]
      have hcong : (∑ b ∈ paperShell F c (dyadicScale (j' + 1)),
            ‖(if b ∈ S then lam b else 0 : ℂ)‖ ^ 2)
          = ∑ b ∈ paperShell F c (dyadicScale (j' + 1)), (if b ∈ S then ‖lam b‖ ^ 2 else 0) := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        by_cases hb : b ∈ S <;> simp [hb]
      rw [hcong, ← Finset.sum_filter, hfilt]
    have hQ1 : ∑ a ∈ R, ‖rowSum Q (dyadicScale (j' + 1)) (fun b => if b ∈ S then lam b else 0) a‖ ^ 2
        ≤ Q1 F c Q (dyadicScale (i' + 1)) (dyadicScale (j' + 1))
            (fun b => if b ∈ S then lam b else 0) := by
      rw [Q1]
      exact Finset.sum_le_sum_of_subset_of_nonneg hR' (fun a _ _ => by positivity)
    have hE0 : 0 ≤ ∑ b ∈ S, ‖lam b‖ ^ 2 := Finset.sum_nonneg (fun b _ => by positivity)
    have hB1 : Q1 F c Q (dyadicScale (i' + 1)) (dyadicScale (j' + 1))
          (fun b => if b ∈ S then lam b else 0)
        ≤ B1 F c Q (dyadicScale (i' + 1)) (dyadicScale (j' + 1)) *
          energy F c (dyadicScale (j' + 1)) (fun b => if b ∈ S then lam b else 0) :=
      Q1_le_B1_mul_energy Q (dyadicScale (i' + 1)) (dyadicScale (j' + 1)) _
    have hexp : B1 F c Q (dyadicScale (i' + 1)) (dyadicScale (j' + 1))
        ≤ Cexp * Real.rpow (dyadicScale (i' + 1) * dyadicScale (j' + 1)) η *
            (dyadicScale (i' + 1) + Real.rpow (dyadicScale (j' + 1)) α) :=
      hCexpb _ _ (one_le_dyadicScale _) (one_le_dyadicScale _)
    have henergy0 : 0 ≤ energy F c (dyadicScale (j' + 1)) (fun b => if b ∈ S then lam b else 0) := by
      rw [energy]; exact Finset.sum_nonneg (fun b _ => by positivity)
    have hbound : ∑ a ∈ R, ‖∑ b ∈ S, lam b * (Q.χ b) a‖ ^ 2
        ≤ Cexp * Real.rpow (dyadicScale (i' + 1) * dyadicScale (j' + 1)) η *
            (dyadicScale (i' + 1) + Real.rpow (dyadicScale (j' + 1)) α) *
              ∑ b ∈ S, ‖lam b‖ ^ 2 := by
      calc ∑ a ∈ R, ‖∑ b ∈ S, lam b * (Q.χ b) a‖ ^ 2
          = ∑ a ∈ R, ‖rowSum Q (dyadicScale (j' + 1))
              (fun b => if b ∈ S then lam b else 0) a‖ ^ 2 := by
              refine Finset.sum_congr rfl (fun a _ => ?_); rw [hrow a]
        _ ≤ Q1 F c Q (dyadicScale (i' + 1)) (dyadicScale (j' + 1))
              (fun b => if b ∈ S then lam b else 0) := hQ1
        _ ≤ B1 F c Q (dyadicScale (i' + 1)) (dyadicScale (j' + 1)) *
              energy F c (dyadicScale (j' + 1)) (fun b => if b ∈ S then lam b else 0) := hB1
        _ ≤ (Cexp * Real.rpow (dyadicScale (i' + 1) * dyadicScale (j' + 1)) η *
              (dyadicScale (i' + 1) + Real.rpow (dyadicScale (j' + 1)) α)) *
              energy F c (dyadicScale (j' + 1)) (fun b => if b ∈ S then lam b else 0) :=
              mul_le_mul_of_nonneg_right hexp henergy0
        _ = Cexp * Real.rpow (dyadicScale (i' + 1) * dyadicScale (j' + 1)) η *
              (dyadicScale (i' + 1) + Real.rpow (dyadicScale (j' + 1)) α) *
                ∑ b ∈ S, ‖lam b‖ ^ 2 := by rw [henergy]
    refine le_trans hbound ?_
    have hM0 : 0 ≤ dyadicScale (i' + 1) := dyadicScale_nonneg _
    have hN0 : 0 ≤ dyadicScale (j' + 1) := dyadicScale_nonneg _
    have hA0 : 0 ≤ Real.rpow (dyadicScale (i' + 1) * dyadicScale (j' + 1)) η :=
      rpow_nonneg' _ (mul_nonneg hM0 hN0) η
    have hB0 : 0 ≤ dyadicScale (i' + 1) + Real.rpow (dyadicScale (j' + 1)) α := by
      have := rpow_nonneg' _ hN0 α
      linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hA0) hB0) hE0

theorem bilinear_endpoint_exponent_extension_contractions
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (α : ℝ) (hα : α ∈ Set.Icc (1 : ℝ) 2)
    (hExponent : HasSieveExponent F c Q α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (i j : ℕ) (R S : Finset (Ideal (𝓞 F))),
        R ⊆ idealDyadicBlock F c i → S ⊆ idealDyadicBlock F c j →
        ∀ (u v lam : Ideal (𝓞 F) → ℂ),
          (∀ a ∈ R, ‖u a‖ ≤ 1) → (∀ b ∈ S, ‖v b‖ ≤ 1) →
          ∑ a ∈ R, ‖∑ b ∈ S, u a * (lam b * (Q.χ b) a) * v b‖ ^ 2 ≤
            C * Real.rpow (dyadicScale i * dyadicScale j) η *
              (dyadicScale i + Real.rpow (dyadicScale j) α) *
                ∑ b ∈ S, ‖lam b‖ ^ 2 := by
  intro η hη
  obtain ⟨C, hC, hmain⟩ := bilinear_endpoint_exponent_extension F c Q α hα hExponent η hη
  refine ⟨C, hC, ?_⟩
  intro i j R S hR hS u v lam hu hv
  have hnorm : ∀ a ∈ R, ‖∑ b ∈ S, u a * (lam b * (Q.χ b) a) * v b‖ ^ 2
      ≤ ‖∑ b ∈ S, (lam b * v b) * (Q.χ b) a‖ ^ 2 := by
    intro a ha
    have hrow : (∑ b ∈ S, u a * (lam b * (Q.χ b) a) * v b)
        = u a * (∑ b ∈ S, (lam b * v b) * (Q.χ b) a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_); ring
    rw [hrow, norm_mul]
    have hu' : ‖u a‖ ≤ 1 := hu a ha
    calc (‖u a‖ * ‖∑ b ∈ S, (lam b * v b) * (Q.χ b) a‖) ^ 2
        = ‖u a‖ ^ 2 * ‖∑ b ∈ S, (lam b * v b) * (Q.χ b) a‖ ^ 2 := by ring
      _ ≤ 1 * ‖∑ b ∈ S, (lam b * v b) * (Q.χ b) a‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hu') (by positivity)
      _ = ‖∑ b ∈ S, (lam b * v b) * (Q.χ b) a‖ ^ 2 := by ring
  have henergy_le : ∑ b ∈ S, ‖lam b * v b‖ ^ 2 ≤ ∑ b ∈ S, ‖lam b‖ ^ 2 := by
    refine Finset.sum_le_sum (fun b hb => ?_)
    rw [norm_mul]
    have hv' : ‖v b‖ ≤ 1 := hv b hb
    calc (‖lam b‖ * ‖v b‖) ^ 2 = ‖lam b‖ ^ 2 * ‖v b‖ ^ 2 := by ring
      _ ≤ ‖lam b‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hv') (by positivity)
      _ = ‖lam b‖ ^ 2 := by ring
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  have hM0 : 0 ≤ dyadicScale i := dyadicScale_nonneg i
  have hN0 : 0 ≤ dyadicScale j := dyadicScale_nonneg j
  have hK0 : 0 ≤ C * Real.rpow (dyadicScale i * dyadicScale j) η *
      (dyadicScale i + Real.rpow (dyadicScale j) α) := by
    have h1 : 0 ≤ Real.rpow (dyadicScale i * dyadicScale j) η :=
      rpow_nonneg' _ (mul_nonneg hM0 hN0) η
    have h2 : 0 ≤ dyadicScale i + Real.rpow (dyadicScale j) α := by
      have := rpow_nonneg' _ hN0 α
      linarith
    exact mul_nonneg (mul_nonneg hC0 h1) h2
  exact le_trans (Finset.sum_le_sum hnorm)
    (le_trans (hmain i j R S hR hS (fun b => lam b * v b))
      (mul_le_mul_of_nonneg_left henergy_le hK0))

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.ScaledNormSeriesBounds
section






namespace DedekindZetaZeroFree.LargeSieve.PoissonTruncation

open scoped NumberField Classical

private lemma one_le_absNorm_cast {F : Type*} [Field F] [NumberField F]
    {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) : 1 ≤ (Ideal.absNorm I : ℝ) := by
  have h : Ideal.absNorm I ≠ 0 := fun h0 => hI (Ideal.absNorm_eq_zero_iff.mp h0)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

private lemma norm_le_majorant {F : Type*} [Field F] [NumberField F]
    {B K u : ℝ} (hu : 0 < u) {φ : ℝ → ℂ}
    (hφ : ∀ t : ℝ, 0 < t → ‖φ t‖ ≤ K * t ^ (-B)) (I : Ideal (𝓞 F)) :
    ‖if I = ⊥ then (0 : ℂ) else φ (u * (Ideal.absNorm I : ℝ))‖ ≤
      K * u ^ (-B) * (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-B)) := by
  by_cases hI : I = ⊥
  · simp [hI]
  · rw [if_neg hI, if_neg hI]
    have hn : (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := one_le_absNorm_cast hI
    have hn0 : 0 ≤ (Ideal.absNorm I : ℝ) := le_trans zero_le_one hn
    have hpos : 0 < u * (Ideal.absNorm I : ℝ) := mul_pos hu (lt_of_lt_of_le zero_lt_one hn)
    calc ‖φ (u * (Ideal.absNorm I : ℝ))‖
        ≤ K * (u * (Ideal.absNorm I : ℝ)) ^ (-B) := hφ _ hpos
      _ = K * (u ^ (-B) * (Ideal.absNorm I : ℝ) ^ (-B)) := by rw [Real.mul_rpow hu.le hn0]
      _ = K * u ^ (-B) * (Ideal.absNorm I : ℝ) ^ (-B) := by ring

private lemma norm_le_tail_majorant {F : Type*} [Field F] [NumberField F]
    {B K u R : ℝ} (hu : 0 < u) {φ : ℝ → ℂ}
    (hφ : ∀ t : ℝ, 0 < t → ‖φ t‖ ≤ K * t ^ (-B)) (I : Ideal (𝓞 F)) :
    ‖if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ) then φ (u * (Ideal.absNorm I : ℝ)) else 0‖ ≤
      K * u ^ (-B) *
        (if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ) then (Ideal.absNorm I : ℝ) ^ (-B) else 0) := by
  by_cases h : I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ)
  · rw [if_pos h, if_pos h]
    have hn : (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := one_le_absNorm_cast h.1
    have hn0 : 0 ≤ (Ideal.absNorm I : ℝ) := le_trans zero_le_one hn
    have hpos : 0 < u * (Ideal.absNorm I : ℝ) := mul_pos hu (lt_of_lt_of_le zero_lt_one hn)
    calc ‖φ (u * (Ideal.absNorm I : ℝ))‖
        ≤ K * (u * (Ideal.absNorm I : ℝ)) ^ (-B) := hφ _ hpos
      _ = K * (u ^ (-B) * (Ideal.absNorm I : ℝ) ^ (-B)) := by rw [Real.mul_rpow hu.le hn0]
      _ = K * u ^ (-B) * (Ideal.absNorm I : ℝ) ^ (-B) := by ring
  · simp [h]

private lemma tail_norm_eq_norm_tail {F : Type*} [Field F] [NumberField F]
    {u R : ℝ} (φ : ℝ → ℂ) (I : Ideal (𝓞 F)) :
    (if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ) then ‖φ (u * (Ideal.absNorm I : ℝ))‖ else 0) =
    ‖if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ) then φ (u * (Ideal.absNorm I : ℝ)) else 0‖ := by
  by_cases h : I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ) <;> simp [h]

private lemma summable_inverse_power_tail {F : Type*} [Field F] [NumberField F]
    (B : ℝ) (hB : 1 < B) (R : ℝ) :
    Summable (fun I : Ideal (𝓞 F) =>
      if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ) then (Ideal.absNorm I : ℝ) ^ (-B) else 0) := by
  refine Summable.of_nonneg_of_le (fun I => ?_) (fun I => ?_)
    (DedekindZetaZeroFree.LargeSieve.summable_ideal_inverse_power F B hB)
  · by_cases h : I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ)
    · rw [if_pos h]; positivity
    · simp [h]
  · by_cases h : I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ)
    · rw [if_pos h]
      simp [h.1]
    · rw [if_neg h]
      by_cases hbot : I = ⊥
      · simp [hbot]
      · rw [if_neg hbot]
        exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem scaled_ideal_series_summable (F : Type*) [Field F] [NumberField F]
    (B : ℝ) (hB : 1 < B) (K : ℝ) (hK : 0 ≤ K) (φ : ℝ → ℂ)
    (hφ : ∀ t : ℝ, 0 < t → ‖φ t‖ ≤ K * t ^ (-B))
    (u : ℝ) (hu : 0 < u) :
    Summable (fun I : Ideal (𝓞 F) =>
      ‖if I = ⊥ then (0 : ℂ) else φ (u * (Ideal.absNorm I : ℝ))‖) ∧
    Summable (fun I : Ideal (𝓞 F) =>
      if I = ⊥ then (0 : ℂ) else φ (u * (Ideal.absNorm I : ℝ))) := by
  have hmaj : Summable (fun I : Ideal (𝓞 F) =>
      K * u ^ (-B) * (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-B))) :=
    (DedekindZetaZeroFree.LargeSieve.summable_ideal_inverse_power F B hB).mul_left (K * u ^ (-B))
  exact ⟨Summable.of_nonneg_of_le (fun I => norm_nonneg _)
      (fun I => norm_le_majorant hu hφ I) hmaj,
    Summable.of_norm_bounded hmaj (fun I => norm_le_majorant hu hφ I)⟩

theorem scaled_ideal_tail_summable (F : Type*) [Field F] [NumberField F]
    (B : ℝ) (hB : 1 < B) (K : ℝ) (hK : 0 ≤ K) (φ : ℝ → ℂ)
    (hφ : ∀ t : ℝ, 0 < t → ‖φ t‖ ≤ K * t ^ (-B))
    (u : ℝ) (hu : 0 < u) (R : ℝ) :
    Summable (fun I : Ideal (𝓞 F) =>
      if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ)
      then ‖φ (u * (Ideal.absNorm I : ℝ))‖ else 0) ∧
    Summable (fun I : Ideal (𝓞 F) =>
      if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ)
      then φ (u * (Ideal.absNorm I : ℝ)) else 0) := by
  have hmaj : Summable (fun I : Ideal (𝓞 F) =>
      K * u ^ (-B) *
        (if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ)
         then (Ideal.absNorm I : ℝ) ^ (-B) else 0)) :=
    (summable_inverse_power_tail B hB R).mul_left (K * u ^ (-B))
  exact ⟨Summable.of_nonneg_of_le
      (fun I => by by_cases h : I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ) <;> simp [h])
      (fun I => by rw [tail_norm_eq_norm_tail φ I]; exact norm_le_tail_majorant hu hφ I) hmaj,
    Summable.of_norm_bounded hmaj (fun I => norm_le_tail_majorant hu hφ I)⟩

theorem scaled_ideal_series_split (F : Type*) [Field F] [NumberField F]
    (B : ℝ) (hB : 1 < B) (K : ℝ) (hK : 0 ≤ K) (φ : ℝ → ℂ)
    (hφ : ∀ t : ℝ, 0 < t → ‖φ t‖ ≤ K * t ^ (-B))
    (u : ℝ) (hu : 0 < u) (R : ℝ) :
    (∑' I : Ideal (𝓞 F),
      if I = ⊥ then (0 : ℂ) else φ (u * (Ideal.absNorm I : ℝ))) =
      (∑ I ∈ (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F R).filter (fun I => I ≠ ⊥),
        φ (u * (Ideal.absNorm I : ℝ))) +
      ∑' I : Ideal (𝓞 F),
        if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ)
        then φ (u * (Ideal.absNorm I : ℝ)) else 0 := by
  set A : Finset (Ideal (𝓞 F)) := (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F R).filter (fun I => I ≠ ⊥) with hA
  let f : Ideal (𝓞 F) → ℂ :=
    fun I => if I = ⊥ then (0 : ℂ) else φ (u * (Ideal.absNorm I : ℝ))
  let g : Ideal (𝓞 F) → ℂ := fun I => if I ∈ A then f I else 0
  let h : Ideal (𝓞 F) → ℂ := fun I => if I ∈ A then 0 else f I
  have hsumm : Summable f :=
    (scaled_ideal_series_summable F B hB K hK φ hφ u hu).2
  have hg : Summable g := by
    refine summable_of_ne_finset_zero (s := A) (fun I hI => ?_)
    simp [g, hI]
  have hh : Summable h := by
    have heq : h = fun I => f I - g I := by
      funext I; by_cases hI : I ∈ A <;> simp [h, g, hI]
    rw [heq]; exact hsumm.sub hg
  have hfgh : f = fun I => g I + h I := by
    funext I; by_cases hI : I ∈ A <;> simp [g, h, hI]
  have key : (∑' I : Ideal (𝓞 F), f I) =
      (∑' I : Ideal (𝓞 F), g I) + ∑' I : Ideal (𝓞 F), h I := by
    rw [tsum_congr (fun I => congrFun hfgh I), hg.tsum_add hh]
  rw [key]
  congr 1
  · rw [tsum_eq_sum (s := A) (fun I hI => by simp [g, hI])]
    refine Finset.sum_congr rfl (fun I hI => ?_)
    have hne : I ≠ ⊥ := by
      have h2 := hI; rw [hA] at h2
      exact (Finset.mem_filter.mp h2).2
    simp [g, hI, f, hne]
  · refine tsum_congr (fun I => ?_)
    by_cases hI : I ∈ A
    · have hh0 : h I = 0 := by simp [h, hI]
      rw [hh0]
      have hle : (Ideal.absNorm I : ℝ) ≤ R := by
        have h2 := hI; rw [hA] at h2
        exact DedekindZetaZeroFree.LargeSieve.mem_boundedNormIdeals.mp (Finset.mem_filter.mp h2).1
      have hnot : ¬ (I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ)) := by
        rintro ⟨-, hlt⟩; exact absurd hlt (not_lt.mpr hle)
      simp [hnot]
    · have hh1 : h I = f I := by simp [h, hI]
      rw [hh1]
      by_cases hbot : I = ⊥
      · subst hbot; simp [f]
      · have hlt : R < (Ideal.absNorm I : ℝ) := by
          by_contra hcon
          exact hI (by
            rw [hA]
            exact Finset.mem_filter.mpr
              ⟨DedekindZetaZeroFree.LargeSieve.mem_boundedNormIdeals.mpr (le_of_not_gt hcon), hbot⟩)
        simp [f, hbot, hlt]

theorem exists_scaled_ideal_series_tail_bound
    (F : Type*) [Field F] [NumberField F] (B : ℝ) (hB : 1 < B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (K : ℝ), 0 ≤ K → ∀ (φ : ℝ → ℂ),
        (∀ t : ℝ, 0 < t → ‖φ t‖ ≤ K * t ^ (-B)) →
        ∀ (u : ℝ), 0 < u →
          Summable (fun I : Ideal (𝓞 F) =>
            ‖if I = ⊥ then (0 : ℂ) else φ (u * (Ideal.absNorm I : ℝ))‖) ∧
          Summable (fun I : Ideal (𝓞 F) =>
            if I = ⊥ then (0 : ℂ) else φ (u * (Ideal.absNorm I : ℝ))) ∧
          (∑' I : Ideal (𝓞 F),
            ‖if I = ⊥ then (0 : ℂ) else φ (u * (Ideal.absNorm I : ℝ))‖) ≤
              C * K * u ^ (-B) ∧
          ∀ (R : ℝ), 1 ≤ R →
            Summable (fun I : Ideal (𝓞 F) =>
              if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ)
              then ‖φ (u * (Ideal.absNorm I : ℝ))‖ else 0) ∧
            Summable (fun I : Ideal (𝓞 F) =>
              if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ)
              then φ (u * (Ideal.absNorm I : ℝ)) else 0) ∧
            (∑' I : Ideal (𝓞 F),
              if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ)
              then ‖φ (u * (Ideal.absNorm I : ℝ))‖ else 0) ≤
                C * K * u ^ (-B) * R ^ (1 - B) ∧
            (∑' I : Ideal (𝓞 F),
              if I = ⊥ then (0 : ℂ) else φ (u * (Ideal.absNorm I : ℝ))) =
              (∑ I ∈ (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F R).filter (fun I => I ≠ ⊥),
                φ (u * (Ideal.absNorm I : ℝ))) +
              ∑' I : Ideal (𝓞 F),
                if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ)
                then φ (u * (Ideal.absNorm I : ℝ)) else 0 := by
  obtain ⟨B0, hB0nn, hB0bd⟩ := DedekindZetaZeroFree.LargeSieve.exists_ideal_inverse_power_tail_bound F B hB
  have hfull : Summable (fun I : Ideal (𝓞 F) =>
      if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-B)) :=
    DedekindZetaZeroFree.LargeSieve.summable_ideal_inverse_power F B hB
  refine ⟨max (∑' I : Ideal (𝓞 F),
      (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-B))) B0, ?_, ?_⟩
  · exact le_max_of_le_left
      (tsum_nonneg (fun I => by
        by_cases h : I = ⊥
        · simp [h]
        · rw [if_neg h]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · intro K hK φ hφ u hu
    have hKup : 0 ≤ K * u ^ (-B) := mul_nonneg hK (Real.rpow_nonneg hu.le (-B))
    have hmaj : Summable (fun I : Ideal (𝓞 F) =>
        K * u ^ (-B) * (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-B))) :=
      hfull.mul_left (K * u ^ (-B))
    have hmain := scaled_ideal_series_summable F B hB K hK φ hφ u hu
    refine ⟨hmain.1, hmain.2, ?_, ?_⟩
    · have h1 : (∑' I : Ideal (𝓞 F),
            ‖if I = ⊥ then (0 : ℂ) else φ (u * (Ideal.absNorm I : ℝ))‖)
          ≤ ∑' I : Ideal (𝓞 F),
              K * u ^ (-B) * (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-B)) :=
        Summable.tsum_le_tsum (fun I => norm_le_majorant hu hφ I) hmain.1 hmaj
      have h2 : (∑' I : Ideal (𝓞 F),
              K * u ^ (-B) * (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-B)))
          = (K * u ^ (-B)) * (∑' I : Ideal (𝓞 F),
              (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-B))) :=
        tsum_mul_left
      rw [h2] at h1
      have hCK : (∑' I : Ideal (𝓞 F),
            (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-B)))
          ≤ max (∑' I : Ideal (𝓞 F),
              (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-B))) B0 :=
        le_max_left _ _
      calc (∑' I : Ideal (𝓞 F),
              ‖if I = ⊥ then (0 : ℂ) else φ (u * (Ideal.absNorm I : ℝ))‖)
          ≤ (K * u ^ (-B)) * (∑' I : Ideal (𝓞 F),
              (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-B))) := h1
        _ ≤ (K * u ^ (-B)) * max (∑' I : Ideal (𝓞 F),
              (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-B))) B0 :=
              mul_le_mul_of_nonneg_left hCK hKup
        _ = max (∑' I : Ideal (𝓞 F),
              (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-B))) B0 *
              K * u ^ (-B) := by ring
    · intro R hR
      have hR0 : 0 ≤ R := by linarith
      have hRpow : 0 ≤ R ^ (1 - B) := Real.rpow_nonneg hR0 _
      have htail := scaled_ideal_tail_summable F B hB K hK φ hφ u hu R
      have hmajT : Summable (fun I : Ideal (𝓞 F) =>
          K * u ^ (-B) * (if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ)
            then (Ideal.absNorm I : ℝ) ^ (-B) else 0)) :=
        (summable_inverse_power_tail B hB R).mul_left (K * u ^ (-B))
      refine ⟨htail.1, htail.2, ?_,
        scaled_ideal_series_split F B hB K hK φ hφ u hu R⟩
      have h1 : (∑' I : Ideal (𝓞 F),
            (if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ)
             then ‖φ (u * (Ideal.absNorm I : ℝ))‖ else 0))
          ≤ ∑' I : Ideal (𝓞 F),
              K * u ^ (-B) * (if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ)
                then (Ideal.absNorm I : ℝ) ^ (-B) else 0) :=
        Summable.tsum_le_tsum
          (fun I => by rw [tail_norm_eq_norm_tail φ I]; exact norm_le_tail_majorant hu hφ I)
          htail.1 hmajT
      have h2 : (∑' I : Ideal (𝓞 F),
              K * u ^ (-B) * (if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ)
                then (Ideal.absNorm I : ℝ) ^ (-B) else 0))
          = (K * u ^ (-B)) * (∑' I : Ideal (𝓞 F),
              (if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ)
               then (Ideal.absNorm I : ℝ) ^ (-B) else 0)) :=
        tsum_mul_left
      rw [h2] at h1
      have hb := hB0bd R hR
      have hB0C : B0 ≤ max (∑' I : Ideal (𝓞 F),
          (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-B))) B0 := le_max_right _ _
      calc (∑' I : Ideal (𝓞 F),
              (if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ)
               then ‖φ (u * (Ideal.absNorm I : ℝ))‖ else 0))
          ≤ (K * u ^ (-B)) * (∑' I : Ideal (𝓞 F),
              (if I ≠ ⊥ ∧ R < (Ideal.absNorm I : ℝ)
               then (Ideal.absNorm I : ℝ) ^ (-B) else 0)) := h1
        _ ≤ (K * u ^ (-B)) * (B0 * R ^ (1 - B)) := mul_le_mul_of_nonneg_left hb hKup
        _ = (K * u ^ (-B) * R ^ (1 - B)) * B0 := by ring
        _ ≤ (K * u ^ (-B) * R ^ (1 - B)) * max (∑' I : Ideal (𝓞 F),
              (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-B))) B0 :=
              mul_le_mul_of_nonneg_left hB0C (mul_nonneg hKup hRpow)
        _ = max (∑' I : Ideal (𝓞 F),
              (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-B))) B0 *
              K * u ^ (-B) * R ^ (1 - B) := by ring

end DedekindZetaZeroFree.LargeSieve.PoissonTruncation

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.SigmaFourDyadicExpansion
section










noncomputable section
open scoped NumberField Classical ContDiff BigOperators
open UniqueFactorizationMonoid

namespace DedekindZetaZeroFree.LargeSieve.Bilinear

variable {F : Type} [Field F] [NumberField F]

def sigma4DyadicRows (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (K B : ℝ) : Finset (Ideal (𝓞 F)) :=
  (DedekindZetaZeroFree.LargeSieve.Sieve.paperShell F m B).filter (fun a => (Ideal.absNorm a : ℝ) ≤ K)

def sigma4Rho (j : Ideal (𝓞 F)) : ℝ :=
  ∏ p ∈ badPrimes j, (1 - 1 / (Ideal.absNorm p : ℝ))

theorem primeToSquarefreeKernel_eq_of_coprime (c I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (hcop : I ⊔ c = ⊤) :
    primeToSquarefreeKernel c I = DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel I := by
  classical
  haveI : Subsingleton (Ideal (𝓞 F))ˣ := ⟨fun u v => by
    refine Units.ext ?_
    rw [Ideal.isUnit_iff.mp u.isUnit, Ideal.isUnit_iff.mp v.isUnit]⟩
  set S : Finset (Ideal (𝓞 F)) :=
    (normalizedFactors I).toFinset.filter
      (fun p => (normalizedFactors I).count p % 2 = 1) with hSdef
  have hker : DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel I = ∏ p ∈ S, p := by
    rw [DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel, if_neg hI]
  have hmem : ∀ p ∈ S, p ∈ normalizedFactors I ∧ (normalizedFactors I).count p % 2 = 1 := by
    intro p hp
    rw [hSdef, Finset.mem_filter, Multiset.mem_toFinset] at hp
    exact hp
  have hprime : ∀ p ∈ S, Prime p := fun p hp =>
    prime_of_normalized_factor p (hmem p hp).1
  have hkerne : DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel I ≠ ⊥ := by
    rw [hker]
    exact Finset.prod_ne_zero_iff.mpr fun p hp => (hprime p hp).ne_zero
  have hnf : normalizedFactors (DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel I) = S.val := by
    rw [hker]
    simpa using (normalizedFactors_prod_of_prime (m := S.val)
      fun p hp => hprime p (by simpa using hp))
  have hsq : Squarefree (DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel I) := by
    rw [squarefree_iff_nodup_normalizedFactors hkerne, hnf]
    exact S.nodup
  have hdvd : DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel I ∣ I := by
    rw [dvd_iff_normalizedFactors_le_normalizedFactors hkerne hI, hnf]
    refine Multiset.le_iff_count.mpr fun p => ?_
    by_cases hp : p ∈ S
    · have h1 : Multiset.count p S.val = 1 := Multiset.count_eq_one_of_mem S.nodup hp
      have h2 : 1 ≤ Multiset.count p (normalizedFactors I) := by
        have := (hmem p hp).2
        omega
      omega
    · have h0 : Multiset.count p S.val = 0 :=
        Multiset.count_eq_zero.mpr fun hc => hp (by simpa using hc)
      omega
  have hrad : radical (DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel I) =
      DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel I := by
    have hass := radical_associated (hsq.isRadical) hkerne
    exact le_antisymm (Ideal.dvd_iff_le.mp hass.symm.dvd) (Ideal.dvd_iff_le.mp hass.dvd)
  have hfilter : ∀ p ∈ (normalizedFactors (DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel I)).toFinset,
      ¬ p ∣ c := by
    intro p hp
    have hpmem : p ∈ normalizedFactors (DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel I) :=
      Multiset.mem_toFinset.mp hp
    have hpprime : Prime p := prime_of_normalized_factor p hpmem
    have hpdvd : p ∣ DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel I := dvd_of_mem_normalizedFactors hpmem
    intro hpc
    have h1 : I ≤ p := Ideal.dvd_iff_le.mp (hpdvd.trans hdvd)
    have h2 : c ≤ p := Ideal.dvd_iff_le.mp hpc
    have h3 : (⊤ : Ideal (𝓞 F)) ≤ p := by rw [← hcop]; exact sup_le h1 h2
    have h4 : p = ⊤ := top_le_iff.mp h3
    exact hpprime.not_isUnit (Ideal.isUnit_iff.mpr h4)
  rw [primeToSquarefreeKernel, Finset.filter_true_of_mem hfilter]
  have : (∏ p ∈ (normalizedFactors (DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel I)).toFinset, p)
      = radical (DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel I) := by
    rw [radical, primeFactors]
    rfl
  rw [this, hrad]

end DedekindZetaZeroFree.LargeSieve.Bilinear

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.ReflectedSigmaFourBlocks
section







noncomputable section
open scoped NumberField Classical ContDiff BigOperators

namespace DedekindZetaZeroFree.LargeSieve.ReflectedSigma4

variable {F : Type} [Field F] [NumberField F]

def unitRows (c m : Ideal (𝓞 F)) (K : ℝ) : Finset (Ideal (𝓞 F)) :=
  ({⊤} : Finset (Ideal (𝓞 F))).filter
    (fun a => Squarefree a ∧ a ⊔ m = ⊤ ∧ Bilinear.sc c a ≤ K)

end DedekindZetaZeroFree.LargeSieve.ReflectedSigma4

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.ResiduePhases.ResidueTracePhases
section








open scoped NumberField Classical Valued
open NumberField IsDedekindDomain WithZero Multiplicative
noncomputable section
namespace DedekindZetaZeroFree.ResidueTrace
variable {F : Type} [Field F] [NumberField F]

def rationalPrimeBelow (v : HeightOneSpectrum (𝓞 F)) : Nat.Primes :=
  ⟨ringChar (𝓞 F ⧸ v.asIdeal), by
    letI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
    exact CharP.prime_ringChar _⟩
 instance instFactPrimeResidueTraceRationalPrimeBelow (v : HeightOneSpectrum (𝓞 F)) : Fact (rationalPrimeBelow v).1.Prime :=
  ⟨(rationalPrimeBelow v).2⟩

theorem existsUnique_baseEmbedding (v : HeightOneSpectrum (𝓞 F)) :
    ∃! ι : ℚ_[rationalPrimeBelow v] →+* v.adicCompletion F,
      Continuous ι ∧ ∀ q : ℚ, ι (q : ℚ_[rationalPrimeBelow v]) =
        algebraMap F (v.adicCompletion F) (algebraMap ℚ F q) := by
  exact ResidueTraceFactorProductFormula.existsUnique_rationalExtension v

def baseEmbedding (v : HeightOneSpectrum (𝓞 F)) :
    ℚ_[rationalPrimeBelow v] →+* v.adicCompletion F :=
  Classical.choose (existsUnique_baseEmbedding v)

theorem baseEmbedding_spec (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (baseEmbedding v) ∧ ∀ q : ℚ,
      baseEmbedding v (q : ℚ_[rationalPrimeBelow v]) =
        algebraMap F (v.adicCompletion F) (algebraMap ℚ F q) :=
  (Classical.choose_spec (existsUnique_baseEmbedding v)).1

def localTraceCharacter (v : HeightOneSpectrum (𝓞 F)) :
    AddChar (v.adicCompletion F) Circle := by
  letI := (baseEmbedding v).toAlgebra
  exact (rationalPadicCharacter (rationalPrimeBelow v)).compAddMonoidHom
    (Algebra.trace ℚ_[rationalPrimeBelow v] (v.adicCompletion F)).toAddMonoidHom

def IsSelfDual (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ z : v.adicCompletion F,
    (∀ o : v.adicCompletionIntegers F, localTraceCharacter v (z * (o : v.adicCompletion F)) = 1) ↔
      z ∈ v.adicCompletionIntegers F

theorem localTrace_finite (v : HeightOneSpectrum (𝓞 F)) :
    letI := (baseEmbedding v).toAlgebra
    Module.Finite ℚ_[rationalPrimeBelow v] (v.adicCompletion F) := by
  exact ResidueTraceFactorProductFormula.finite_rationalExtension v (baseEmbedding v)
    (baseEmbedding_spec v).1 (baseEmbedding_spec v).2

theorem continuous_localTraceCharacter (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (localTraceCharacter v : v.adicCompletion F → Circle) := by
  letI := (baseEmbedding v).toAlgebra
  letI := localTrace_finite v
  letI : ContinuousSMul ℚ_[rationalPrimeBelow v] (v.adicCompletion F) := by
    constructor
    change Continuous (fun x : ℚ_[rationalPrimeBelow v] × v.adicCompletion F =>
      baseEmbedding v x.1 * x.2)
    exact ((baseEmbedding_spec v).1.comp continuous_fst).mul continuous_snd
  exact (continuous_rationalPadicCharacter (rationalPrimeBelow v)).comp
    (Algebra.trace ℚ_[rationalPrimeBelow v] (v.adicCompletion F)).continuous_of_finiteDimensional

theorem diagonal_hasFiniteMulSupport (x : F) :
    Function.HasFiniteMulSupport (fun v : HeightOneSpectrum (𝓞 F) =>
      localTraceCharacter v (algebraMap F (v.adicCompletion F) x)) := by
  exact ResidueTraceFactorProductFormula.traceFactors_finiteSupport baseEmbedding
    (fun v => (baseEmbedding_spec v).1) (fun v => (baseEmbedding_spec v).2) x

theorem diagonal_product_formula (x : F) :
    (∏ w : InfinitePlace F, archTraceCharacter w (algebraMap F w.Completion x)) *
      (∏ᶠ v : HeightOneSpectrum (𝓞 F),
        localTraceCharacter v (algebraMap F (v.adicCompletion F) x)) = 1 := by
  exact ResidueTraceFactorProductFormula.traceFactors_product_formula baseEmbedding
    (fun v => (baseEmbedding_spec v).1) (fun v => (baseEmbedding_spec v).2)
    diagonal_hasFiniteMulSupport x
end DedekindZetaZeroFree.ResidueTrace
namespace DedekindZetaZeroFree.SArithmeticData
variable {F : Type} [Field F] [NumberField F]

def eS (A : SArithmeticData F) : AddChar (SLocalProduct F A.Sf) Circle where
  toFun x := (∏ w, archTraceCharacter w (x.1 w)) *
    ∏ v : A.Sf, ResidueTrace.localTraceCharacter v.1 (x.2 v)
  map_zero_eq_one' := by
    change (∏ w, archTraceCharacter w 0) * (∏ v : A.Sf, ResidueTrace.localTraceCharacter v.1 0) = 1
    simp
  map_add_eq_mul' := by
    intro x y
    change (∏ w, archTraceCharacter w (x.1 w + y.1 w)) *
      (∏ v : A.Sf, ResidueTrace.localTraceCharacter v.1 (x.2 v + y.2 v)) = _
    simp only [AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
    ac_rfl

def fieldTraceCharacter (A : SArithmeticData F) : AddChar F Circle :=
  A.eS.compAddMonoidHom (sLocalDiagonal F A.Sf).toAddMonoidHom

def ContainsTraceBadPlaces (A : SArithmeticData F) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), v ∉ A.Sf → ResidueTrace.IsSelfDual v

theorem eS_integer (A : SArithmeticData F) (hS : A.ContainsTraceBadPlaces)
    (r : A.R) : A.fieldTraceCharacter (r : F) = 1 := by
  have hout (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
      ResidueTrace.localTraceCharacter v (algebraMap F (v.adicCompletion F) (r : F)) = 1 := by
    have hr : algebraMap F (v.adicCompletion F) (r : F) ∈ v.adicCompletionIntegers F := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers,
        HeightOneSpectrum.algebraMap_adicCompletion]
      simp only [Function.comp_apply, Algebra.algebraMap_self]
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      exact Set.integer_valuation_le_one _ _ r hv
    have h := (hS v hv _).2 hr
    simpa using h (1 : v.adicCompletionIntegers F)
  have hprod := finprod_eq_prod_of_mulSupport_subset
    (fun v : HeightOneSpectrum (𝓞 F) =>
      ResidueTrace.localTraceCharacter v (algebraMap F (v.adicCompletion F) (r : F)))
    (s := A.Sf) (by
      intro v hv
      by_contra hn
      exact hv (hout v hn))
  have hglobal := ResidueTrace.diagonal_product_formula (r : F)
  rw [hprod] at hglobal
  change (∏ w : InfinitePlace F, archTraceCharacter w (algebraMap F w.Completion (r : F))) *
    (∏ v : A.Sf, ResidueTrace.localTraceCharacter v.1
      (algebraMap F (v.1.adicCompletion F) (r : F))) = 1
  have heq := Finset.prod_coe_sort A.Sf (fun v : HeightOneSpectrum (𝓞 F) =>
    ResidueTrace.localTraceCharacter v (algebraMap F (v.adicCompletion F) (r : F)))
  exact (congrArg (fun t : Circle =>
    (∏ w : InfinitePlace F, archTraceCharacter w (algebraMap F w.Completion (r : F))) * t)
    heq).trans hglobal

def dividedTraceCharacter (A : SArithmeticData F) (c : A.R) : AddChar A.R Circle :=
  A.fieldTraceCharacter.compAddMonoidHom
    ((LinearMap.mulRight F (c : F)⁻¹).toAddMonoidHom.comp A.R.val.toAddMonoidHom)

theorem dividedTraceCharacter_kernel (A : SArithmeticData F)
    (hS : A.ContainsTraceBadPlaces) (I : A.Exterior) (c : A.R)
    (hc : A.Generates I c) (x : A.R) (hx : x ∈ A.extendIdeal I) :
    A.dividedTraceCharacter c x = 1 := by
  rw [← hc.2] at hx
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  have hcF : (c : F) ≠ 0 := by
    exact_mod_cast hc.1
  change A.fieldTraceCharacter (((y : F) * (c : F)) * (c : F)⁻¹) = 1
  rw [mul_assoc, mul_inv_cancel₀ hcF, mul_one]
  exact A.eS_integer hS y

def residueTraceCharacter (A : SArithmeticData F) (hS : A.ContainsTraceBadPlaces)
    (I : A.Exterior) (c : A.R) (hc : A.Generates I c) :
    AddChar (A.R ⧸ A.extendIdeal I) Circle :=
  AddChar.toAddMonoidHomEquiv.symm <|
    QuotientAddGroup.lift (A.extendIdeal I).toAddSubgroup
      (A.dividedTraceCharacter c).toAddMonoidHom (by
        intro x hx
        change Additive.ofMul (A.dividedTraceCharacter c x) = 0
        rw [A.dividedTraceCharacter_kernel hS I c hc x hx]
        rfl)

theorem residueTraceCharacter_apply (A : SArithmeticData F)
    (hS : A.ContainsTraceBadPlaces) (I : A.Exterior) (c : A.R)
    (hc : A.Generates I c) (x : A.R) :
    A.residueTraceCharacter hS I c hc (Ideal.Quotient.mk (A.extendIdeal I) x) =
      A.fieldTraceCharacter ((x : F) / (c : F)) := by
  change A.fieldTraceCharacter ((x : F) * (c : F)⁻¹) = _
  rw [div_eq_mul_inv]

theorem residueTraceCharacter_prime_local (A : SArithmeticData F)
    (hS : A.ContainsTraceBadPlaces) (B : Subgroup A.V)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (p : A.R) (hp : A.Generates I p) (a : Fˣ)
    (hap : (a : F) = (p : F)) (ha : A.IsAllowed B a) (x : A.R) :
    A.residueTraceCharacter hS I p hp (Ideal.Quotient.mk (A.extendIdeal I) x) =
      ResidueTrace.localTraceCharacter v
        (algebraMap F (v.adicCompletion F) (-((x : F) / (p : F)))) := by
  have hv : v ∉ A.Sf := by
    intro hv
    have h := (A.exterior_iff ⟨I.val, I.property.1⟩).mp I.property.2 v hv
    rw [hIv, sup_idem] at h
    exact v.isPrime.ne_top h
  have hout (w : HeightOneSpectrum (𝓞 F)) (hw : w ∉ A.Sf) (hwv : w ≠ v) :
      ResidueTrace.localTraceCharacter w
        (algebraMap F (w.adicCompletion F) ((x : F) / (p : F))) = 1 := by
    have hnle : ¬ v.asIdeal ≤ w.asIdeal := by
      intro h
      have heq := (v.isPrime.isMaximal v.ne_bot).eq_of_le (w.isPrime.ne_top) h
      exact hwv (HeightOneSpectrum.ext heq.symm)
    obtain ⟨t, ht, htw⟩ := SetLike.not_le_iff_exists.mp hnle
    have htR : algebraMap (𝓞 F) A.R t ∈ Ideal.span {p} := by
      rw [hp.2]
      exact Ideal.mem_map_of_mem _ (hIv ▸ ht)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp htR
    have hmul : (t : F) = (y : F) * (p : F) := by
      exact (congrArg (fun z : A.R => (z : F)) hy).symm
    have htval := (w.valuation_eq_one_iff_notMem (K := F)).2 htw
    have hyp := Set.integer_valuation_le_one _ F y hw
    have hpp := Set.integer_valuation_le_one _ F p hw
    have hle : 1 ≤ w.valuation F (p : F) := by
      rw [← htval]
      change w.valuation F (t : F) ≤ _
      rw [hmul, map_mul]
      exact mul_le_of_le_one_left' hyp
    have hpval := le_antisymm hpp hle
    have hr : algebraMap F (w.adicCompletion F) ((x : F) / (p : F)) ∈
        w.adicCompletionIntegers F := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers,
        HeightOneSpectrum.algebraMap_adicCompletion]
      simp only [Function.comp_apply, Algebra.algebraMap_self]
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      change w.valuation F ((x : F) / (p : F)) ≤ 1
      rw [map_div₀, hpval, div_one]
      exact Set.integer_valuation_le_one _ _ x hw
    have h := (hS w hw _).2 hr
    simpa using h (1 : w.adicCompletionIntegers F)
  let f := fun w : HeightOneSpectrum (𝓞 F) => ResidueTrace.localTraceCharacter w
    (algebraMap F (w.adicCompletion F) ((x : F) / (p : F)))
  have hprod : (∏ᶠ w, f w) = f v * ∏ w ∈ A.Sf, f w := by
    rw [finprod_eq_prod_of_mulSupport_subset f (s := insert v A.Sf)]
    · exact Finset.prod_insert hv
    · intro w hw
      by_contra hn
      have hw' : w ∉ A.Sf := fun h => hn (Finset.mem_insert_of_mem h)
      have hwv : w ≠ v := by
        intro h
        subst w
        exact hn (Finset.mem_insert_self v A.Sf)
      exact hw (hout w hw' hwv)
  have hglobal := ResidueTrace.diagonal_product_formula ((x : F) / (p : F))
  rw [hprod] at hglobal
  rw [A.residueTraceCharacter_apply, map_neg, AddChar.map_neg_eq_inv]
  have heq := Finset.prod_coe_sort A.Sf f
  change (∏ w : InfinitePlace F, archTraceCharacter w
    (algebraMap F w.Completion ((x : F) / (p : F)))) * (∏ w : A.Sf, f w.1) = (f v)⁻¹
  rw [heq]
  apply (eq_inv_iff_mul_eq_one).2
  convert hglobal using 1 <;> ac_rfl

private theorem approximateLocalInteger (v : HeightOneSpectrum (𝓞 F)) (o : v.adicCompletionIntegers F)
    (ε : ℝ) (hε : 0 < ε) : ∃ r : 𝓞 F,
    dist (algebraMap (𝓞 F) (v.adicCompletion F) r) (o : v.adicCompletion F) < ε := by
  obtain ⟨y, hy⟩ := (v.denseRange_algebraMap F).exists_dist_lt
    (o : v.adicCompletion F) (lt_min hε zero_lt_one)
  have hxy : Valued.v ((o : v.adicCompletion F) - algebraMap F (v.adicCompletion F) y) < 1 := by
    rw [← Valued.toNormedField.norm_lt_one_iff]
    simpa only [dist_eq_norm] using (lt_of_lt_of_le hy (min_le_right _ _))
  have hyint : v.valuation F y ≤ 1 := by
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    change Valued.v (algebraMap F (v.adicCompletion F) y) ≤ 1
    rw [show algebraMap F (v.adicCompletion F) y =
      (o : v.adicCompletion F) - ((o : v.adicCompletion F) - algebraMap F (v.adicCompletion F) y) by ring]
    exact Valued.v.map_sub_le o.property hxy.le
  obtain ⟨z, hz0, hzε⟩ := NormedField.exists_norm_lt (v.adicCompletion F) hε
  have hz : z ≠ 0 := norm_pos_iff.mp hz0
  let γ : (ℤᵐ⁰)ˣ := Units.mk0 (Valued.v z) ((Valuation.ne_zero_iff (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)).2 hz)
  obtain ⟨r, hr⟩ := v.exists_valuation_sub_lt_of_integer hyint γ
  have hr' : ‖algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F r - y)‖ < ‖z‖ := by
    rw [Valued.toNormedField.norm_lt_iff]
    change Valued.v (↑(algebraMap (𝓞 F) F r - y) : v.adicCompletion F) < _
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hr
  refine ⟨r, ?_⟩
  have hr'' : dist (algebraMap (𝓞 F) (v.adicCompletion F) r)
      (algebraMap F (v.adicCompletion F) y) < ε := by
    rw [dist_eq_norm]
    rw [map_sub] at hr'
    exact hr'.trans hzε
  exact lt_of_le_of_lt (IsUltrametricDist.dist_triangle_max _ _ _) (max_lt hr''
    (by simpa [dist_comm] using (lt_of_lt_of_le hy (min_le_left _ _))))

theorem residueTraceCharacter_prime_ne_one (A : SArithmeticData F)
    (hS : A.ContainsTraceBadPlaces) (B : Subgroup A.V)
    (I : A.Exterior) (hI : I.val.IsPrime) (p : A.R) (hp : A.Generates I p)
    (a : Fˣ) (hap : (a : F) = (p : F)) (ha : A.IsAllowed B a) :
    A.residueTraceCharacter hS I p hp ≠ 1 := by
  let v : HeightOneSpectrum (𝓞 F) := ⟨I.val, hI, I.property.1⟩
  have hv : v ∉ A.Sf := by
    intro hv
    have h := (A.exterior_iff ⟨I.val, I.property.1⟩).mp I.property.2 v hv
    change I.val ⊔ I.val = ⊤ at h
    rw [sup_idem] at h
    exact hI.ne_top h
  let ι : A.R →+* v.adicCompletionIntegers F :=
    (algebraMap F (v.adicCompletion F)).comp A.R.val |>.codRestrict
      (v.adicCompletionIntegers F) (by
        intro r
        rw [HeightOneSpectrum.mem_adicCompletionIntegers]
        change Valued.v (algebraMap F (v.adicCompletion F) (r : F)) ≤ 1
        rw [HeightOneSpectrum.algebraMap_adicCompletion]
        simp only [Function.comp_apply, Algebra.algebraMap_self]
        change Valued.v (↑(r : F) : v.adicCompletion F) ≤ 1
        rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
        exact Set.integer_valuation_le_one _ _ r hv)
  have hpval : v.valuation F (p : F) < 1 := by
    have hle : A.extendIdeal I ≤ Ideal.comap ι (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro t ht
      change ι (algebraMap (𝓞 F) A.R t) ∈ IsLocalRing.maximalIdeal _
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
      change Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) t) ≠ 1
      change Valued.v (algebraMap F (v.adicCompletion F) (t : F)) ≠ 1
      rw [HeightOneSpectrum.algebraMap_adicCompletion]
      simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      exact ne_of_lt ((v.valuation_lt_one_iff_mem (K := F) t).2 ht)
    have hp' := hle (hp.2 ▸ Ideal.subset_span (Set.mem_singleton p))
    change ι p ∈ IsLocalRing.maximalIdeal _ at hp'
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one] at hp'
    have hpne : v.valuation F (p : F) ≠ 1 := by
      change Valued.v (algebraMap F (v.adicCompletion F) (p : F)) ≠ 1 at hp'
      simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] using hp'
    exact lt_of_le_of_ne (Set.integer_valuation_le_one _ _ p hv) hpne
  intro heq
  have hchar (r : 𝓞 F) : ResidueTrace.localTraceCharacter v
      (algebraMap F (v.adicCompletion F) (-((r : F) / (p : F)))) = 1 := by
    change ResidueTrace.localTraceCharacter v
      (algebraMap F (v.adicCompletion F) (-((algebraMap (𝓞 F) A.R r : F) / (p : F)))) = 1
    rw [← A.residueTraceCharacter_prime_local hS B I v rfl p hp a hap ha
      (algebraMap (𝓞 F) A.R r), heq]
    rfl
  let z := algebraMap F (v.adicCompletion F) (-(p : F)⁻¹)
  have hzchar (o : v.adicCompletionIntegers F) : ResidueTrace.localTraceCharacter v
      (z * (o : v.adicCompletion F)) = 1 := by
    let f : v.adicCompletion F → Circle := fun x => ResidueTrace.localTraceCharacter v (z * x)
    have hf : Continuous f := (ResidueTrace.continuous_localTraceCharacter v).comp
      (continuous_const.mul continuous_id)
    have ho : (o : v.adicCompletion F) ∈ closure (Set.range (algebraMap (𝓞 F) (v.adicCompletion F))) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨r, hr⟩ := approximateLocalInteger v o ε hε
      exact ⟨_, ⟨r, rfl⟩, by simpa [dist_comm] using hr⟩
    have hr (r : 𝓞 F) : f (algebraMap (𝓞 F) (v.adicCompletion F) r) = 1 := by
      change ResidueTrace.localTraceCharacter v
        (algebraMap F (v.adicCompletion F) (-(p : F)⁻¹) *
          algebraMap (𝓞 F) (v.adicCompletion F) r) = 1
      convert hchar r using 1
      simp only [map_neg, map_inv₀, map_div₀, div_eq_mul_inv, map_mul]
      change ResidueTrace.localTraceCharacter v
        (-(algebraMap F (v.adicCompletion F) (p : F))⁻¹ *
          algebraMap F (v.adicCompletion F) (r : F)) = _
      rw [neg_mul, mul_comm]
    exact closure_minimal (by rintro _ ⟨r, rfl⟩; exact hr r)
      (isClosed_eq hf continuous_const) ho
  have hzint := (hS v hv z).1 hzchar
  rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hzint
  change Valued.v (algebraMap F (v.adicCompletion F) (-(p : F)⁻¹)) ≤ 1 at hzint
  rw [HeightOneSpectrum.algebraMap_adicCompletion] at hzint
  simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation', map_neg, map_inv₀] at hzint
  rw [Valuation.map_neg, map_inv₀] at hzint
  have hpF : (p : F) ≠ 0 := by exact_mod_cast hp.1
  have hp0 : 0 < v.valuation F (p : F) := (Valuation.pos_iff (v.valuation F)).2 hpF
  exact (not_le_of_gt (one_lt_inv₀ hp0 |>.2 hpval)) hzint

theorem traceCharacter_isPrimitive_of_equiv {R R' : Type*} [CommRing R] [CommRing R']
    (e : R ≃+* R') (χ : AddChar R Circle) (ψ : AddChar R' Circle)
    (hψ : ψ.IsPrimitive) (hχ : ∀ x, χ x = ψ (e x)) : χ.IsPrimitive := by
  intro x hx htrivial
  have he : e x ≠ 0 := by simpa using hx
  apply hψ he
  apply AddChar.eq_one_iff.mpr
  intro y
  obtain ⟨y, rfl⟩ := e.surjective y
  have hh := congrArg (fun f : AddChar R Circle => f y) htrivial
  simp only [AddChar.mulShift_apply, AddChar.one_apply] at hh
  simpa [AddChar.mulShift_apply, hχ, map_mul] using hh

theorem residueTraceCharacter_squarefree_primitive (A : SArithmeticData F)
    (hS : A.ContainsTraceBadPlaces) (B : Subgroup A.V)
    (I : A.Exterior) (hI : Squarefree I.val) (c : A.R) (hc : A.Generates I c)
    (a : Fˣ) (hac : (a : F) = (c : F)) (ha : A.IsAllowed B a) :
    (A.residueTraceCharacter hS I c hc).IsPrimitive := by
  intro x hx heq
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hxI : x ∉ A.extendIdeal I := by
    intro hxmem
    exact hx (Ideal.Quotient.eq_zero_iff_mem.mpr hxmem)
  obtain ⟨y, hy⟩ := ResidueTraceFactorProductFormula.principalResidue_separation
    ResidueTrace.baseEmbedding
    (fun v => (ResidueTrace.baseEmbedding_spec v).1)
    (fun v => (ResidueTrace.baseEmbedding_spec v).2) A hS I c hc x hxI
  have h := congrArg (fun χ : AddChar (A.R ⧸ A.extendIdeal I) Circle =>
    χ (Ideal.Quotient.mk (A.extendIdeal I) y)) heq
  rw [AddChar.mulShift_apply, ← map_mul, A.residueTraceCharacter_apply] at h
  exact hy h

end DedekindZetaZeroFree.SArithmeticData

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.TraceCharacterConductors
section







open scoped NumberField Classical
open NumberField IsDedekindDomain LocalFieldTheory WithZero
open ValuationTheory.DiscreteValuationField
open scoped ValuativeRel nonZeroDivisors

namespace DedekindZetaZeroFree.ArithmeticContext
noncomputable section
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]

private theorem primeBelow_eq_adapter (v : HeightOneSpectrum (𝓞 F)) :
    ResidueTrace.rationalPrimeBelow v = PlaceTraceAdapter.prime F v := by
  apply Subtype.ext
  change ringChar (𝓞 F ⧸ v.asIdeal) = _
  apply CharP.ringChar_of_prime_eq_zero (PlaceTraceAdapter.prime F v).2
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have h : ((PlaceTraceAdapter.prime F v).1 : 𝓞 ℚ) ∈
      (PlaceTraceAdapter.rationalPlace F v).asIdeal := by
    have hgen := Rat.HeightOneSpectrum.natGenerator_dvd_iff
      (PlaceTraceAdapter.rationalPlace F v) (n := (PlaceTraceAdapter.prime F v).1)
    have hh := hgen.mp (dvd_refl _)
    rw [Ideal.mem_map_iff_of_surjective _ (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).surjective] at hh
    obtain ⟨x, hx, he⟩ := hh
    have he' : x = ((PlaceTraceAdapter.prime F v).1 : 𝓞 ℚ) :=
      (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).injective (by simpa using he)
    exact he' ▸ hx
  have h' : (algebraMap (𝓞 ℚ) (𝓞 F) ((PlaceTraceAdapter.prime F v).1 : 𝓞 ℚ)) ∈ v.asIdeal := h
  simpa using h'

private theorem character_eq_adapter (v : HeightOneSpectrum (𝓞 F)) :
    ResidueTrace.localTraceCharacter v = localFiniteCharacter F v := by
  letI (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
  have hp := primeBelow_eq_adapter v
  have hgeneral (p : Nat.Primes) (m : ℚ_[p] →+* v.adicCompletion F)
      (hmc : Continuous m)
      (hmq : ∀ q : ℚ, m (q : ℚ_[p]) =
        algebraMap F (v.adicCompletion F) (algebraMap ℚ F q))
      (hp : p = PlaceTraceAdapter.prime F v) :
      (letI := m.toAlgebra
       (rationalPadicCharacter p).compAddMonoidHom
        (Algebra.trace ℚ_[p] (v.adicCompletion F)).toAddMonoidHom) = localFiniteCharacter F v := by
    subst p
    have hmap : m = PlaceTraceAdapter.padicMap F v := by
      apply DFunLike.coe_injective
      apply (Padic.denseRange_ratCast (PlaceTraceAdapter.prime F v)).equalizer hmc
      · letI : Algebra ℚ ((PlaceTraceAdapter.rationalPlace F v).adicCompletion ℚ) :=
          HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
        exact (finitePlaceAdicCompletionMap_continuous ℚ F _ _).comp
          (Rat.HeightOneSpectrum.adicCompletion.padicEquiv (PlaceTraceAdapter.rationalPlace F v)).symm.continuous
      · funext q
        exact (hmq q).trans (by simp [PlaceTraceAdapter.padicMap, map_ratCast])
    subst m
    rfl
  exact hgeneral _ _ (ResidueTrace.baseEmbedding_spec v).1
    (ResidueTrace.baseEmbedding_spec v).2 hp

private theorem codifferent_eq_integers_of_good (v : HeightOneSpectrum (𝓞 F))
    (hv : ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 F)) :
    (localCodifferent F v : Set (v.adicCompletion F)) =
      (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
  rw [localCodifferent_eq_inverse_different, localDifferent_eq_top_of_not_dvd_different F v hv,
    IsLocalization.coeSubmodule_top]
  have hdiv : (1 : Submodule (LocalConductor.target F v).valuationSubring (v.adicCompletion F)) / 1 = 1 := by
    ext x
    rw [Submodule.mem_div_iff_forall_mul_mem]
    constructor
    · intro h
      simpa using h 1 (by simp)
    · intro h y hy
      simpa using Submodule.mul_mem_mul h hy
  rw [hdiv]
  ext x
  change x ∈ (1 : Submodule (LocalConductor.target F v).valuationSubring (v.adicCompletion F)) ↔ _
  rw [Submodule.mem_one]
  change (∃ z : (LocalConductor.target F v).valuationSubring, (z : v.adicCompletion F) = x) ↔ _
  rw [← LocalConductor.target_integerRing_eq F v]
  exact ⟨fun ⟨z, hz⟩ => hz ▸ z.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩

private theorem actual_selfDual_of_good (v : HeightOneSpectrum (𝓞 F))
    (hv : ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 F)) : ResidueTrace.IsSelfDual v := by
  intro x
  rw [character_eq_adapter]
  change (∀ o : v.adicCompletionIntegers F, localFiniteCharacter F v (x * o) = 1) ↔ _
  have hcod := codifferent_eq_integers_of_good v hv
  change (∀ o : v.adicCompletionIntegers F, localFiniteCharacter F v (x * o) = 1) ↔ x ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F))
  rw [← hcod]
  change (∀ o : v.adicCompletionIntegers F, localFiniteCharacter F v (x * o) = 1) ↔ x ∈ localCodifferent F v
  unfold localCodifferent
  rw [RamificationTheory.DiscreteValuationField.ValuedExtension.mem_codifferentSubmodule_iff_trace_mul_integral_of_finite_separable]
  have ha (a : v.adicCompletion F) : a ∈ (1 : Submodule (LocalConductor.target F v).valuationSubring (v.adicCompletion F)) ↔
      a ∈ v.adicCompletionIntegers F := by
    rw [Submodule.mem_one]
    change (∃ z : (LocalConductor.target F v).valuationSubring, (z : v.adicCompletion F) = a) ↔ a ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F))
    rw [← LocalConductor.target_integerRing_eq F v]
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.property, fun h => ⟨⟨a,h⟩,rfl⟩⟩
  have hb (t : ℚ_[PlaceTraceAdapter.prime F v]) :
      IsIntegral (LocalConductor.base F v).valuationSubring t ↔
        rationalPadicCharacter (PlaceTraceAdapter.prime F v) t = 1 := by
    rw [rationalPadicCharacter_eq_one_iff, IsIntegrallyClosed.isIntegral_iff]
    change (∃ z : (LocalConductor.base F v).valuationSubring, (z : ℚ_[PlaceTraceAdapter.prime F v]) = t) ↔ ∃ z : ℤ_[PlaceTraceAdapter.prime F v], (z : ℚ_[PlaceTraceAdapter.prime F v]) = t
    have hmem (z : ℚ_[PlaceTraceAdapter.prime F v]) : z ∈ (LocalConductor.base F v).valuation.valuationSubring ↔ ‖z‖ ≤ 1 := by
      change (LocalConductor.base F v).valuation z ≤ 1 ↔ _
      simp only [LocalConductor.base, localCompleteDVF_valuation_eq]
      exact LocalFieldTheory.Padic.integer_mem_iff_norm_le_one _ z
    exact ⟨fun ⟨z,hz⟩ => ⟨⟨z, (hmem z).mp z.property⟩,hz⟩,
      fun ⟨z,hz⟩ => ⟨⟨z, (hmem z).mpr z.property⟩,hz⟩⟩
  simp only [ha, hb]
  constructor
  · intro h a ha
    exact h ⟨a, ha⟩
  · intro h o
    exact h o o.property

theorem exists_trace_exclusion_set (F : Type) [Field F] [NumberField F] :
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ T → ResidueTrace.IsSelfDual v := by
  classical
  have hfin : {v : HeightOneSpectrum (𝓞 F) | v.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.Finite :=
    Ideal.finite_factors differentIdeal_ne_bot
  refine ⟨hfin.toFinset, ?_⟩
  intro v hv
  exact actual_selfDual_of_good v (by simpa only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] using hv)

end
end DedekindZetaZeroFree.ArithmeticContext

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.LocalUnitQuadraticIntegral
section







open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.ExteriorGauss
noncomputable section
variable {F : Type} [Field F] [NumberField F]

def rawCutoff (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)]
    (μ : MeasureTheory.Measure (v.adicCompletion F))
    (a : (v.adicCompletion F)ˣ) (n : ℕ) : ℂ :=
  (Real.sqrt ‖(2 : v.adicCompletion F) * (a : v.adicCompletion F)‖ : ℂ) *
    ∫ x in {x : v.adicCompletion F | ‖x‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ n},
      (ResidueTrace.localTraceCharacter v ((a : v.adicCompletion F) * x ^ 2) : ℂ) ∂μ

private theorem two_norm (v : HeightOneSpectrum (𝓞 F))
    (hgood : ¬ (ResidueTrace.rationalPrimeBelow v).val ∣ 6) :
    ‖(2 : v.adicCompletion F)‖ = 1 := by
  have hn : (2 : 𝓞 F) ∉ v.asIdeal := by
    intro h
    have hz : (2 : 𝓞 F ⧸ v.asIdeal) = 0 := by
      convert (Ideal.Quotient.eq_zero_iff_mem.mpr h) using 1
      exact (map_ofNat (Ideal.Quotient.mk v.asIdeal) 2).symm
    have hd : (ResidueTrace.rationalPrimeBelow v).val ∣ 2 := by
      exact (CharP.cast_eq_zero_iff (𝓞 F ⧸ v.asIdeal)
        (ringChar (𝓞 F ⧸ v.asIdeal)) 2).mp hz
    exact hgood (hd.trans (by decide))
  have h := (FinitePlace.norm_eq_one_iff_notMem F v (2 : 𝓞 F)).mpr hn
  have he : FinitePlace.embedding v (algebraMap (𝓞 F) F 2) = (2 : v.adicCompletion F) := by
    rw [map_ofNat, map_ofNat]
  rwa [he] at h

theorem unit_cutoff_eventually
    (v : HeightOneSpectrum (𝓞 F))
    (hgood : ¬ (ResidueTrace.rationalPrimeBelow v).val ∣ 6)
    (hzero : ResidueTrace.IsSelfDual v)
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (μ : MeasureTheory.Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1)
    (u : (v.adicCompletionIntegers F)ˣ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      rawCutoff v μ (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u) n = 1 := by
  let O := (v.adicCompletionIntegers F).toAddSubgroup
  let a : v.adicCompletion F := u
  let ψ := ResidueTrace.localTraceCharacter v
  have haO : a ∈ v.adicCompletionIntegers F := u.val.property
  have hainv : (a⁻¹) ∈ v.adicCompletionIntegers F := by
    have hi : ((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F).val = a⁻¹ := by
      change ↑↑(u⁻¹) = (↑↑u : v.adicCompletion F)⁻¹
      apply eq_inv_of_mul_eq_one_left
      exact congrArg (fun z : v.adicCompletionIntegers F => (z : v.adicCompletion F)) u.inv_val
    rw [← hi]
    exact (u⁻¹).val.property
  have ha : ‖a‖ = 1 := by
    have h1 := norm_le_one_of_mem_adicCompletionIntegers v haO
    have h2 := norm_le_one_of_mem_adicCompletionIntegers v hainv
    have hne : a ≠ 0 := by exact Units.ne_zero (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u)
    rw [norm_inv] at h2
    exact le_antisymm h1 ((inv_le_one₀ (norm_pos_iff.mpr hne)).mp h2)
  have htwo := two_norm v hgood
  have hO : (O : Set (v.adicCompletion F)) = Metric.closedBall 0 1 := by
    ext x
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact ⟨norm_le_one_of_mem_adicCompletionIntegers v,
      mem_adicCompletionIntegers_of_norm_le_one v⟩
  have hμO : μ (O : Set (v.adicCompletion F)) = 1 := hμ
  have hOc : IsCompact (O : Set (v.adicCompletion F)) := hO ▸ isCompact_closedBall 0 1
  have hq (x : v.adicCompletion F) (hx : x ∈ O) : ψ (a * x ^ 2) = 1 := by
    exact (hzero a).mpr haO ⟨x ^ 2, (v.adicCompletionIntegers F).pow_mem hx 2⟩
  apply Filter.Eventually.of_forall
  intro n
  let R : ℝ := (Ideal.absNorm v.asIdeal : ℝ) ^ n
  have hR : 1 ≤ R := one_le_pow₀ (by
    exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le)
  let U : AddSubgroup (v.adicCompletion F) :=
    { carrier := {x | ‖x‖ ≤ R}
      zero_mem' := by simpa using (zero_le_one.trans hR)
      add_mem' := fun hx hy => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
      neg_mem' := by intro x hx; simpa using hx }
  have hUc : IsCompact (U : Set (v.adicCompletion F)) := by
    change IsCompact {x : v.adicCompletion F | ‖x‖ ≤ R}
    simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : v.adicCompletion F) R
  have hOU : O ≤ U := fun x hx => (norm_le_one_of_mem_adicCompletionIntegers v hx).trans hR
  let f : v.adicCompletion F → ℂ := fun x => (ψ (a * x ^ 2) : ℂ)
  have hf : Continuous f := continuous_subtype_val.comp
    ((ResidueTrace.continuous_localTraceCharacter v).comp (by fun_prop))
  have hshift (h : v.adicCompletion F) (hh : h ∈ O) :
      (∫ x in (U : Set (v.adicCompletion F)), f (x + h) ∂μ) =
        ∫ x in (U : Set (v.adicCompletion F)), f x ∂μ := by
    have hm (x : v.adicCompletion F) : x + h ∈ U ↔ x ∈ U :=
      ⟨fun hx => by simpa using U.sub_mem hx (hOU hh), fun hx => U.add_mem hx (hOU hh)⟩
    have he : (fun x => (U : Set (v.adicCompletion F)).indicator f (x + h)) =
        (U : Set (v.adicCompletion F)).indicator (fun x => f (x + h)) := by
      funext x
      by_cases hx : x ∈ U <;> simp [Set.indicator, hx, hm x]
    have hi := integral_add_right_eq_self (μ := μ) ((U : Set (v.adicCompletion F)).indicator f) h
    rw [he, integral_indicator hUc.measurableSet, integral_indicator hUc.measurableSet] at hi
    exact hi
  have hphase (x h : v.adicCompletion F) (hh : h ∈ O) :
      f (x + h) = f x * (ψ ((2 * a * x) * h) : ℂ) := by
    have he : a * (x + h) ^ 2 = a * x ^ 2 + a * h ^ 2 + (2 * a * x) * h := by ring
    simp [f, he, AddChar.map_add_eq_mul, hq h hh]
  have horth (x : v.adicCompletion F) :
      (∫ h in (O : Set (v.adicCompletion F)), f (x + h) ∂μ) =
        (O : Set (v.adicCompletion F)).indicator f x := by
    let χ : AddChar (v.adicCompletion F) Circle := ψ.compAddMonoidHom
      (AddMonoidHom.mulLeft (2 * a * x))
    have hc : Continuous χ := (ResidueTrace.continuous_localTraceCharacter v).comp
      (continuous_const.mul continuous_id)
    have ht : (∀ h ∈ O, χ h = 1) ↔ x ∈ O := by
      have ht' : (∀ h ∈ O, χ h = 1) ↔ 2 * a * x ∈ O := by
        constructor
        · intro h
          exact (hzero (2 * a * x)).mp (fun o => h o o.property)
        · intro h t ht
          exact (hzero (2 * a * x)).mpr h ⟨t, ht⟩
      rw [ht']
      change 2 * a * x ∈ v.adicCompletionIntegers F ↔ x ∈ v.adicCompletionIntegers F
      constructor <;> intro hx
      · apply mem_adicCompletionIntegers_of_norm_le_one v
        have hn := norm_le_one_of_mem_adicCompletionIntegers v hx
        simpa [norm_mul, htwo, ha] using hn
      · apply mem_adicCompletionIntegers_of_norm_le_one v
        simpa [norm_mul, htwo, ha] using norm_le_one_of_mem_adicCompletionIntegers v hx
    rw [setIntegral_congr_fun hOc.measurableSet (fun h hh => hphase x h hh), integral_const_mul]
    change f x * (∫ h in (O : Set (v.adicCompletion F)), (χ h : ℂ) ∂μ) = _
    rw [(compactSubgroup_character_integral μ O hOc χ hc).2]
    by_cases hx : x ∈ O
    · rw [if_pos (ht.mpr hx), hμO, Set.indicator_of_mem hx]
      simp
    · rw [if_neg (mt ht.mp hx), Set.indicator_of_notMem hx, mul_zero]
  have hp : Integrable (fun p : v.adicCompletion F × v.adicCompletion F => f (p.1 + p.2))
      ((μ.restrict U).prod (μ.restrict O)) := by
    rw [Measure.prod_restrict]
    exact (hf.comp (continuous_fst.add continuous_snd)).continuousOn.integrableOn_compact (hUc.prod hOc)
  have havg := integral_integral_swap (f := fun x h => f (x + h)) hp
  have hi : (∫ x in (U : Set (v.adicCompletion F)), f x ∂μ) = 1 := by
    change (∫ x in (U : Set (v.adicCompletion F)), (∫ h in (O : Set (v.adicCompletion F)), f (x + h) ∂μ) ∂μ) =
      (∫ h in (O : Set (v.adicCompletion F)), (∫ x in (U : Set (v.adicCompletion F)), f (x + h) ∂μ) ∂μ) at havg
    simp_rw [horth] at havg
    rw [setIntegral_congr_fun hOc.measurableSet hshift, setIntegral_const] at havg
    rw [integral_indicator hOc.measurableSet, Measure.restrict_restrict hOc.measurableSet,
      Set.inter_eq_left.mpr hOU] at havg
    have hfi : (∫ x in (O : Set (v.adicCompletion F)), f x ∂μ) = 1 := by
      calc
        _ = ∫ _ in (O : Set (v.adicCompletion F)), (1 : ℂ) ∂μ :=
          setIntegral_congr_fun hOc.measurableSet (fun x hx => by simp [f, hq x hx])
        _ = 1 := by simp [setIntegral_const, Measure.real, hμO]
    simpa [Measure.real, hμO, hfi] using havg.symm
  change (Real.sqrt ‖2 * a‖ : ℂ) * (∫ x in (U : Set (v.adicCompletion F)), f x ∂μ) = 1
  simp [norm_mul, htwo, ha, hi]

end
end DedekindZetaZeroFree.ExteriorGauss

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.SexticChineseRemainderReciprocity
section







open scoped NumberField Classical nonZeroDivisors
open NumberField

namespace DedekindZetaZeroFree.SArithmeticData

noncomputable section
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]

def sexticExponent (j : ℤ) : ℕ := (j % 6).toNat

def sexticResiduePowerChar (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (j : ℤ) : MulChar (A.R ⧸ A.extendIdeal I) ℂ :=
  MulChar.ofUnitHom ((Units.map σ.toMonoidHom).comp (A.sexticResidueFamily I)) ^
    sexticExponent j

theorem exteriorResidue_card (A : SArithmeticData F) (I : A.Exterior) :
    Nat.card (A.R ⧸ A.extendIdeal I) = Ideal.absNorm I.val := by
  rw [← Nat.card_congr (ArithGaussCRT.exteriorQuotientEquiv A I).toEquiv]
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem exteriorResidue_finite (A : SArithmeticData F) (I : A.Exterior) :
    Finite (A.R ⧸ A.extendIdeal I) := by
  apply Nat.finite_of_card_ne_zero
  rw [A.exteriorResidue_card I]
  exact fun h => I.property.1 (Ideal.absNorm_eq_zero_iff.mp h)

def idealGauss (A : SArithmeticData F) (σ : F →+* ℂ)
    (hS : A.ContainsTraceBadPlaces) (I : A.Exterior) (a : A.R)
    (ha : A.Generates I a) (j : ℤ) : ℂ :=
  letI : Finite (A.R ⧸ A.extendIdeal I) := A.exteriorResidue_finite I
  letI : Fintype (A.R ⧸ A.extendIdeal I) := Fintype.ofFinite _
  (Real.sqrt (A.exteriorNorm I) : ℂ)⁻¹ *
    ∑ x : A.R ⧸ A.extendIdeal I,
      A.sexticResiduePowerChar σ I j x *
        (A.residueTraceCharacter hS I a ha x : ℂ)

theorem sexticResiduePowerChar_nonunit (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (j : ℤ) (x : A.R ⧸ A.extendIdeal I) (hx : ¬ IsUnit x) :
    A.sexticResiduePowerChar σ I j x = 0 := by
  exact MulChar.map_nonunit _ hx

theorem idealGauss_top (A : SArithmeticData F) (σ : F →+* ℂ)
    (hS : A.ContainsTraceBadPlaces) (I : A.Exterior) (hI : I.val = ⊤)
    (a : A.R) (ha : A.Generates I a) (j : ℤ) :
    A.idealGauss σ hS I a ha j = 1 := by
  have htop : A.extendIdeal I = ⊤ := by rw [extendIdeal, hI, Ideal.map_top]
  letI : Subsingleton (A.R ⧸ A.extendIdeal I) := Ideal.Quotient.subsingleton_iff.mpr htop
  letI : Finite (A.R ⧸ A.extendIdeal I) := A.exteriorResidue_finite I
  letI : Fintype (A.R ⧸ A.extendIdeal I) := Fintype.ofFinite _
  unfold idealGauss
  rw [Fintype.sum_subsingleton _ (1 : A.R ⧸ A.extendIdeal I)]
  simp only [exteriorNorm, idealNorm, hI, Ideal.absNorm_top, Nat.cast_one, Real.sqrt_one,
    Complex.ofReal_one, inv_one, one_mul, map_one]
  rw [Subsingleton.elim (1 : A.R ⧸ A.extendIdeal I) 0]
  simp

theorem idealGauss_sixth_unit_translate (A : SArithmeticData F) (σ : F →+* ℂ)
    (hS : A.ContainsTraceBadPlaces) (I : A.Exterior) (a : A.R)
    (ha : A.Generates I a) (u : A.U)
    (ha' : A.Generates I (a * (A.unitEquiv u : A.R) ^ 6)) (j : ℤ) :
    A.idealGauss σ hS I (a * (A.unitEquiv u : A.R) ^ 6) ha' j =
      A.idealGauss σ hS I a ha j := by
  letI : Finite (A.R ⧸ A.extendIdeal I) := A.exteriorResidue_finite I
  letI : Fintype (A.R ⧸ A.extendIdeal I) := Fintype.ofFinite _
  let v : (A.R ⧸ A.extendIdeal I)ˣ :=
    Units.map (Ideal.Quotient.mk (A.extendIdeal I)).toMonoidHom (A.unitEquiv u)
  have hv : A.sexticResiduePowerChar σ I j ((v ^ 6 : (A.R ⧸ A.extendIdeal I)ˣ) :
      A.R ⧸ A.extendIdeal I) = 1 := by
    unfold sexticResiduePowerChar
    rw [MulChar.pow_apply_coe, MulChar.ofUnitHom_coe]
    have h6 := congrArg (Units.map σ.toMonoidHom) (A.sexticResidueFamily_normalized.1 I v)
    simp only [map_pow, map_one] at h6
    have hval := congrArg Units.val h6
    simpa only [map_pow, MonoidHom.comp_apply, Units.val_pow_eq_pow_val, Units.val_one,
      one_pow] using congrArg (fun z : ℂˣ => (z : ℂ) ^ sexticExponent j) h6
  have hphase : ∀ x : A.R ⧸ A.extendIdeal I,
      A.residueTraceCharacter hS I (a * (A.unitEquiv u : A.R) ^ 6) ha'
        (x * ↑(v ^ 6)) = A.residueTraceCharacter hS I a ha x := by
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change A.residueTraceCharacter hS I (a * (A.unitEquiv u : A.R) ^ 6) ha'
      (Ideal.Quotient.mk (A.extendIdeal I) (r * (A.unitEquiv u : A.R) ^ 6)) = _
    rw [A.residueTraceCharacter_apply, A.residueTraceCharacter_apply]
    congr 1
    have huF : ((A.unitEquiv u : A.R) : F) ≠ 0 := by
      exact_mod_cast (A.unitEquiv u).ne_zero
    push_cast
    field_simp
  unfold idealGauss
  congr 1
  symm
  apply Fintype.sum_equiv (Units.mulRight (v ^ 6))
  intro x
  change _ = A.sexticResiduePowerChar σ I j (x * ↑(v ^ 6)) * _
  rw [map_mul, hv, mul_one]
  congr 1
  exact congrArg (fun z : Circle => (z : ℂ)) (hphase x).symm

theorem idealGauss_generator_independent (A : SArithmeticData F) (σ : F →+* ℂ)
    (hS : A.ContainsTraceBadPlaces) (I : A.Exterior) (a a' : A.R)
    (ha : A.Generates I a) (ha' : A.Generates I a')
    (hchange : ∃ u : A.U, a' = a * (A.unitEquiv u : A.R) ^ 6) (j : ℤ) :
    A.idealGauss σ hS I a' ha' j = A.idealGauss σ hS I a ha j := by
  obtain ⟨u, rfl⟩ := hchange
  exact A.idealGauss_sixth_unit_translate σ hS I a ha u ha' j

theorem idealGauss_allowed_generator_independent (A : SArithmeticData F)
    (σ : F →+* ℂ) (hS : A.ContainsTraceBadPlaces)
    (hCl : Subsingleton (ClassGroup A.R)) (H : A.V → A.V → Fˣ)
    (B : Subgroup A.V) (hB : A.IsSUnitIsotropicComplement H B)
    (I : A.Exterior) (a a' : A.R)
    (ha : A.Generates I a) (ha' : A.Generates I a') (ua ua' : Fˣ)
    (hua : (ua : F) = (a : F)) (hua' : (ua' : F) = (a' : F))
    (hallowed : A.IsAllowed B ua) (hallowed' : A.IsAllowed B ua') (j : ℤ) :
    A.idealGauss σ hS I a' ha' j = A.idealGauss σ hS I a ha j := by
  have hu : A.IsAllowedGenerator B (A.extendIdeal I : FractionalIdeal A.R⁰ F) ua := by
    refine ⟨?_, hallowed⟩
    rw [← ha.2, FractionalIdeal.coeIdeal_span_singleton, hua]
    rfl
  have hu' : A.IsAllowedGenerator B (A.extendIdeal I : FractionalIdeal A.R⁰ F) ua' := by
    refine ⟨?_, hallowed'⟩
    rw [← ha'.2, FractionalIdeal.coeIdeal_span_singleton, hua']
    rfl
  have h := A.allowed_generator_unique_mod_sixth hCl H B hB _ ua' ua hu' hu
  obtain ⟨ε, hε, heq⟩ := h
  let u : A.U := ⟨ε, hε⟩
  have hratio : ua' / ua = u.val ^ 6 := heq.symm
  apply A.idealGauss_generator_independent σ hS I a a' ha ha' _ j
  refine ⟨u, ?_⟩
  apply Subtype.ext
  have hval := congrArg Units.val hratio
  have hunit : ((A.unitEquiv u : A.R) : F) = (u.val : F) := by
    simp [unitEquiv, Set.unitEquivUnitsInteger]
  change (a' : F) = (a : F) * ((A.unitEquiv u : A.R) : F) ^ 6
  rw [hunit]
  simp only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, hua, hua'] at hval
  exact (div_eq_iff (by simpa [hua] using ua.ne_zero)).mp hval |>.trans (mul_comm _ _)

private theorem gaussCRT_char_base (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (x : A.R) :
    MulChar.ofUnitHom ((Units.map σ.toMonoidHom).comp (A.sexticResidueFamily I))
      (Ideal.Quotient.mk (A.extendIdeal I) x) = σ (A.sexticResidue I x) := by
  by_cases hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal I) x)
  · change _ = σ (MulChar.ofUnitHom (A.sexticResidueFamily I) _)
    rw [← hx.unit_spec, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
    rfl
  · rw [MulChar.map_nonunit _ hx]
    change 0 = σ (MulChar.ofUnitHom (A.sexticResidueFamily I) _)
    rw [MulChar.map_nonunit _ hx, map_zero]
private theorem gaussCRT_char_mul_modulus (A : SArithmeticData F) (σ : F →+* ℂ)
    (I J K : A.Exterior) (hK : K.val = I.val * J.val) (x : A.R)
    (hu : IsUnit (Ideal.Quotient.mk (A.extendIdeal K) x) ↔
      IsUnit (Ideal.Quotient.mk (A.extendIdeal I) x) ∧
      IsUnit (Ideal.Quotient.mk (A.extendIdeal J) x)) (j : ℤ) :
    A.sexticResiduePowerChar σ K j (Ideal.Quotient.mk (A.extendIdeal K) x) =
      A.sexticResiduePowerChar σ I j (Ideal.Quotient.mk (A.extendIdeal I) x) *
      A.sexticResiduePowerChar σ J j (Ideal.Quotient.mk (A.extendIdeal J) x) := by
  by_cases hn : sexticExponent j = 0
  · simp only [sexticResiduePowerChar, hn, pow_zero]
    by_cases hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal K) x)
    · have h := hu.mp hx
      rw [MulChar.one_apply hx, MulChar.one_apply h.1, MulChar.one_apply h.2, mul_one]
    · rw [MulChar.map_nonunit _ hx]
      have h := not_and_or.mp (mt hu.mpr hx)
      rcases h with h | h
      · rw [MulChar.map_nonunit _ h, zero_mul]
      · rw [MulChar.map_nonunit _ h, mul_zero]
  · simp only [sexticResiduePowerChar, MulChar.pow_apply' _ hn, gaussCRT_char_base]
    rw [show A.sexticResidue K x = A.sexticResidue I x * A.sexticResidue J x from
      A.sexticResidueFamily_normalized.2.2 I J K hK x, map_mul, mul_pow]
private theorem gaussCRT_char_unit (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (x : A.R) (hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal I) x))
    (j : ℤ) : A.sexticResiduePowerChar σ I j (Ideal.Quotient.mk (A.extendIdeal I) x) =
    σ (A.sexticResidue I x) ^ sexticExponent j := by
  unfold sexticResiduePowerChar
  rw [← hx.unit_spec, MulChar.pow_apply_coe]
  rw [hx.unit_spec, gaussCRT_char_base]

set_option maxHeartbeats 800000 in

theorem idealGauss_squarefree_crt (A : SArithmeticData F) (σ : F →+* ℂ)
    (hS : A.ContainsTraceBadPlaces) (I J K : A.Exterior)
    (hI : Squarefree I.val) (hJ : Squarefree J.val)
    (hcoprime : I.val ⊔ J.val = ⊤) (hK : K.val = I.val * J.val)
    (a b : A.R) (ha : A.Generates I a) (hb : A.Generates J b)
    (hab : A.Generates K (a * b)) (j : ℤ) :
    A.idealGauss σ hS K (a * b) hab j =
      σ (A.sexticResidue I b) ^ sexticExponent j *
      σ (A.sexticResidue J a) ^ sexticExponent j *
      A.idealGauss σ hS I a ha j * A.idealGauss σ hS J b hb j := by
  have hcop : IsCoprime (A.extendIdeal I) (A.extendIdeal J) := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    change Ideal.map (algebraMap (𝓞 F) A.R) I.val ⊔
      Ideal.map (algebraMap (𝓞 F) A.R) J.val = ⊤
    rw [← Ideal.map_sup, hcoprime, Ideal.map_top]
  have hmul : A.extendIdeal K = A.extendIdeal I * A.extendIdeal J := by
    simp only [extendIdeal, hK, Ideal.map_mul]
  let E := (Ideal.quotEquivOfEq hmul).trans
    (Ideal.quotientMulEquivQuotientProd (A.extendIdeal I) (A.extendIdeal J) hcop)
  have hE (x : A.R) : E (Ideal.Quotient.mk (A.extendIdeal K) x) =
      (Ideal.Quotient.mk (A.extendIdeal I) x, Ideal.Quotient.mk (A.extendIdeal J) x) := by
    rfl
  have haz : Ideal.Quotient.mk (A.extendIdeal I) a = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← ha.2]
    exact Ideal.subset_span (by simp)
  have hbz : Ideal.Quotient.mk (A.extendIdeal J) b = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← hb.2]
    exact Ideal.subset_span (by simp)
  have hu (x : A.R) : IsUnit (Ideal.Quotient.mk (A.extendIdeal K) x) ↔
      IsUnit (Ideal.Quotient.mk (A.extendIdeal I) x) ∧
      IsUnit (Ideal.Quotient.mk (A.extendIdeal J) x) := by
    rw [← @Prod.isUnit_iff _ _ _ _ (Ideal.Quotient.mk (A.extendIdeal I) x, Ideal.Quotient.mk (A.extendIdeal J) x)]
    rw [← hE]
    constructor
    · exact fun h => h.map E.toMonoidHom
    · intro h
      simpa using h.map E.symm.toMonoidHom
  have habcop : IsCoprime a b := by
    apply (Ideal.sup_eq_top_iff_isCoprime a b).mp
    rw [ha.2, hb.2]
    exact hcop.sup_eq
  obtain ⟨r, s, hrs⟩ := habcop
  have hub : IsUnit (Ideal.Quotient.mk (A.extendIdeal I) b) := by
    apply IsUnit.of_mul_eq_one (Ideal.Quotient.mk (A.extendIdeal I) s)
    have h := congrArg (Ideal.Quotient.mk (A.extendIdeal I)) hrs
    simpa [RingHom.map_add, RingHom.map_mul, haz, mul_comm] using h
  have hua : IsUnit (Ideal.Quotient.mk (A.extendIdeal J) a) := by
    apply IsUnit.of_mul_eq_one (Ideal.Quotient.mk (A.extendIdeal J) r)
    have h := congrArg (Ideal.Quotient.mk (A.extendIdeal J)) hrs
    simpa [RingHom.map_add, RingHom.map_mul, hbz, mul_comm] using h
  let e : ((A.R ⧸ A.extendIdeal I) × (A.R ⧸ A.extendIdeal J)) ≃
      (A.R ⧸ A.extendIdeal K) :=
    ((Units.mulLeft hub.unit).prodCongr (Units.mulLeft hua.unit)).trans E.symm.toEquiv
  have he (x y : A.R) :
      e (Ideal.Quotient.mk (A.extendIdeal I) x, Ideal.Quotient.mk (A.extendIdeal J) y) =
      Ideal.Quotient.mk (A.extendIdeal K) (b * x + a * y) := by
    apply E.injective
    change E (E.symm _) = E _
    rw [E.apply_symm_apply, hE]
    simp only [Equiv.prodCongr_apply, Units.mulLeft_apply, hub.unit_spec, hua.unit_spec,
      RingHom.map_add, RingHom.map_mul, haz, hbz, zero_mul, mul_zero, add_zero, zero_add]
    rfl
  have hphase (x y : A.R) :
      A.residueTraceCharacter hS K (a * b) hab
        (Ideal.Quotient.mk (A.extendIdeal K) (b * x + a * y)) =
      A.residueTraceCharacter hS I a ha (Ideal.Quotient.mk (A.extendIdeal I) x) *
      A.residueTraceCharacter hS J b hb (Ideal.Quotient.mk (A.extendIdeal J) y) := by
    rw [A.residueTraceCharacter_apply, A.residueTraceCharacter_apply,
      A.residueTraceCharacter_apply, ← AddChar.map_add_eq_mul]
    congr 1
    have haF : (a : F) ≠ 0 := by exact_mod_cast ha.1
    have hbF : (b : F) ≠ 0 := by exact_mod_cast hb.1
    push_cast
    field_simp
    <;> ring
  have hchar (x y : A.R) :
      A.sexticResiduePowerChar σ K j
        (Ideal.Quotient.mk (A.extendIdeal K) (b * x + a * y)) =
      (σ (A.sexticResidue I b) ^ sexticExponent j *
        A.sexticResiduePowerChar σ I j (Ideal.Quotient.mk (A.extendIdeal I) x)) *
      (σ (A.sexticResidue J a) ^ sexticExponent j *
        A.sexticResiduePowerChar σ J j (Ideal.Quotient.mk (A.extendIdeal J) y)) := by
    rw [gaussCRT_char_mul_modulus A σ I J K hK _ (hu _) j]
    simp only [RingHom.map_add, RingHom.map_mul, haz, hbz, zero_mul, mul_zero, add_zero, zero_add]
    rw [map_mul (A.sexticResiduePowerChar σ I j), map_mul (A.sexticResiduePowerChar σ J j),
      gaussCRT_char_unit A σ I b hub j, gaussCRT_char_unit A σ J a hua j]
  letI : Finite (A.R ⧸ A.extendIdeal I) := A.exteriorResidue_finite I
  letI : Finite (A.R ⧸ A.extendIdeal J) := A.exteriorResidue_finite J
  letI : Finite (A.R ⧸ A.extendIdeal K) := A.exteriorResidue_finite K
  letI : Fintype (A.R ⧸ A.extendIdeal I) := Fintype.ofFinite _
  letI : Fintype (A.R ⧸ A.extendIdeal J) := Fintype.ofFinite _
  letI : Fintype (A.R ⧸ A.extendIdeal K) := Fintype.ofFinite _
  have hsum : (∑ z : A.R ⧸ A.extendIdeal K,
      A.sexticResiduePowerChar σ K j z * (A.residueTraceCharacter hS K (a * b) hab z : ℂ)) =
      (σ (A.sexticResidue I b) ^ sexticExponent j *
        σ (A.sexticResidue J a) ^ sexticExponent j) *
      (∑ x : A.R ⧸ A.extendIdeal I,
        A.sexticResiduePowerChar σ I j x * (A.residueTraceCharacter hS I a ha x : ℂ)) *
      (∑ y : A.R ⧸ A.extendIdeal J,
        A.sexticResiduePowerChar σ J j y * (A.residueTraceCharacter hS J b hb y : ℂ)) := by
    rw [← Fintype.sum_equiv e (fun z =>
      (σ (A.sexticResidue I b) ^ sexticExponent j *
        σ (A.sexticResidue J a) ^ sexticExponent j) *
      (A.sexticResiduePowerChar σ I j z.1 * (A.residueTraceCharacter hS I a ha z.1 : ℂ)) *
      (A.sexticResiduePowerChar σ J j z.2 * (A.residueTraceCharacter hS J b hb z.2 : ℂ))) _ ?_]
    · simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    · intro z
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective z.1
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective z.2
      rcases z with ⟨z₁, z₂⟩
      dsimp at hx hy
      subst z₁ z₂
      rw [he, hchar, hphase, Circle.coe_mul]
      ring
  have hnorm : (Real.sqrt (A.exteriorNorm K) : ℂ) =
      (Real.sqrt (A.exteriorNorm I) : ℂ) * (Real.sqrt (A.exteriorNorm J) : ℂ) := by
    simp only [exteriorNorm, idealNorm, hK, map_mul, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]
  unfold idealGauss
  rw [hsum, hnorm, mul_inv]
  ring

end
end DedekindZetaZeroFree.SArithmeticData

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.Sextic.Reciprocity
section







open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.ArithmeticContext
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

open AlgebraicNumberTheory.PowerResidueSymbols
set_option backward.isDefEq.respectTransparency false

theorem actual_sextic_prime_integral_cft (A : SArithmeticData F)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hI : I.val = v.asIdeal)
    (hc : (Ideal.absNorm v.asIdeal).Coprime 6)
    (r : 𝓞 F) (hr : r ∉ v.asIdeal) :
    A.sexticResidue I (algebraMap (𝓞 F) A.R r) =
      algebraMap (𝓞 F) F
        ((primeIdealPowerResidueSymbol F v 6 A.primitive_sixth_root hc r hr).val : 𝓞 F) := by
  letI : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  letI : I.val.IsMaximal := hI ▸ v.isMaximal
  letI : Field (𝓞 F ⧸ I.val) := Ideal.Quotient.field I.val
  let E := ArithGaussCRT.exteriorQuotientEquiv A I
  let t := primeIdealPowerResidueSymbol F v 6 A.primitive_sixth_root hc r hr
  let u := Units.map E.toMonoidHom
    (Units.mk0 (Ideal.Quotient.mk I.val r) (by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, hI]; exact hr))
  have hu : (u : A.R ⧸ A.extendIdeal I) =
      Ideal.Quotient.mk (A.extendIdeal I) (algebraMap (𝓞 F) A.R r) :=
    ArithGaussCRT.exteriorQuotientEquiv_mk A I r
  obtain ⟨j, hj, hej, hred⟩ := A.sexticResidueFamily_normalized.2.1 I v hI u
  let z := A.primitive_zeta12.toInteger ^ 2
  have hp : IsPrimitiveRoot z 6 := A.primitive_zeta12.toInteger_isPrimitiveRoot.pow
    (by decide) (by decide : 12 = 2 * 6)
  obtain ⟨k, hk, hek⟩ := hp.eq_pow_of_pow_eq_one
    ((mem_rootsOfUnity' 6 t.val).mp t.property)
  have htred : Ideal.Quotient.mk v.asIdeal (t.val : 𝓞 F) =
      Ideal.Quotient.mk v.asIdeal r ^ ((Ideal.absNorm v.asIdeal - 1) / 6) := by
    have ht := rootsOfUnityReductionEquiv_primeIdealPowerResidueSymbol
      F v 6 A.primitive_sixth_root hc r hr
    have hh := congrArg (fun q : rootsOfUnity 6 (𝓞 F ⧸ v.asIdeal) =>
      (q.val : 𝓞 F ⧸ v.asIdeal)) ht
    change Ideal.Quotient.mk v.asIdeal (t.val : 𝓞 F) =
      Ideal.Quotient.mk v.asIdeal r ^ ((Fintype.card (𝓞 F ⧸ v.asIdeal) - 1) / 6) at hh
    simpa only [card_primeIdealResidueField] using hh
  have hcard : Nat.card (A.R ⧸ A.extendIdeal I) = Ideal.absNorm v.asIdeal := by
    rw [← hI, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact (Nat.card_congr E.toEquiv).symm
  have hredj : Ideal.Quotient.mk v.asIdeal (z ^ j) =
      Ideal.Quotient.mk v.asIdeal r ^ ((Ideal.absNorm v.asIdeal - 1) / 6) := by
    have hh := congrArg E.symm hred
    rw [hcard, hu] at hh
    rw [← ArithGaussCRT.exteriorQuotientEquiv_mk A I,
      ← ArithGaussCRT.exteriorQuotientEquiv_mk A I] at hh
    change E.symm (E (Ideal.Quotient.mk I.val (A.primitive_zeta12.toInteger ^ (2 * j)))) =
      E.symm (E (Ideal.Quotient.mk I.val r) ^ ((Ideal.absNorm v.asIdeal - 1) / 6)) at hh
    rw [E.symm.map_pow, E.symm_apply_apply, E.symm_apply_apply] at hh
    have hh' : Ideal.Quotient.mk v.asIdeal (A.primitive_zeta12.toInteger ^ (2 * j)) =
      Ideal.Quotient.mk v.asIdeal r ^ ((Ideal.absNorm v.asIdeal - 1) / 6) := hI ▸ hh
    simpa only [z, ← pow_mul] using hh'
  have hpq : IsPrimitiveRoot (Ideal.Quotient.mk v.asIdeal z) 6 :=
    hp.idealQuotient_mk (Ideal.absNorm_eq_one_iff.not.mpr v.isPrime.ne_top) hc
  have hjk : j = k := hpq.pow_inj hj hk (by
    rw [← map_pow, ← map_pow, hek]
    exact hredj.trans htred.symm)
  change MulChar.ofUnitHom (A.sexticResidueFamily I)
    (Ideal.Quotient.mk (A.extendIdeal I) (algebraMap (𝓞 F) A.R r)) = _
  rw [← hu, MulChar.ofUnitHom_coe, hej, ← hek, map_pow, map_pow]
  rw [← hjk]
  change A.zeta12 ^ (2 * j) = (algebraMap (𝓞 F) F A.primitive_zeta12.toInteger ^ 2) ^ j
  change A.zeta12 ^ (2 * j) = ((A.primitive_zeta12.toInteger : F) ^ 2) ^ j
  exact (pow_mul A.zeta12 2 j).trans
    (congrArg (fun x : F => (x ^ 2) ^ j) A.primitive_zeta12.coe_toInteger).symm

open GlobalClassFieldTheory.Reciprocity
open LocalFieldTheory.IsNonarchimedeanLocalField

theorem actual_sextic_local_integral_tame (A : SArithmeticData F)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hI : I.val = v.asIdeal)
    (hc : (Ideal.absNorm v.asIdeal).Coprime 6)
    (hv : v ∉ powerResidueExponentFinitePlaces F 6)
    (r : 𝓞 F) (hr : r ∉ v.asIdeal) (a : Fˣ) :
    ((A.actualLocalSymbol v 6 (Or.inr (Or.inr rfl))
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom
        (primeAvoidingIntegralFieldUnit F v r hr))).val : F) =
      A.sexticResidue I (algebraMap (𝓞 F) A.R r) ^
        (-finitePlaceNormalizedValuation F v a) := by
  have hd := A.actualLocalSymbol_diagonal v 6 (Or.inr (Or.inr rfl)) a
    (primeAvoidingIntegralFieldUnit F v r hr)
  have hd' := congrArg (fun z : rootsOfUnity 6 F => (z.val : F)) hd
  apply hd'.trans
  have hf := ClassFieldTheory.finitePlaceAdicHilbertPairingFamily_finiteFactor
    F 6 (by norm_num) (A.actualHilbert_roots 6 (Or.inr (Or.inr rfl))) v a
      (primeAvoidingIntegralFieldUnit F v r hr)
  change (((ClassFieldTheory.GlobalHilbertPairingFamily.finiteFactor F
    (A.actualRawHilbert 6 (Or.inr (Or.inr rfl)))
    (A.actualHilbert_roots 6 (Or.inr (Or.inr rfl))) v a
      (primeAvoidingIntegralFieldUnit F v r hr))⁻¹).val : F) = _
  have hf' := congrArg (fun z : rootsOfUnity 6 F => ((z⁻¹).val : F)) hf
  apply hf'.trans
  have hs := finitePlaceHilbertSymbol_skew F 6 (by norm_num)
    A.primitive_sixth_root v a (primeAvoidingIntegralFieldUnit F v r hr)
  have ht := finitePlaceHilbertSymbol_eq_primeIdealPowerResidueFactor_zpow F 6
    (by norm_num) A.primitive_sixth_root v hv hc r hr a
  have he := congrArg Inv.inv (hs.trans (congrArg Inv.inv ht))
  simp only [inv_inv] at he
  have he' := congrArg (fun z =>
    (((KummerTheory.nthRootsSubgroupEquivRootsOfUnity F 6) z).val : F)) he
  apply he'.trans
  rw [actual_sextic_prime_integral_cft A I v hI hc r hr]
  have hp := map_zpow (KummerTheory.nthRootsSubgroupEquivRootsOfUnity F 6)
    (integralRootsOfUnityToNthRoots F 6
      (AlgebraicNumberTheory.PowerResidueSymbols.primeIdealPowerResidueSymbol F v 6
        A.primitive_sixth_root hc r hr)) (-finitePlaceNormalizedValuation F v a)
  apply (congrArg (fun z : rootsOfUnity 6 F => (z.val : F)) hp).trans
  simp only [Subgroup.coe_zpow, Units.val_zpow_eq_zpow_val]
  rfl

theorem actual_sextic_local_sinteger_tame (A : SArithmeticData F)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hI : I.val = v.asIdeal)
    (hc : (Ideal.absNorm v.asIdeal).Coprime 6)
    (hv : v ∉ powerResidueExponentFinitePlaces F 6) (hvS : v ∉ A.Sf)
    (b : A.R) (ub : Fˣ) (hub : (ub : F) = (b : F))
    (hval : v.valuation F (ub : F) = 1) (a : Fˣ) :
    ((A.actualLocalSymbol v 6 (Or.inr (Or.inr rfl))
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom ub)).val : F) =
      A.sexticResidue I b ^ (-finitePlaceNormalizedValuation F v a) := by
  obtain ⟨n, d, hd⟩ := v.exists_primeCompl_mul_eq_of_integer (b : F) (b.property v hvS)
  have hdn : (d : 𝓞 F) ∉ v.asIdeal := d.property
  have hdv : v.valuation F ((d : 𝓞 F) : F) = 1 :=
    (v.valuation_eq_one_iff_notMem (K := F)).mpr hdn
  have hnv : v.valuation F (n : F) = 1 := by
    have hd' : (b : F) * ((d : 𝓞 F) : F) = (n : F) := hd
    rw [← hd', map_mul, ← hub, hval, hdv, one_mul]
  have hnn : n ∉ v.asIdeal := (v.valuation_eq_one_iff_notMem (K := F)).mp hnv
  let ud := primeAvoidingIntegralFieldUnit F v d hdn
  let un := primeAvoidingIntegralFieldUnit F v n hnn
  have hmul : ub * ud = un := by
    apply Units.ext
    change (ub : F) * ((d : 𝓞 F) : F) = (n : F)
    rw [hub]
    exact hd
  have hchars : A.sexticResidue I b *
      A.sexticResidue I (algebraMap (𝓞 F) A.R d) =
      A.sexticResidue I (algebraMap (𝓞 F) A.R n) := by
    have he : b * algebraMap (𝓞 F) A.R d = algebraMap (𝓞 F) A.R n := by
      apply Subtype.ext
      exact hd
    change MulChar.ofUnitHom (A.sexticResidueFamily I) (Ideal.Quotient.mk (A.extendIdeal I) b) *
      MulChar.ofUnitHom (A.sexticResidueFamily I) (Ideal.Quotient.mk (A.extendIdeal I) (algebraMap (𝓞 F) A.R d)) = _
    rw [← map_mul, ← map_mul, he]
    rfl
  have hbmul : A.actualLocalSymbol v 6 (Or.inr (Or.inr rfl))
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom un) =
    A.actualLocalSymbol v 6 (Or.inr (Or.inr rfl))
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom ub) *
    A.actualLocalSymbol v 6 (Or.inr (Or.inr rfl))
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom ud) := by
    rw [← hmul]
    simp only [SArithmeticData.actualLocalSymbol, map_mul]
  have he := congrArg (fun z : rootsOfUnity 6 F => (z.val : F)) hbmul
  have hnt := actual_sextic_local_integral_tame A I v hI hc hv n hnn a
  have hdt := actual_sextic_local_integral_tame A I v hI hc hv d hdn a
  change _ = _ * _ at he
  rw [hnt, hdt, ← hchars, mul_zpow] at he
  have hnzero : A.sexticResidue I (algebraMap (𝓞 F) A.R d) ≠ 0 := by
    rw [actual_sextic_prime_integral_cft A I v hI hc d hdn]
    exact (Units.map (algebraMap (𝓞 F) F).toMonoidHom
      (AlgebraicNumberTheory.PowerResidueSymbols.primeIdealPowerResidueSymbol F v 6
        A.primitive_sixth_root hc d hdn).val).ne_zero
  exact (mul_right_cancel₀ (zpow_ne_zero _ hnzero) he).symm

theorem actual_sextic_top (A : SArithmeticData F) (I : A.Exterior)
    (hI : I.val = ⊤) (x : A.R) : A.sexticResidue I x = 1 :=
  A.residueValue_top A.sexticResidueFamily I hI x

theorem actual_sextic_nonunit (A : SArithmeticData F) (I : A.Exterior) (x : A.R)
    (hx : ¬ IsUnit (Ideal.Quotient.mk (A.extendIdeal I) x)) :
    A.sexticResidue I x = 0 := MulChar.map_nonunit _ hx

open UniqueFactorizationMonoid

theorem actual_sextic_factorization (A : SArithmeticData F) (x : A.R)
    (f : Ideal (𝓞 F) → F)
    (hf : ∀ (P : A.Exterior) (v : HeightOneSpectrum (𝓞 F)),
      P.val = v.asIdeal → f P.val = A.sexticResidue P x)
    (I : A.Exterior) :
    A.sexticResidue I x = ((normalizedFactors I.val).map f).prod := by
  have hall : ∀ (a : Ideal (𝓞 F)) (J : A.Exterior), J.val = a →
      A.sexticResidue J x = ((normalizedFactors J.val).map f).prod := by
    intro a
    induction a using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
      intro J hJ
      exact (J.prop.1 hJ).elim
    | h₂ a ha =>
      intro J hJ
      have ht : J.val = ⊤ := hJ.trans (Ideal.isUnit_iff.mp ha)
      rw [actual_sextic_top A J ht, ht]
      rw [← Ideal.one_eq_top, normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]
    | h₃ a p ha hp ih =>
      intro J hJ
      have haS : a ⊔ A.cS = ⊤ := by
        apply top_unique
        rw [← J.prop.2]
        apply sup_le_sup_right
        rw [hJ]
        exact Ideal.mul_le_right
      have hpS : p ⊔ A.cS = ⊤ := by
        apply top_unique
        rw [← J.prop.2]
        apply sup_le_sup_right
        rw [hJ]
        exact Ideal.mul_le_left
      let Ia : A.Exterior := ⟨a, ha, haS⟩
      let Ip : A.Exterior := ⟨p, hp.ne_zero, hpS⟩
      have hmul := A.sexticResidueFamily_normalized.2.2 Ip Ia J hJ x
      change A.sexticResidue J x = A.sexticResidue Ip x * A.sexticResidue Ia x at hmul
      rw [hmul, ih Ia rfl, ← hf Ip (HeightOneSpectrum.ofPrime hp) rfl,
        hJ, normalizedFactors_mul hp.ne_zero ha]
      have hpone : normalizedFactors p = {p} := by
        simpa only [normalize_eq] using normalizedFactors_irreducible hp.irreducible
      rw [hpone]
      change f p * ((normalizedFactors a).map f).prod = _
      simp
  exact hall I.val I rfl

theorem actual_sextic_factorization_finprod (A : SArithmeticData F) (x : A.R)
    (g : HeightOneSpectrum (𝓞 F) → F)
    (hg : ∀ (P : A.Exterior) (v : HeightOneSpectrum (𝓞 F)),
      P.val = v.asIdeal → g v = A.sexticResidue P x)
    (I : A.Exterior) :
    A.sexticResidue I x = ∏ᶠ v : HeightOneSpectrum (𝓞 F),
      g v ^ idealPrimeExponent v.asIdeal I.val := by
  let f : Ideal (𝓞 F) → F := fun q => if h : q.IsPrime ∧ q ≠ ⊥ then
    g ⟨q, h.1, h.2⟩ else 1
  have hf : ∀ (P : A.Exterior) (v : HeightOneSpectrum (𝓞 F)),
      P.val = v.asIdeal → f P.val = A.sexticResidue P x := by
    intro P v hP
    have hq : P.val.IsPrime ∧ P.val ≠ ⊥ := ⟨hP ▸ v.isPrime, P.property.1⟩
    dsimp [f]
    rw [dif_pos hq]
    have he : (⟨P.val, hq.1, hq.2⟩ : HeightOneSpectrum (𝓞 F)) = v := by
      exact HeightOneSpectrum.ext hP
    rw [he]
    exact hg P v hP
  rw [actual_sextic_factorization A x f hf I, Multiset.prod_map_eq_finprod]
  let e : HeightOneSpectrum (𝓞 F) ↪ Ideal (𝓞 F) := ⟨fun v => v.asIdeal, by
    intro v w h
    exact HeightOneSpectrum.ext h⟩
  have he := finprod_emb_domain e (fun v => g v ^ idealPrimeExponent v.asIdeal I.val)
  apply Eq.trans _ he
  apply finprod_congr
  intro q
  by_cases hq : q ∈ Set.range e
  · obtain ⟨v, hv⟩ := hq
    subst q
    have hn : v.asIdeal.IsPrime ∧ v.asIdeal ≠ ⊥ := ⟨v.isPrime, v.ne_bot⟩
    change f v.asIdeal ^ (normalizedFactors I.val).count v.asIdeal = _
    rw [dif_pos (Set.mem_range_self v)]
    have hc := e.injective (Classical.choose_spec (Set.mem_range_self v))
    rw [hc]
    change (if h : v.asIdeal.IsPrime ∧ v.asIdeal ≠ ⊥ then
      g ⟨v.asIdeal, h.1, h.2⟩ else 1) ^ _ = _
    rw [dif_pos hn]
    rfl
  · have hn : ¬ (q.IsPrime ∧ q ≠ ⊥) := by
      intro h
      exact hq ⟨⟨q, h.1, h.2⟩, rfl⟩
    simp [f, hn, hq]

theorem actual_exterior_prime_outside (A : SArithmeticData F) (I : A.Exterior)
    (v : HeightOneSpectrum (𝓞 F)) (hI : I.val = v.asIdeal) : v ∉ A.Sf := by
  intro hv
  have h := (A.exterior_iff ⟨I.val, I.property.1⟩).mp I.property.2 v hv
  rw [hI, sup_idem] at h
  exact v.isPrime.ne_top h

theorem actual_outside_norm_coprime_six (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
    (Ideal.absNorm v.asIdeal).Coprime 6 := by
  letI : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨p,n,hn,hpI,hp,hq⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  rw [hq]
  apply Nat.Coprime.pow_left
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  apply hv
  obtain ⟨k,hk⟩ := hd
  apply A.above_six
  have hd' : (p : 𝓞 F) ∣ 6 := ⟨(k : 𝓞 F), by exact_mod_cast hk⟩
  exact Ideal.mem_of_dvd v.asIdeal hd' hpI

theorem actual_outside_exponent_support (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
    v ∉ powerResidueExponentFinitePlaces F 6 := by
  intro h
  rw [mem_powerResidueExponentFinitePlaces_iff, Ideal.dvd_iff_le] at h
  apply hv
  apply A.above_six
  exact (Ideal.span_singleton_le_iff_mem _).mp h

 def generatorBoundIdeal (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) (n : ℕ) : Ideal A.R where
  carrier := {a | v.valuation F (a : F) ≤ WithZero.exp (-(n : ℤ))}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change v.valuation F ((a : F) + (b : F)) ≤ _
    exact (ValuationClass.map_add_le_max _ _ _).trans (max_le ha hb)
  smul_mem' := by
    intro a b hb
    change v.valuation F ((a : F) * (b : F)) ≤ _
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (a.property v hv) zero_le).trans (by simpa using hb)

theorem actual_generator_valuation (A : SArithmeticData F)
    (I : A.Exterior) (r : A.R) (hr : A.Generates I r) (a : Fˣ) (ha : (a : F) = (r : F))
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
    v.valuation F (a : F) =
      WithZero.exp (-(idealPrimeExponent v.asIdeal I.val : ℤ)) := by
  classical
  let n := idealPrimeExponent v.asIdeal I.val
  have hdvd (k : ℕ) : v.asIdeal ^ k ∣ I.val ↔ k ≤ n := by
    rw [pow_dvd_iff_le_emultiplicity,
      UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v.irreducible I.property.1]
    simp [n, idealPrimeExponent]
  have hIn : I.val ≤ v.asIdeal ^ n := Ideal.dvd_iff_le.mp ((hdvd n).mpr le_rfl)
  have hnot : ¬ I.val ≤ v.asIdeal ^ (n + 1) := by
    rw [← Ideal.dvd_iff_le, hdvd]; omega
  have hmap : A.extendIdeal I ≤ generatorBoundIdeal A v hv n := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    change v.valuation F (b : F) ≤ WithZero.exp (-(n : ℤ))
    rw [v.valuation_of_algebraMap]
    exact (v.intValuation_le_pow_iff_mem b n).mpr (hIn hb)
  have hrv : v.valuation F (r : F) ≤ WithZero.exp (-(n : ℤ)) := by
    apply hmap
    rw [← hr.2]
    exact Ideal.subset_span (Set.mem_singleton r)
  obtain ⟨b, hb, hbn⟩ : ∃ b : 𝓞 F, b ∈ I.val ∧ b ∉ v.asIdeal ^ (n + 1) := by
    contrapose! hnot
    exact hnot
  have hbm : algebraMap (𝓞 F) A.R b ∈ Ideal.span ({r} : Set A.R) := by
    rw [hr.2]
    exact Ideal.mem_map_of_mem _ hb
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hbm
  have hbv : v.valuation F (b : F) ≤ v.valuation F (r : F) := by
    have hh := congrArg (fun t : A.R => (t : F)) hy
    change (b : F) = (r : F) * (y : F) at hh
    rw [hh, map_mul]
    exact (mul_le_mul_of_nonneg_left (y.property v hv) zero_le).trans (by simp)
  have hrv' : ¬ v.valuation F (r : F) ≤ WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by
    intro h
    apply hbn
    apply (v.intValuation_le_pow_iff_mem b (n + 1)).mp
    rw [← v.valuation_of_algebraMap (K := F)]
    exact hbv.trans h
  have hnz : v.valuation F (r : F) ≠ 0 := by
    rw [← ha]
    exact (Valuation.ne_zero_iff _).mpr a.ne_zero
  rw [← WithZero.exp_log hnz, WithZero.exp_le_exp] at hrv hrv'
  have he : WithZero.log (v.valuation F (r : F)) = -(n : ℤ) := by
    push_cast at hrv'
    omega
  rw [ha, ← WithZero.exp_log hnz, he]

private theorem cft_valuation_mul (v : HeightOneSpectrum (𝓞 F)) (a b : Fˣ) :
    finitePlaceNormalizedValuation F v (a*b) =
      finitePlaceNormalizedValuation F v a + finitePlaceNormalizedValuation F v b := by
  unfold finitePlaceNormalizedValuation finitePlaceHilbert_completionUnit
  simp only [map_mul]
  rw [valuationMap_ofMul_mul]

theorem actual_generator_cft_exponent (A : SArithmeticData F)
    (I : A.Exterior) (r : A.R) (hr : A.Generates I r) (a : Fˣ) (ha : (a : F) = (r : F))
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
    -finitePlaceNormalizedValuation F v a = (idealPrimeExponent v.asIdeal I.val : ℤ) := by
  obtain ⟨n,d,hd⟩ := v.exists_primeCompl_mul_eq_of_integer (r : F) (r.property v hv)
  have hdv : v.valuation F ((d : 𝓞 F) : F) = 1 :=
    (v.valuation_eq_one_iff_notMem (K := F)).mpr d.property
  have hn : n ≠ 0 := by
    intro hn
    have he : (a : F) * ((d : 𝓞 F) : F) = 0 := by simpa [ha, hn] using hd
    rcases mul_eq_zero.mp he with he | he
    · exact a.ne_zero he
    · have hz : v.valuation F ((d : 𝓞 F) : F) = 0 := by rw [he, map_zero]
      exact zero_ne_one (hz.symm.trans hdv)
  let un := nonzeroIntegralFieldUnit F n hn
  let ud := primeAvoidingIntegralFieldUnit F v d d.property
  have heU : a * ud = un := by
    apply Units.ext
    change (a : F) * ((d : 𝓞 F) : F) = (n : F)
    rw [ha]
    exact hd
  have heN := cft_valuation_mul v a ud
  rw [heU] at heN
  dsimp only [un, ud] at heN
  rw [finitePlaceNormalizedValuation_primeAvoidingIntegralFieldUnit] at heN
  have hd' : (r : F) * ((d : 𝓞 F) : F) = (n : F) := hd
  have hvn : v.valuation F (n : F) = v.valuation F (a : F) := by
    rw [← hd', map_mul, ← ha, hdv, mul_one]
  have hexp := actual_generator_valuation A I r hr a ha v hv
  have hexp' := intValuation_eq_exp_neg_idealPrimeMultiplicity F v n hn
  have hm : (AlgebraicNumberTheory.PowerResidueSymbols.idealPrimeMultiplicity F v (Ideal.span {n}) : ℤ) =
      (idealPrimeExponent v.asIdeal I.val : ℤ) := by
    apply neg_injective
    apply WithZero.exp_injective
    rw [← hexp', ← v.valuation_of_algebraMap (K := F)]
    exact hvn.trans hexp
  rw [finitePlaceNormalizedValuation_nonzeroIntegralFieldUnit] at heN
  have hdz : -(AlgebraicNumberTheory.PowerResidueSymbols.idealPrimeMultiplicity F v
      (Ideal.span {(d : 𝓞 F)}) : ℤ) = 0 := by
    apply WithZero.exp_injective
    rw [← intValuation_eq_exp_neg_idealPrimeMultiplicity F v d
      (by intro h; exact d.property (h ▸ Ideal.zero_mem _)), WithZero.exp_zero]
    rw [← v.valuation_of_algebraMap (K := F)]
    exact hdv
  rw [hm, hdz] at heN
  omega

theorem actual_generator_valuation_unit (A : SArithmeticData F)
    (J : A.Exterior) (b : A.R) (ub : Fˣ) (hb : A.Generates J b)
    (hub : (ub : F) = (b : F)) (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∉ A.Sf) (hnot : ¬ J.val ≤ v.asIdeal) :
    v.valuation F (ub : F) = 1 := by
  obtain ⟨t,ht,htv⟩ := SetLike.not_le_iff_exists.mp hnot
  have htR : algebraMap (𝓞 F) A.R t ∈ Ideal.span {b} := by
    rw [hb.2]
    exact Ideal.mem_map_of_mem _ ht
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp htR
  have he : (t : F) = (b : F) * (y : F) := congrArg (fun z : A.R => (z : F)) hy
  have htval : v.valuation F (t : F) = 1 := (v.valuation_eq_one_iff_notMem (K := F)).mpr htv
  rw [hub]
  apply le_antisymm (b.property v hv)
  rw [← htval, he, map_mul]
  exact (mul_le_mul_of_nonneg_left (y.property v hv) zero_le).trans (by simp)

open scoped nonZeroDivisors

private theorem normalized_int (v : HeightOneSpectrum (𝓞 F)) (n : 𝓞 F) (hn : n ≠ 0) :
    finitePlaceNormalizedValuation F v (nonzeroIntegralFieldUnit F n hn) =
      WithZero.log (v.valuation F (n : F)) := by
  rw [finitePlaceNormalizedValuation_nonzeroIntegralFieldUnit]
  have he := intValuation_eq_exp_neg_idealPrimeMultiplicity F v n hn
  have he' : v.valuation F (n : F) = _ := (v.valuation_of_algebraMap n).trans he
  rw [he', WithZero.log_exp]

theorem actual_cft_normalizedValuation_log (v : HeightOneSpectrum (𝓞 F)) (a : Fˣ) :
    finitePlaceNormalizedValuation F v a = WithZero.log (v.valuation F (a : F)) := by
  obtain ⟨n, d, hd⟩ := IsFractionRing.div_surjective (𝓞 F) (a : F)
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd.1
  have hn : n ≠ 0 := by
    intro h
    have hh := hd.2
    rw [h, map_zero, zero_div] at hh
    exact a.ne_zero hh.symm
  let un := nonzeroIntegralFieldUnit F n hn
  let ud := nonzeroIntegralFieldUnit F d hd0
  have ha : a = un / ud := by
    apply Units.ext
    rw [Units.val_div_eq_div_val]
    exact hd.2.symm
  have hvn : v.valuation F (n : F) ≠ 0 := by
    apply (Valuation.ne_zero_iff _).mpr
    exact (nonzeroIntegralFieldUnit F n hn).ne_zero
  have hvd : v.valuation F ((d : 𝓞 F) : F) ≠ 0 := by
    apply (Valuation.ne_zero_iff _).mpr
    exact (nonzeroIntegralFieldUnit F d hd0).ne_zero
  rw [ha]
  have hv : finitePlaceNormalizedValuation F v (un / ud) =
      finitePlaceNormalizedValuation F v un - finitePlaceNormalizedValuation F v ud := by
    unfold finitePlaceNormalizedValuation finitePlaceHilbert_completionUnit
    simp only [map_div]
    exact LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_ofMul_div _ _ _
  rw [hv, normalized_int v n hn, normalized_int v d hd0]
  rw [Units.val_div_eq_div_val]
  change _ = WithZero.log (v.valuation F ((n : F) / (d : F)))
  rw [map_div₀, WithZero.log_div hvn hvd]

 def factor (A : SArithmeticData F) (a b : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) : F :=
  ((A.actualLocalSymbol v 6 (Or.inr (Or.inr rfl))
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b)).val : F)
private theorem globalprod (A : SArithmeticData F) (a b : Fˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 F), factor A a b v) = 1 := by
  let g : rootsOfUnity 6 F →* F := (Units.coeHom F).comp (rootsOfUnity 6 F).subtype
  have hg : Function.Injective g := by
    intro x y h
    exact Subtype.ext (Units.ext h)
  have h := g.map_finprod_of_injective hg (fun v : HeightOneSpectrum (𝓞 F) =>
    A.actualLocalSymbol v 6 (Or.inr (Or.inr rfl))
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b))
  have hp := A.actualSextic_productFormula a b
  exact h.symm.trans ((congrArg g hp).trans (map_one g))
private theorem split_product (A : SArithmeticData F) (a b : Fˣ)
    (hf : (factor A a b).HasFiniteMulSupport) :
    ((A.H_S (A.diagonal a) (A.diagonal b)).val : F) *
      (∏ᶠ v : HeightOneSpectrum (𝓞 F), ∏ᶠ (_ : v ∉ (A.Sf : Set _)),
        factor A a b v) = 1 := by
  have hs : ((A.H_S (A.diagonal a) (A.diagonal b)).val : F) =
      ∏ᶠ v ∈ (A.Sf : Set _), factor A a b v := by
    rw [finprod_mem_coe_finset]
    have hsroot : A.H_S (A.diagonal a) (A.diagonal b) =
      ∏ v ∈ A.Sf, A.actualLocalSymbol v 6 (Or.inr (Or.inr rfl))
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b) :=
      Finset.prod_coe_sort A.Sf (fun v => A.actualLocalSymbol v 6 (Or.inr (Or.inr rfl))
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b))
    have hv := congrArg ((Units.coeHom F).comp (rootsOfUnity 6 F).subtype) hsroot
    have hm := map_prod ((Units.coeHom F).comp (rootsOfUnity 6 F).subtype)
      (fun v => A.actualLocalSymbol v 6 (Or.inr (Or.inr rfl))
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b)) A.Sf
    exact hv.trans hm
  rw [hs]
  have he := finprod_mem_mul_sdiff' (f := factor A a b)
    (s := (A.Sf : Set _)) (t := Set.univ) (Set.subset_univ _) (by rw [Set.univ_inter]; exact hf)
  rw [finprod_mem_univ] at he
  simpa only [Set.mem_diff, Set.mem_univ, true_and] using
    he.trans (globalprod A a b)

private theorem actual_factor_finiteSupport (A : SArithmeticData F) (a b : Fˣ) :
    (factor A a b).HasFiniteMulSupport := by
  open GlobalClassFieldTheory.Reciprocity in
  let S := powerResidueBadFinitePlaces F 6 a b
  apply Set.Finite.subset (Finset.finite_toSet S)
  intro v hv
  by_contra hn
  have hh := GlobalClassFieldTheory.Reciprocity.finitePlaceHilbertSymbol_eq_one_of_not_mem_powerResidueBadFinitePlaces
    F 6 (by norm_num) A.primitive_sixth_root a b v hn
  have hd := A.actualLocalSymbol_diagonal v 6 (Or.inr (Or.inr rfl)) a b
  have hf := ClassFieldTheory.finitePlaceAdicHilbertPairingFamily_finiteFactor
    F 6 (by norm_num) (A.actualHilbert_roots 6 (Or.inr (Or.inr rfl))) v a b
  have hf' : ClassFieldTheory.globalFinitePlaceHilbertSymbol F 6 (by norm_num)
    A.primitive_sixth_root v a b = 1 :=
      (congrArg (KummerTheory.nthRootsSubgroupEquivRootsOfUnity F 6) hh).trans (map_one _)
  have hz := hd.trans (congrArg Inv.inv (hf.trans hf'))
  apply hv
  exact (congrArg (fun z : rootsOfUnity 6 F => (z.val : F)) hz).trans (by rfl)

 theorem outside_exterior (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) : v.asIdeal ⊔ A.cS = ⊤ := by
  apply Ideal.sup_prod_eq_top
  intro w hw
  have hne : v ≠ w := fun he => hv (he ▸ hw)
  have hin : v.asIdeal ≠ w.asIdeal := fun he => hne (HeightOneSpectrum.ext he)
  exact Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal hin
 def primeValue (A : SArithmeticData F) (x : A.R) (v : HeightOneSpectrum (𝓞 F)) : F :=
  if hv : v ∉ A.Sf then A.sexticResidue ⟨v.asIdeal, v.ne_bot, outside_exterior A v hv⟩ x else 1
private theorem primeval (A : SArithmeticData F) (x : A.R)
    (P : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hP : P.val = v.asIdeal) :
    primeValue A x v = A.sexticResidue P x := by
  have hv := actual_exterior_prime_outside A P v hP
  rw [primeValue, dif_pos hv]
  congr 1
  exact Subtype.ext hP.symm
private theorem residue_prod (A : SArithmeticData F) (I : A.Exterior) (x : A.R) :
    A.sexticResidue I x = ∏ᶠ v : HeightOneSpectrum (𝓞 F),
      primeValue A x v ^ idealPrimeExponent v.asIdeal I.val :=
    actual_sextic_factorization_finprod A x (primeValue A x) (primeval A x) I
private theorem exponent_support (I : Ideal (𝓞 F)) :
    (fun v : HeightOneSpectrum (𝓞 F) => idealPrimeExponent v.asIdeal I).support.Finite := by
  have he : Function.Injective (fun v : HeightOneSpectrum (𝓞 F) => v.asIdeal) := by
    intro v w h
    exact HeightOneSpectrum.ext h
  have hf := (idealPrimeSupport I).finite_toSet.preimage he.injOn
  apply hf.subset
  intro v hv
  change v.asIdeal ∈ idealPrimeSupport I
  exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hv))
private theorem power_finite (A : SArithmeticData F) (I : A.Exterior) (x : A.R) :
    (fun v : HeightOneSpectrum (𝓞 F) =>
      primeValue A x v ^ idealPrimeExponent v.asIdeal I.val).HasFiniteMulSupport := by
  apply (exponent_support I.val).subset
  intro v hv
  change idealPrimeExponent v.asIdeal I.val ≠ 0
  intro h
  exact hv (by change primeValue A x v ^ idealPrimeExponent v.asIdeal I.val = 1; exact h ▸ pow_zero _)

private theorem coprime_wrapper (A : SArithmeticData F)
    (I J : A.Exterior) (a b : A.R) (ua ub : Fˣ)
    (hloc : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ A.Sf →
      factor A ua ub v = (primeValue A b v ^ idealPrimeExponent v.asIdeal I.val) *
        (primeValue A a v ^ idealPrimeExponent v.asIdeal J.val)⁻¹) :
    A.sexticResidue I b =
      (((A.H_S (A.diagonal ua) (A.diagonal ub))⁻¹ : Fˣ) : F) *
        A.sexticResidue J a := by
  have hglobal := split_product A ua ub (actual_factor_finiteSupport A ua ub)
  have hout : (∏ᶠ v : HeightOneSpectrum (𝓞 F), ∏ᶠ (_ : v ∉ (A.Sf : Set _)),
      factor A ua ub v) = A.sexticResidue I b * (A.sexticResidue J a)⁻¹ := by
    have he : (∏ᶠ v : HeightOneSpectrum (𝓞 F), ∏ᶠ (_ : v ∉ (A.Sf : Set _)),
        factor A ua ub v) = ∏ᶠ v : HeightOneSpectrum (𝓞 F),
          (primeValue A b v ^ idealPrimeExponent v.asIdeal I.val) *
            (primeValue A a v ^ idealPrimeExponent v.asIdeal J.val)⁻¹ := by
      apply finprod_congr
      intro v
      by_cases hv : v ∉ (A.Sf : Set _)
      · rw [finprod_eq_if, if_pos hv]
        exact hloc v hv
      · rw [finprod_eq_if, if_neg hv]
        have hin : v ∈ A.Sf := Classical.byContradiction hv
        simp [primeValue, hin]
    rw [he, finprod_mul_distrib (power_finite A I b) (power_finite A J a).fun_inv,
      finprod_inv_distrib, ← residue_prod A I b, ← residue_prod A J a]
  rw [hout] at hglobal
  have hJ : A.sexticResidue J a ≠ 0 := by
    intro hz
    rw [hz, inv_zero, mul_zero, mul_zero] at hglobal
    exact zero_ne_one hglobal
  have hHS : ((A.H_S (A.diagonal ua) (A.diagonal ub)).val : F) ≠ 0 :=
    (A.H_S (A.diagonal ua) (A.diagonal ub)).val.ne_zero
  rw [Units.val_inv_eq_inv_val]
  field_simp
  field_simp at hglobal
  linear_combination hglobal
private theorem sunit_wrapper (A : SArithmeticData F)
    (I : A.Exterior) (ua : Fˣ) (eps : A.U)
    (hloc : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ A.Sf →
      factor A ua eps.val v = primeValue A (A.unitEquiv eps : A.R) v ^
        idealPrimeExponent v.asIdeal I.val) :
    A.sexticResidue I (A.unitEquiv eps : A.R) =
      ((A.H_S (A.diagonal eps.val) (A.diagonal ua) : Fˣ) : F) := by
  have hglobal := split_product A ua eps.val (actual_factor_finiteSupport A ua eps.val)
  have hout : (∏ᶠ v : HeightOneSpectrum (𝓞 F), ∏ᶠ (_ : v ∉ (A.Sf : Set _)),
      factor A ua eps.val v) = A.sexticResidue I (A.unitEquiv eps : A.R) := by
    rw [residue_prod]
    apply finprod_congr
    intro v
    by_cases hv : v ∉ (A.Sf : Set _)
    · rw [finprod_eq_if, if_pos hv]
      exact hloc v hv
    · rw [finprod_eq_if, if_neg hv]
      have hin : v ∈ A.Sf := Classical.byContradiction hv
      simp [primeValue, hin]
  rw [hout] at hglobal
  have hHS : ((A.H_S (A.diagonal ua) (A.diagonal eps.val)).val : F) ≠ 0 :=
    (A.H_S (A.diagonal ua) (A.diagonal eps.val)).val.ne_zero
  have hs := A.H_S_skew (A.diagonal eps.val) (A.diagonal ua)
  have he := congrArg (fun z : rootsOfUnity 6 F => (z.val : F)) hs
  simp only [Subgroup.coe_inv, Units.val_inv_eq_inv_val] at he
  apply Eq.trans _ he.symm
  field_simp
  simpa only [mul_comm] using hglobal

theorem actual_sextic_sunit_symbol_of_cft_exponents (A : SArithmeticData F)
    (I : A.Exterior) (ua : Fˣ) (eps : A.U)
    (hexp : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ A.Sf →
      -finitePlaceNormalizedValuation F v ua = (idealPrimeExponent v.asIdeal I.val : ℤ)) :
    A.sexticResidue I (A.unitEquiv eps : A.R) =
      ((A.H_S (A.diagonal eps.val) (A.diagonal ua) : Fˣ) : F) := by
  apply sunit_wrapper
  intro v hv
  let P : A.Exterior := ⟨v.asIdeal, v.ne_bot, outside_exterior A v hv⟩
  have hval : v.valuation F (eps.val : F) = 1 := eps.property v hv
  have ht := actual_sextic_local_sinteger_tame A P v rfl
    (actual_outside_norm_coprime_six A v hv) (actual_outside_exponent_support A v hv)
    hv (A.unitEquiv eps : A.R) eps.val rfl hval ua
  rw [hexp v hv, zpow_natCast] at ht
  have hp : primeValue A (A.unitEquiv eps : A.R) v =
      A.sexticResidue P (A.unitEquiv eps : A.R) := by
    exact primeval A _ P v rfl
  exact ht.trans (congrArg (fun z => z ^ idealPrimeExponent v.asIdeal I.val) hp.symm)

private lemma generator_unit_of_exponent_zero (A : SArithmeticData F)
    (I : A.Exterior) (r : A.R) (hr : A.Generates I r) (a : Fˣ)
    (ha : (a : F) = (r : F)) (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf)
    (he : idealPrimeExponent v.asIdeal I.val = 0) : v.valuation F (a : F) = 1 := by
  have h := actual_generator_cft_exponent A I r hr a ha v hv
  rw [actual_cft_normalizedValuation_log, he, Nat.cast_zero] at h
  have hz : WithZero.log (v.valuation F (a : F)) = 0 := neg_eq_zero.mp h
  have hn : v.valuation F (a : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr a.ne_zero
  rw [← WithZero.exp_log hn, hz, WithZero.exp_zero]
private lemma coprime_exponents (A : SArithmeticData F) (I J : A.Exterior)
    (hcop : I.val ⊔ J.val = ⊤) (v : HeightOneSpectrum (𝓞 F)) :
    idealPrimeExponent v.asIdeal I.val = 0 ∨ idealPrimeExponent v.asIdeal J.val = 0 := by
  by_contra h
  push Not at h
  have hi : I.val ≤ v.asIdeal :=
    ((Ideal.mem_normalizedFactors_iff I.property.1).mp
      (Multiset.count_pos.mp (Nat.pos_of_ne_zero h.1))).2
  have hj : J.val ≤ v.asIdeal :=
    ((Ideal.mem_normalizedFactors_iff J.property.1).mp
      (Multiset.count_pos.mp (Nat.pos_of_ne_zero h.2))).2
  exact v.isPrime.ne_top (top_unique (hcop ▸ sup_le hi hj))
private theorem coprime_local (A : SArithmeticData F)
    (I J : A.Exterior) (a b : A.R) (ua ub : Fˣ)
    (ha : A.Generates I a) (hb : A.Generates J b)
    (hua : (ua : F) = (a : F)) (hub : (ub : F) = (b : F))
    (hcop : I.val ⊔ J.val = ⊤) (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
      factor A ua ub v = (primeValue A b v ^ idealPrimeExponent v.asIdeal I.val) *
        (primeValue A a v ^ idealPrimeExponent v.asIdeal J.val)⁻¹ := by
  let P : A.Exterior := ⟨v.asIdeal, v.ne_bot, outside_exterior A v hv⟩
  have hp (x : A.R) : primeValue A x v = A.sexticResidue P x := primeval A x P v rfl
  have hc := actual_outside_norm_coprime_six A v hv
  have hs := actual_outside_exponent_support A v hv
  rcases coprime_exponents A I J hcop v with hi | hj
  · have hvu := generator_unit_of_exponent_zero A I a ha ua hua v hv hi
    have ht := actual_sextic_local_sinteger_tame A P v rfl hc hs hv a ua hua hvu ub
    rw [actual_generator_cft_exponent A J b hb ub hub v hv, zpow_natCast] at ht
    have hsk := A.actualLocalHilbert_skew v 6 (Or.inr (Or.inr rfl))
      (QuotientGroup.mk' (powMonoidHom (α := (v.adicCompletion F)ˣ) 6).range
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom ua))
      (QuotientGroup.mk' (powMonoidHom (α := (v.adicCompletion F)ˣ) 6).range
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom ub))
    have hsk' := congrArg (fun z : rootsOfUnity 6 F => (z.val : F)) hsk
    simp only [Subgroup.coe_inv, Units.val_inv_eq_inv_val] at hsk'
    change factor A ua ub v = (factor A ub ua v)⁻¹ at hsk'
    rw [hsk', hi, pow_zero, one_mul, hp a]
    exact congrArg Inv.inv ht
  · have hvu := generator_unit_of_exponent_zero A J b hb ub hub v hv hj
    have ht := actual_sextic_local_sinteger_tame A P v rfl hc hs hv b ub hub hvu ua
    rw [actual_generator_cft_exponent A I a ha ua hua v hv, zpow_natCast] at ht
    rw [hj, pow_zero, inv_one, mul_one, hp b]
    exact ht

theorem actual_sextic_coprime_reciprocity (A : SArithmeticData F)
    (I J : A.Exterior) (a b : A.R) (ua ub : Fˣ)
    (ha : A.Generates I a) (hb : A.Generates J b)
    (hua : (ua : F) = (a : F)) (hub : (ub : F) = (b : F))
    (hcop : I.val ⊔ J.val = ⊤) :
    A.sexticResidue I b =
      (((A.H_S (A.diagonal ua) (A.diagonal ub))⁻¹ : Fˣ) : F) *
        A.sexticResidue J a := by
  apply coprime_wrapper
  intro v hv
  exact coprime_local A I J a b ua ub ha hb hua hub hcop v hv

theorem actual_sextic_sunit_symbol (A : SArithmeticData F)
    (I : A.Exterior) (a : A.R) (ua : Fˣ) (eps : A.U)
    (ha : A.Generates I a) (hua : (ua : F) = (a : F)) :
    A.sexticResidue I (A.unitEquiv eps : A.R) =
      ((A.H_S (A.diagonal eps.val) (A.diagonal ua) : Fˣ) : F) := by
  apply actual_sextic_sunit_symbol_of_cft_exponents
  intro v hv
  exact actual_generator_cft_exponent A I a ha ua hua v hv

end
end DedekindZetaZeroFree.ArithmeticContext

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.IdealIdelesAndLocalFactors
section







noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

namespace DedekindZetaZeroFree.RayClassBridge

variable (F : Type) [Field F] [NumberField F]

 theorem integral_orders_support_finite (I : Ideal (𝓞 F)) :
    (Function.support (fun v : HeightOneSpectrum (𝓞 F) =>
      FractionalIdeal.count F v
        (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F))).Finite := by
  have hf := FractionalIdeal.finite_factors
    (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
  rw [Filter.eventually_cofinite] at hf
  exact hf

def integralIdealOrders (I : Ideal (𝓞 F)) :
    HeightOneSpectrum (𝓞 F) →₀ ℤ :=
  Finsupp.ofSupportFinite
    (fun v => FractionalIdeal.count F v
      (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F))
    (integral_orders_support_finite F I)

def idealIdele (I : Ideal (𝓞 F)) (_hI : I ≠ ⊥) : IdeleGroup F :=
  ∏ v ∈ (integralIdealOrders F I).support,
    IdeleGroup.finitePrimeIdele v ^ (integralIdealOrders F I v)

private theorem order_eq_count (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (v : HeightOneSpectrum (𝓞 F)) :
    integralIdealOrders F I v =
      ((Associates.mk v.asIdeal).count (Associates.mk I).factors : ℤ) := by
  exact FractionalIdeal.count_coe F v hI

private theorem support_le_ideal (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ (integralIdealOrders F I).support) :
    I ≤ v.asIdeal := by
  have hn := Finsupp.mem_support_iff.mp hv
  rw [order_eq_count F I hI v, Int.natCast_ne_zero] at hn
  exact Ideal.dvd_iff_le.mp ((Associates.count_ne_zero_iff_dvd hI v.irreducible).mp hn)

private theorem support_not_dvd_modulus (𝔪 I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (hcop : I ⊔ 𝔪 = ⊤) (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∈ (integralIdealOrders F I).support) : ¬ 𝔪 ≤ v.asIdeal := by
  intro hm
  have hh := sup_le (support_le_ideal F I hI v hv) hm
  rw [hcop] at hh
  exact v.isMaximal.ne_top (top_unique hh)

 def coefficientHom (𝔪 : Ideal (𝓞 F)) (η : RayClassCharacter F 𝔪) :
    Ideal (𝓞 F) →* ℂ where
  toFun := η
  map_one' := by simpa only [Ideal.one_eq_top] using η.map_top'
  map_mul' := η.map_mul'

private theorem ideal_factorization (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    (∏ v ∈ (integralIdealOrders F I).support,
      v.asIdeal ^ (integralIdealOrders F I v).toNat) = I := by
  have hfac := Ideal.finprod_heightOneSpectrum_factorization hI
  rw [finprod_eq_finsetProd_of_mulSupport_subset
    (fun v : HeightOneSpectrum (𝓞 F) => v.maxPowDividing I)] at hfac
  · convert hfac using 1
    apply Finset.prod_congr rfl
    intro v hv
    simp [order_eq_count F I hI v, HeightOneSpectrum.maxPowDividing]
  · intro v hv
    apply Finsupp.mem_support_iff.mpr
    intro hz
    have : v.maxPowDividing I = 1 := by
      simp [HeightOneSpectrum.maxPowDividing, order_eq_count F I hI v,
        Int.natCast_eq_zero.mp (by simpa [order_eq_count F I hI v] using hz)]
    exact hv this

theorem ideleClassCharacter_idealIdele
    (hcomplex : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ 𝔪 = ⊤) :
    (ideleClassCharacter F hcomplex 𝔪 h𝔪 η
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
        (idealIdele F I hI)) : ℂ) = η I := by
  have heq : ∀ v ∈ (integralIdealOrders F I).support,
      (ideleClassCharacter F hcomplex 𝔪 h𝔪 η
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
          (IdeleGroup.finitePrimeIdele v)) : ℂ) = η v.asIdeal := by
    intro v hv
    apply ideleClassCharacter_finitePrimeIdele F hcomplex 𝔪 h𝔪 η v
    have hnd := support_not_dvd_modulus F 𝔪 I hI hcop v hv
    simpa only [← Finset.mem_coe, narrowIdealModulus_support,
      Set.mem_setOf_eq] using hnd
  calc
    (ideleClassCharacter F hcomplex 𝔪 h𝔪 η
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
          (idealIdele F I hI)) : ℂ) =
      ∏ v ∈ (integralIdealOrders F I).support,
        (ideleClassCharacter F hcomplex 𝔪 h𝔪 η
          (QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
            (IdeleGroup.finitePrimeIdele v)) : ℂ) ^
          (integralIdealOrders F I v).toNat := by
      rw [idealIdele, map_prod, map_prod]
      simp only [map_zpow]
      change (Units.coeHom ℂ) (∏ v ∈ (integralIdealOrders F I).support,
          ideleClassCharacter F hcomplex 𝔪 h𝔪 η
            (QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
              (IdeleGroup.finitePrimeIdele v)) ^ (integralIdealOrders F I v)) = _
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro v hv
      have hn : 0 ≤ integralIdealOrders F I v :=
        FractionalIdeal.count_coe_nonneg F v I
      rw [map_zpow, ← zpow_natCast, Int.toNat_of_nonneg hn]
      rfl
    _ = ∏ v ∈ (integralIdealOrders F I).support,
        η v.asIdeal ^ (integralIdealOrders F I v).toNat := by
      apply Finset.prod_congr rfl
      intro v hv
      rw [heq v hv]
    _ = η I := by
      conv_rhs => rw [← ideal_factorization F I hI]
      change (∏ v ∈ (integralIdealOrders F I).support,
        (coefficientHom F 𝔪 η) v.asIdeal ^ (integralIdealOrders F I v).toNat) =
        (coefficientHom F 𝔪 η) (∏ v ∈ (integralIdealOrders F I).support,
          v.asIdeal ^ (integralIdealOrders F I v).toNat)
      simp

end DedekindZetaZeroFree.RayClassBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.PrimitiveLocalMinimality
section









open scoped NumberField Classical
open NumberField IsDedekindDomain

set_option maxHeartbeats 2000000

noncomputable section
namespace DedekindZetaZeroFree.PrimitiveRay

variable {F : Type} [Field F] [NumberField F]

private theorem M_eq_narrow (hc : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) : M F m hm = RayClassBridge.narrowIdealModulus F m hm := by
  letI : IsEmpty (ClassFieldTheory.RayClassRealPlace F) :=
    ⟨fun v => (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr (hc.isComplex v.val)) v.property⟩
  apply ClassFieldTheory.RayClassModulus.ext
  · rfl
  · simp [M_infinitePart, RayClassBridge.narrowIdealModulus_infinitePart]
private theorem CRT_iff (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) (u : (v.adicCompletion F)ˣ) :
    CRTLocalHigherUnits F v k u ↔ u ∈ ClassFieldTheory.rayLocalHigherUnitGroup v k := by
  rw [ClassFieldTheory.mem_rayLocalHigherUnitGroup_iff]
  rfl
private theorem principal_formula (hc : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (χ : RayClassCharacter F m)
    (α : 𝓞 F) (hα : α ≠ 0) (hcop : Ideal.span {α} ⊔ m = ⊤) :
    χ (Ideal.span {α}) =
      (((∏ v ∈ (M F m hm).finitePart.support,
        RayClassBridge.ideleClassCharacter F hc m hm χ
          (IdeleGroup.finitePlaceIdeleClass v (CRTIntegralLocalUnit F v α hα))) : ℂˣ) : ℂ)⁻¹ := by
  have hI : Ideal.span {α} ≠ ⊥ := by simpa only [ne_eq, Ideal.span_singleton_eq_bot] using hα
  let ρ : ClassFieldTheory.RayClassGroup (M F m hm) →* ℂˣ :=
    (M_eq_narrow hc m hm).symm ▸ RayClassBridge.rayCharacter F hc m hm χ
  have transEval (N N' : ClassFieldTheory.RayClassModulus F) (h : N = N')
      (r : ClassFieldTheory.RayClassGroup N' →* ℂˣ)
      (I : ClassFieldTheory.NumberFieldFractionalIdealGroup F)
      (hp : I ∈ ClassFieldTheory.rayClassPrimeToIdeals N)
      (hp' : I ∈ ClassFieldTheory.rayClassPrimeToIdeals N') :
      (h.symm ▸ r) (QuotientGroup.mk ⟨I, hp⟩) = r (QuotientGroup.mk ⟨I, hp'⟩) := by
    subst N'; rfl
  have transLocal (N N' : ClassFieldTheory.RayClassModulus F) (h : N = N')
      (r : ClassFieldTheory.RayClassGroup N' →* ℂˣ)
      (c : IdeleClassGroup F) :
      (h.symm ▸ r) ((ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele F N).symm
        (QuotientGroup.mk' (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal F N).congruenceSubgroup c)) =
      r ((ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele F N').symm
        (QuotientGroup.mk' (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal F N').congruenceSubgroup c)) := by
    subst N'; rfl
  have heval : (ρ (frozenPrincipalRayClass F m hm α hα hcop) : ℂ) = χ (Ideal.span {α}) := by
    change (↑(( (M_eq_narrow hc m hm).symm ▸ RayClassBridge.rayCharacter F hc m hm χ)
      (QuotientGroup.mk (frozenIntegralPrimeTo F m hm (Ideal.span {α}) _ hcop))) : ℂ) = _
    exact (congrArg (fun x : ℂˣ => (x : ℂ))
      (transEval _ _ (M_eq_narrow hc m hm) _ _
        (frozenIntegralPrimeTo F m hm (Ideal.span {α}) hI hcop).property
        ((RayClassBridge.integralUnit_mem_primeTo_iff F m hm _ hI).mpr hcop))).trans
      (RayClassBridge.rayCharacter_integral F hc m hm χ _ hI hcop)
  have hlocal : ∀ v u, ρ (frozenFinitePlaceRayClass F m hm v u) =
      RayClassBridge.ideleClassCharacter F hc m hm χ (IdeleGroup.finitePlaceIdeleClass v u) := by
    intro v u
    exact transLocal _ _ (M_eq_narrow hc m hm) _ _
  have hrel := congrArg ρ (rm_kummer_ray_principal_relation F hc m hm α hα hcop)
  rw [map_prod] at hrel
  simp only [map_inv, hlocal] at hrel
  have hev := congrArg (fun x : ℂˣ => (x : ℂ)) hrel
  rw [heval] at hev
  rw [Finset.prod_inv_distrib, Units.val_inv_eq_inv_val] at hev
  exact hev
private theorem support_eq (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) :
    (M F m hm).finitePart.support = CRTIdealSupport F m := by
  ext v
  simp only [Finsupp.mem_support_iff, M_finitePart, CRTIdealSupport, Finset.mem_preimage,
    idealPrimeSupport, Multiset.mem_toFinset, idealPrimeExponent]
  exact Multiset.count_ne_zero
private theorem local_continuous (hc : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (χ : RayClassCharacter F m)
    (v : HeightOneSpectrum (𝓞 F)) :
    Continuous ((RayClassBridge.ideleClassCharacter F hc m hm χ).comp
      (IdeleGroup.finitePlaceIdeleClass v)) := by
  let lam := (RayClassBridge.ideleClassCharacter F hc m hm χ).comp
      (IdeleGroup.finitePlaceIdeleClass v)
  apply continuous_of_continuousAt_one lam
  have hev : lam =ᶠ[nhds 1] fun _ => (1 : ℂˣ) := by
    filter_upwards [(ClassFieldTheory.isOpen_rayLocalHigherUnitGroup v
      ((RayClassBridge.narrowIdealModulus F m hm).finitePart v)).mem_nhds
        (ClassFieldTheory.rayLocalHigherUnitGroup v _).one_mem] with u hu
    exact RayClassBridge.ideleClassCharacter_finitePlaceIdeleClass_higherUnit F hc m hm χ v u hu
  exact continuousAt_const.congr hev.symm

theorem primitive_iff_local_isLeast (hc : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (χ : RayClassCharacter F m) :
    χ.IsPrimitive ↔
      ∀ v : HeightOneSpectrum (𝓞 F),
        IsLeast {k : ℕ | ∀ t : (v.adicCompletion F)ˣ,
          t ∈ ClassFieldTheory.rayLocalHigherUnitGroup v k →
            RayClassBridge.ideleClassCharacter F hc m hm χ
              (IdeleGroup.finitePlaceIdeleClass v t) = 1}
          ((RayClassBridge.narrowIdealModulus F m hm).finitePart v) := by
  constructor
  · intro hprim
    let H := kernelConductor hc m hm χ
    let f := modulusIdeal H.narrowFiniteConductor
    have hf0 : f ≠ ⊥ := modulusIdeal_ne_bot _
    have hmf : m ≤ f := kernel_bound hc m hm χ
    have hdef := kernel_defining hc m hm χ
    change (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal F
      (M F f hf0)).congruenceSubgroup ≤ _ at hdef
    rw [M_eq_narrow hc f hf0] at hdef
    obtain ⟨ρ, ρ₀, χf, _, _, _, hχf⟩ := rayDescent hc
      (RayClassBridge.ideleClassCharacter F hc m hm χ) f hf0 hdef
    have heq : f = m := by
      by_contra hne
      have hlt : m < f := lt_of_le_of_ne hmf (Ne.symm hne)
      obtain ⟨α, hα, hcong, hpos, hcop, hval⟩ := hprim f hlt
      have hI : Ideal.span {α} ≠ ⊥ := by simpa only [ne_eq, Ideal.span_singleton_eq_bot] using hα
      have hcopf : Ideal.span {α} ⊔ f = ⊤ := top_unique (hcop ▸ sup_le_sup_left hmf _)
      have h1 := RayClassBridge.ideleClassCharacter_idealIdele F hc m hm χ _ hI hcop
      have h2 := RayClassBridge.ideleClassCharacter_idealIdele F hc f hf0 χf _ hI hcopf
      rw [hχf] at h2
      apply hval
      rw [← h1, h2]
      exact χf.map_span' α hα hcong hpos
    have hexp : H.narrowFiniteConductor = (RayClassBridge.narrowIdealModulus F m hm).finitePart := by
      rw [← modulusIdeal_M H.narrowFiniteConductor]
      change (M F f hf0).finitePart = _
      simp only [heq]
      rfl
    intro v
    constructor
    · intro u hu
      apply localTrivial hc m hm χ v u
      simpa only [← hexp] using hu
    · intro k hk
      have hle : RayClass.localHigherUnitClassSubgroup v k ≤ H.1 := by
        rintro _ ⟨u, hu, rfl⟩
        change RayClassBridge.ideleClassCharacter F hc m hm χ (IdeleGroup.finitePlaceIdeleClass v u) = 1
        apply hk u
        rwa [ClassFieldTheory.rayLocalHigherUnitGroup_eq_rayClass]
      have h := H.narrowFiniteLocalConductorExponent_le v hle
      rw [← H.narrowFiniteConductor_apply_eq_narrowFiniteLocalConductorExponent, hexp] at h
      exact h
  · intro hleast
    let lam : (v : ↥(CRTIdealSupport F m)) → (v.val.adicCompletion F)ˣ →* ℂˣ :=
      fun v => (RayClassBridge.ideleClassCharacter F hc m hm χ).comp
        (IdeleGroup.finitePlaceIdeleClass v.val)
    apply primitive_of_exact_local_exponents F hc m hm χ lam
    · intro v; exact local_continuous hc m hm χ v.val
    · intro v u hu
      apply (hleast v.val).1 u
      have he : idealPrimeExponent v.val.asIdeal m =
          (RayClassBridge.narrowIdealModulus F m hm).finitePart v.val := (M_finitePart F m hm v.val).symm
      exact (CRT_iff _ _ _).mp (he ▸ hu)
    · intro v k hk
      by_contra hn
      push Not at hn
      have h := (hleast v.val).2 (show k ∈ {k : ℕ | ∀ u,
        u ∈ ClassFieldTheory.rayLocalHigherUnitGroup v.val k →
          RayClassBridge.ideleClassCharacter F hc m hm χ
            (IdeleGroup.finitePlaceIdeleClass v.val u) = 1} from
        fun u hu => hn u ((CRT_iff _ _ _).mpr hu))
      have he : (RayClassBridge.narrowIdealModulus F m hm).finitePart v.val =
        idealPrimeExponent v.val.asIdeal m := M_finitePart F m hm v.val
      rw [he] at h
      omega
    · intro α hα hcop
      rw [principal_formula hc m hm χ α hα hcop, support_eq m hm]
      congr 2
      exact (Finset.prod_attach (CRTIdealSupport F m) _).symm

end DedekindZetaZeroFree.PrimitiveRay

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.IntegralPrincipalGenerator
section






namespace DedekindZetaZeroFree.RayUnitary

open scoped NumberField

theorem integral_generator_of_spanSingleton_eq_coeIdeal
    (F : Type) [Field F] [NumberField F]
    (I : Ideal (𝓞 F)) (x : Fˣ)
    (hx : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F) =
      (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) :
    ∃ α : 𝓞 F, α ≠ 0 ∧ (α : F) = (x : F) ∧ Ideal.span {α} = I := by
  have hxmem : (x : F) ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
    rw [← hx]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨α, _, hαx⟩ :=
    (FractionalIdeal.mem_coeIdeal (nonZeroDivisors (𝓞 F))).mp hxmem
  refine ⟨α, ?_, hαx, ?_⟩
  · intro hα0
    have : (0 : F) = (x : F) := by rw [← hαx, hα0, map_zero]
    exact Units.ne_zero x this.symm
  · apply FractionalIdeal.coeIdeal_injective (K := F)
    show ((Ideal.span {α} : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
      = (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
    rw [FractionalIdeal.coeIdeal_span_singleton, hαx, ← hx]

end DedekindZetaZeroFree.RayUnitary

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.PrincipalPowerGenerator
section







open scoped NumberField

namespace DedekindZetaZeroFree.RayUnitary

theorem integral_ideal_pow_card_rayClassGroup_generator
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ 𝔪 = ⊤) :
    let M := RayClassBridge.narrowIdealModulus F 𝔪 h𝔪
    let N := Nat.card (ClassFieldTheory.RayClassGroup M)
    0 < N ∧ ∃ α : 𝓞 F,
      α ≠ 0 ∧ α - 1 ∈ 𝔪 ∧
      (∀ φ : F →+* ℝ, 0 < φ (α : F)) ∧ I ^ N = Ideal.span {α} := by
  classical
  let M := RayClassBridge.narrowIdealModulus F 𝔪 h𝔪
  let N := Nat.card (ClassFieldTheory.RayClassGroup M)
  letI : Finite (ClassFieldTheory.RayClassGroup M) :=
    ClassFieldTheory.rayClassGroup_finite F M
  have hN : 0 < N := Nat.card_pos
  let J := RayClassBridge.integralPrimeTo F 𝔪 h𝔪 I hI hcop
  have hpow : J ^ N ∈ ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo M := by
    apply (QuotientGroup.eq_one_iff (J ^ N)).mp
    rw [QuotientGroup.mk_pow]
    exact pow_card_eq_one'
  rw [ClassFieldTheory.GlobalClassFieldComparison.rayPrincipalIdealSubgroup_eq] at hpow
  let M' := ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal F M
  obtain ⟨x, hx, hEq⟩ :=
    (RayClass.mem_principalRayIdealSubgroup_iff M' (J ^ N)).mp hpow
  have hxray : ClassFieldTheory.IsRayCongruent M x :=
    (ClassFieldTheory.GlobalClassFieldComparison.principalIdele_mem_primeTo_iff_isRayCongruent
      F M x).mp hx
  have hfrac : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F) =
      ((I ^ N : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
    rw [← coe_toPrincipalIdeal x]
    have hVal := congrArg (fun y : ClassFieldTheory.NumberFieldFractionalIdealGroup F =>
      (y : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) hEq
    simpa only [J, RayClassBridge.integralPrimeTo, Subgroup.coe_pow,
      Units.val_pow_eq_pow_val, RayClassBridge.integralUnit_val,
      FractionalIdeal.coeIdeal_pow] using hVal
  obtain ⟨α, hα0, hαx, hαI⟩ :=
    integral_generator_of_spanSingleton_eq_coeIdeal F (I ^ N) x hfrac
  have hcong :=
    (RayClassBridge.isRayCongruent_iff_integral F 𝔪 h𝔪 α hα0 x hαx.symm).mp hxray
  exact ⟨hN, α, hα0, hcong.1, hcong.2, hαI.symm⟩

end DedekindZetaZeroFree.RayUnitary

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterUnitarity
section






namespace DedekindZetaZeroFree.RayUnitary

open scoped NumberField

private theorem ray_character_map_pow
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (η : RayClassCharacter F 𝔪)
    (I : Ideal (𝓞 F)) (N : ℕ) :
    η (I ^ N) = (η I) ^ N := by
  induction N with
  | zero => simp [RayClassCharacter.map_top']
  | succ n ih =>
    rw [pow_succ, RayClassCharacter.map_mul', ih, pow_succ]

theorem ray_character_pow_eq_one
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ 𝔪 = ⊤) :
    ∃ n : ℕ, 0 < n ∧ (η I) ^ n = 1 := by
  obtain ⟨hNpos, α, hα, hα1, hpos, hspan⟩ :=
    integral_ideal_pow_card_rayClassGroup_generator F 𝔪 h𝔪 I hI hcop
  refine ⟨Nat.card (ClassFieldTheory.RayClassGroup (RayClassBridge.narrowIdealModulus F 𝔪 h𝔪)),
    hNpos, ?_⟩
  rw [← ray_character_map_pow F 𝔪 η I]
  rw [hspan]
  exact η.map_span' α hα hα1 hpos

theorem ray_character_norm_eq_one
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ 𝔪 = ⊤) :
    ‖η I‖ = 1 := by
  obtain ⟨n, hn, hpow⟩ := ray_character_pow_eq_one F 𝔪 h𝔪 η I hI hcop
  exact Complex.norm_eq_one_of_pow_eq_one hpow hn.ne'

theorem ray_character_eq_zero
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (I : Ideal (𝓞 F)) (hbad : I = ⊥ ∨ I ⊔ 𝔪 ≠ ⊤) :
    η I = 0 :=
  (η.eq_zero_iff' I).mpr hbad

theorem ray_character_norm_le_one
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (I : Ideal (𝓞 F)) :
    ‖η I‖ ≤ 1 := by
  by_cases hbad : I = ⊥ ∨ I ⊔ 𝔪 ≠ ⊤
  · rw [ray_character_eq_zero F 𝔪 h𝔪 η I hbad]
    simp
  · push Not at hbad
    obtain ⟨hI, hcop⟩ := hbad
    rw [ray_character_norm_eq_one F 𝔪 h𝔪 η I hI hcop]

end DedekindZetaZeroFree.RayUnitary

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.SSupportedDyadicFactorization
section







open scoped NumberField Classical
open IsDedekindDomain UniqueFactorizationMonoid

namespace DedekindZetaZeroFree.Detector.SSupportedPartition

noncomputable section

variable {F : Type} [Field F] [NumberField F]

abbrev badIdeal (Sf : Finset (HeightOneSpectrum (𝓞 F))) : Ideal (𝓞 F) :=
  ∏ v ∈ Sf, v.asIdeal

abbrev SupportedIdeal (Sf : Finset (HeightOneSpectrum (𝓞 F))) :=
  {h : NonzeroIdeal F // IdealSupportedOn h.val (badIdeal Sf)}

abbrev Exterior (Sf : Finset (HeightOneSpectrum (𝓞 F))) :=
  ExteriorIdeal (badIdeal Sf)

def DyadicBand (k : ℕ) (x : ℝ) : Prop :=
  if k = 0 then x = 1 else (2 : ℝ) ^ (k - 1) < x ∧ x ≤ (2 : ℝ) ^ k

private theorem prod_factors (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    (normalizedFactors I).prod = I := by
  simpa using prod_normalizedFactors_eq hI
private theorem coprime_of_disjoint (I J : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hd : Disjoint (normalizedFactors I) (normalizedFactors J)) : I ⊔ J = ⊤ := by
  apply Ideal.isUnit_iff.mp
  change IsUnit (gcd I J)
  apply gcd_isUnit_iff_isRelPrime.mpr
  apply (isRelPrime_iff_no_prime_factors hI).mpr
  intro p hpI hpJ hp
  exact Multiset.disjoint_left.mp hd
    ((mem_normalizedFactors_iff hI).mpr ⟨hp, hpI⟩)
    ((mem_normalizedFactors_iff hJ).mpr ⟨hp, hpJ⟩)
private theorem disjoint_of_coprime (I J : Ideal (𝓞 F)) (hc : I ⊔ J = ⊤) :
    Disjoint (normalizedFactors I) (normalizedFactors J) := by
  apply disjoint_normalizedFactors
  apply gcd_isUnit_iff_isRelPrime.mp
  exact Ideal.isUnit_iff.mpr hc
private theorem split_exists (J n : Ideal (𝓞 F)) (hJ : J ≠ ⊥) (hn : n ≠ ⊥) :
    ∃ h a : Ideal (𝓞 F), h ≠ ⊥ ∧ a ≠ ⊥ ∧ IdealSupportedOn h J ∧
      a ⊔ J = ⊤ ∧ n = h * a := by
  let P := fun p : Ideal (𝓞 F) => p ∈ idealPrimeSupport J
  let t := (normalizedFactors n).filter P
  let u := (normalizedFactors n).filter (fun p => ¬ P p)
  have ht : t ⊆ normalizedFactors n := Multiset.filter_subset _ _
  have hu : u ⊆ normalizedFactors n := Multiset.filter_subset _ _
  have ht0 := prod_ne_zero_of_subset_normalizedFactors ht
  have hu0 := prod_ne_zero_of_subset_normalizedFactors hu
  have htf := normalizedFactors_prod_eq_self_of_subset ht
  have huf := normalizedFactors_prod_eq_self_of_subset hu
  refine ⟨t.prod, u.prod, ht0, hu0, ?_, ?_, ?_⟩
  · intro p hp
    change p ∈ (normalizedFactors t.prod).toFinset at hp
    rw [htf, Multiset.mem_toFinset] at hp
    exact (Multiset.mem_filter.mp hp).2
  · apply coprime_of_disjoint _ _ hu0 hJ
    rw [huf, Multiset.disjoint_left]
    intro p hp hpJ
    exact (Multiset.mem_filter.mp hp).2 (Multiset.mem_toFinset.mpr hpJ)
  · rw [← Multiset.prod_add, show t + u = normalizedFactors n from Multiset.filter_add_not P _,
      prod_factors n hn]

private theorem supported_filter (J h : Ideal (𝓞 F)) (hs : IdealSupportedOn h J) :
    (normalizedFactors h).filter (fun p => p ∈ idealPrimeSupport J) = normalizedFactors h := by
  apply Multiset.filter_eq_self.mpr
  intro p hp
  exact hs (Multiset.mem_toFinset.mpr hp)
private theorem exterior_filter (J a : Ideal (𝓞 F)) (hc : a ⊔ J = ⊤) :
    (normalizedFactors a).filter (fun p => p ∈ idealPrimeSupport J) = 0 := by
  apply Multiset.filter_eq_nil.mpr
  intro p hp hpJ
  exact Multiset.disjoint_left.mp (disjoint_of_coprime a J hc) hp
    (Multiset.mem_toFinset.mp hpJ)
private theorem split_h_eq (J n h a : Ideal (𝓞 F)) (hh : h ≠ ⊥) (ha : a ≠ ⊥)
    (hs : IdealSupportedOn h J) (hc : a ⊔ J = ⊤) (he : n = h * a) :
    h = ((normalizedFactors n).filter (fun p => p ∈ idealPrimeSupport J)).prod := by
  rw [he, normalizedFactors_mul hh ha, Multiset.filter_add,
    supported_filter J h hs, exterior_filter J a hc, add_zero, prod_factors h hh]

private theorem dyadic_exists (x : ℝ) (hx : 1 ≤ x) : ∃ k : ℕ, DyadicBand k x := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
  have he : ∃ m : ℕ, x ≤ (2 : ℝ)^m := ⟨m, hm.le⟩
  refine ⟨Nat.find he, ?_⟩
  have hk := Nat.find_spec he
  unfold DyadicBand
  split_ifs with h
  · have : Nat.find he = 0 := h
    simpa [this] using le_antisymm (by simpa [this] using hk) hx
  · refine ⟨?_, hk⟩
    exact lt_of_not_ge (Nat.find_min he (by omega : Nat.find he - 1 < Nat.find he))
private theorem dyadic_unique (x : ℝ) (k l : ℕ)
    (hk : DyadicBand k x) (hl : DyadicBand l x) : k = l := by
  have upper (m : ℕ) (hm : DyadicBand m x) : x ≤ (2 : ℝ) ^ m := by
    unfold DyadicBand at hm
    split_ifs at hm with h
    · simp [h, hm]
    · exact hm.2
  have minimal (m j : ℕ) (hm : DyadicBand m x) (hj : j < m) : (2 : ℝ)^j < x := by
    unfold DyadicBand at hm
    split_ifs at hm with h
    · omega
    · exact lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : j ≤ m - 1)) hm.1
  apply le_antisymm
  · by_contra h
    exact (minimal k l hk (by omega)).not_ge (upper l hl)
  · by_contra h
    exact (minimal l k hl (by omega)).not_ge (upper k hk)
private theorem dyadic_upper (x : ℝ) (hx : 1 ≤ x) (k : ℕ) (hk : DyadicBand k x) :
    (2 : ℝ)^k ≤ 2*x := by
  unfold DyadicBand at hk
  split_ifs at hk with h
  · simp [h]
    linarith
  · have he : k = k-1+1 := by omega
    rw [he, pow_succ]
    linarith [hk.1]

private theorem bad_factors (Sf : Finset (HeightOneSpectrum (𝓞 F))) :
    normalizedFactors (badIdeal Sf) = Sf.val.map HeightOneSpectrum.asIdeal := by
  change normalizedFactors (∏ v ∈ Sf, v.asIdeal) = _
  rw [Finset.prod_eq_multiset_prod]
  apply normalizedFactors_prod_of_prime
  intro p hp
  obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hp
  exact v.prime
private theorem supported_exponent_injective (Sf : Finset (HeightOneSpectrum (𝓞 F))) :
    Function.Injective (fun h : SupportedIdeal Sf =>
      fun v : Sf => idealPrimeExponent v.val.asIdeal h.val.val) := by
  intro h g he
  have factors_eq : normalizedFactors h.val.val = normalizedFactors g.val.val := by
    apply Multiset.ext.mpr
    intro p
    by_cases hp : p ∈ idealPrimeSupport (badIdeal Sf)
    · rw [idealPrimeSupport, bad_factors, Multiset.mem_toFinset, Multiset.mem_map] at hp
      obtain ⟨v, hv, rfl⟩ := hp
      exact congrFun he ⟨v, hv⟩
    · have hh : p ∉ normalizedFactors h.val.val := fun hh => hp (h.property (Multiset.mem_toFinset.mpr hh))
      have hg : p ∉ normalizedFactors g.val.val := fun hg => hp (g.property (Multiset.mem_toFinset.mpr hg))
      simp [Multiset.count_eq_zero_of_notMem hh, Multiset.count_eq_zero_of_notMem hg]
  apply Subtype.ext
  apply Subtype.ext
  simpa only [prod_normalizedFactors_eq h.val.property, prod_normalizedFactors_eq g.val.property,
    normalize_eq] using congrArg Multiset.prod factors_eq
private theorem exponent_norm_bound (n p : Ideal (𝓞 F)) (hn : n ≠ ⊥) (hp : Prime p) :
    (2 : ℝ) ^ idealPrimeExponent p n ≤ idealNorm n := by
  have hd : p ^ idealPrimeExponent p n ∣ n := by
    have hle : Multiset.replicate ((normalizedFactors n).count p) p ≤ normalizedFactors n :=
      Multiset.le_count_iff_replicate_le.mp le_rfl
    have hprod := Multiset.prod_dvd_prod_of_le hle
    rw [Multiset.prod_replicate, prod_normalizedFactors_eq hn, normalize_eq] at hprod
    exact hprod
  have hn0 : Ideal.absNorm n ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hn
  have hnorm : idealNorm (p ^ idealPrimeExponent p n) ≤ idealNorm n := by
    unfold idealNorm
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (map_dvd Ideal.absNorm hd)
  have hp2 := idealNorm_prime_ge_two p hp
  have hh : (2 : ℝ)^idealPrimeExponent p n ≤ idealNorm p ^ idealPrimeExponent p n :=
    pow_le_pow_left₀ (by norm_num) hp2 _
  apply hh.trans
  simpa only [idealNorm, map_pow, Nat.cast_pow] using hnorm

private theorem exponent_cutoff (n p : Ideal (𝓞 F)) (hn : n ≠ ⊥) (hp : Prime p)
    (X : ℝ) (hX : idealNorm n ≤ X) :
    (idealPrimeExponent p n : ℝ) ≤ Real.log X / Real.log 2 := by
  have hb := exponent_norm_bound n p hn hp
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  simpa only [Real.log_pow] using
    Real.log_le_log (by positivity : (0 : ℝ) < 2^idealPrimeExponent p n) (hb.trans hX)
private theorem label_card_nat (Sf : Finset (HeightOneSpectrum (𝓞 F)))
    (L : Finset (SupportedIdeal Sf × ℕ)) (m : ℕ)
    (hs : ∀ l ∈ L, ∀ v : Sf, idealPrimeExponent v.val.asIdeal l.1.val.val ≤ m)
    (hk : ∀ l ∈ L, l.2 ≤ m) : L.card ≤ (m+1)^(Sf.card+1) := by
  let f : {l // l ∈ L} → (Sf → Fin (m+1)) × Fin (m+1) := fun l =>
    (fun v => ⟨idealPrimeExponent v.val.asIdeal l.val.1.val.val,
      Nat.lt_succ_iff.mpr (hs l.val l.property v)⟩,
      ⟨l.val.2, Nat.lt_succ_iff.mpr (hk l.val l.property)⟩)
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Prod.ext
    · apply supported_exponent_injective Sf
      funext v
      exact congrArg Fin.val (congrFun (congrArg Prod.fst hab) v)
    · exact congrArg Fin.val (congrArg Prod.snd hab)
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    pow_succ] using hc

private theorem finite_norm_set (N : ℝ) :
    {n : NonzeroIdeal F | idealNorm n.val ≤ N}.Finite := by
  have h := (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊N⌋₊).preimage
    (show Set.InjOn (fun n : NonzeroIdeal F => n.val) _ from
      Subtype.val_injective.injOn)
  apply h.subset
  intro n hn
  exact Nat.le_floor hn

private theorem label_card_real (Sf : Finset (HeightOneSpectrum (𝓞 F)))
    (L : Finset (SupportedIdeal Sf × ℕ)) (N : ℝ) (hN : 2 ≤ N)
    (hs : ∀ l ∈ L, idealNorm l.1.val.val ≤ N)
    (hk : ∀ l ∈ L, (2 : ℝ)^l.2 ≤ 2*N) :
    (L.card : ℝ) ≤ (2 + 1 / Real.log 2) ^ (Sf.card+1) *
      (1 + Real.log N) ^ (Sf.card+1) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN0 : 0 < N := by linarith
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  let m := ⌊Real.log (2*N) / Real.log 2⌋₊
  have hr : Real.log (2*N) / Real.log 2 = 1 + Real.log N / Real.log 2 := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hN0)]
    field_simp
  have hc : L.card ≤ (m+1)^(Sf.card+1) := by
    apply label_card_nat Sf L m
    · intro l hl v
      apply Nat.le_floor
      apply (exponent_cutoff _ _ l.1.val.property v.val.prime N (hs l hl)).trans
      rw [hr]
      linarith
    · intro l hl
      apply Nat.le_floor
      apply (le_div_iff₀ h2).mpr
      simpa only [Real.log_pow] using
        Real.log_le_log (by positivity : (0 : ℝ) < 2^l.2) (hk l hl)
  have hm : (m+1 : ℕ) ≤ (2 + 1 / Real.log 2) * (1 + Real.log N) := by
    have hh : (m : ℝ) ≤ Real.log (2*N) / Real.log 2 :=
      Nat.floor_le (by rw [hr]; positivity)
    rw [hr, div_eq_mul_inv] at hh
    have hp : 0 ≤ 1 / Real.log 2 := le_of_lt (one_div_pos.mpr h2)
    have hmul : 0 ≤ (1 / Real.log 2) * Real.log N := mul_nonneg hp hlog
    simp only [Nat.cast_add, Nat.cast_one]
    dsimp [m] at *
    simp only [one_div] at *
    nlinarith
  calc
    (L.card : ℝ) ≤ ((m+1 : ℕ) : ℝ)^(Sf.card+1) := by exact_mod_cast hc
    _ ≤ ((2 + 1 / Real.log 2) * (1 + Real.log N))^(Sf.card+1) :=
      pow_le_pow_left₀ (by positivity) hm _
    _ = _ := by rw [mul_pow]

theorem factor_unique (Sf : Finset (HeightOneSpectrum (𝓞 F)))
    (n : NonzeroIdeal F) :
    ∃! ha : SupportedIdeal Sf × Exterior Sf,
      n.val = ha.1.val.val * ha.2.val ∧
        idealNorm n.val = idealNorm ha.1.val.val * idealNorm ha.2.val := by
  have hJ : badIdeal Sf ≠ (⊥ : Ideal (𝓞 F)) := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v hv
    exact v.ne_bot
  obtain ⟨h, a, hh, ha, hs, hc, he⟩ := split_exists (badIdeal Sf) n.val hJ n.property
  let h' : SupportedIdeal Sf := ⟨⟨h, hh⟩, hs⟩
  let a' : Exterior Sf := ⟨a, ha, hc⟩
  refine ⟨(h', a'), ⟨he, ?_⟩, ?_⟩
  · simp only [he, idealNorm, map_mul, Nat.cast_mul]
    rfl
  · intro b hb
    have eh : b.1.val.val = h := by
      rw [split_h_eq (badIdeal Sf) n.val b.1.val.val b.2.val b.1.val.property
        b.2.property.1 b.1.property b.2.property.2 hb.1,
        ← split_h_eq (badIdeal Sf) n.val h a hh ha hs hc he]
    have ea : b.2.val = a := by
      apply mul_left_cancel₀ hh
      exact (by simpa only [eh] using hb.1.symm.trans he)
    apply Prod.ext
    · exact Subtype.ext (Subtype.ext eh)
    · exact Subtype.ext ea

theorem mul_exterior_injective (Sf : Finset (HeightOneSpectrum (𝓞 F)))
    (h : SupportedIdeal Sf) :
    Function.Injective (fun a : Exterior Sf => h.val.val * a.val) := by
  intro a b hab
  apply Subtype.ext
  exact mul_left_cancel₀ h.val.property hab

theorem finite_dyadic_partition
    (Sf : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℝ, 2 ≤ N →
      ∃ (T : Finset (NonzeroIdeal F))
        (L : Finset (SupportedIdeal Sf × ℕ))
        (B : (SupportedIdeal Sf × ℕ) → Finset (NonzeroIdeal F)),
        (∀ n : NonzeroIdeal F, n ∈ T ↔ idealNorm n.val ≤ N) ∧
        (∀ l ∈ L, (B l).Nonempty ∧
          idealNorm l.1.val.val ≤ N ∧ (2 : ℝ) ^ l.2 ≤ 2 * N) ∧
        (∀ l ∈ L, ∀ n : NonzeroIdeal F, n ∈ B l ↔
          n ∈ T ∧ ∃ a : Exterior Sf,
            n.val = l.1.val.val * a.val ∧ DyadicBand l.2 (idealNorm a.val)) ∧
        (∀ n ∈ T, ∃! l : {l // l ∈ L}, n ∈ B l.val) ∧
        (L.card : ℝ) ≤ D * (1 + Real.log N) ^ (Sf.card + 1) ∧
        (∀ b : NonzeroIdeal F → ℂ,
          (∑ l ∈ L, ∑ n ∈ B l, ‖b n‖ ^ 2) =
            ∑ n ∈ T, ‖b n‖ ^ 2) := by
  classical
  refine ⟨(2 + 1 / Real.log 2) ^ (Sf.card+1), by positivity, ?_⟩
  intro N hN
  have hf : ∀ n : NonzeroIdeal F, ∃ ha : SupportedIdeal Sf × Exterior Sf,
      n.val = ha.1.val.val * ha.2.val ∧
      idealNorm n.val = idealNorm ha.1.val.val * idealNorm ha.2.val :=
    fun n => (factor_unique Sf n).exists
  choose ha hha using hf
  have hb : ∀ n : NonzeroIdeal F, ∃ k : ℕ, DyadicBand k (idealNorm (ha n).2.val) :=
    fun n => dyadic_exists _ (idealNorm_ge_one _ (ha n).2.property.1)
  choose k hk using hb
  let label : NonzeroIdeal F → SupportedIdeal Sf × ℕ := fun n => ((ha n).1, k n)
  have hlabel (n : NonzeroIdeal F) (l : SupportedIdeal Sf × ℕ) :
      label n = l ↔ ∃ a : Exterior Sf,
        n.val = l.1.val.val * a.val ∧ DyadicBand l.2 (idealNorm a.val) := by
    constructor
    · intro he
      obtain rfl := he.symm
      exact ⟨(ha n).2, (hha n).1, hk n⟩
    · rintro ⟨a, he, hband⟩
      have heNorm : idealNorm n.val = idealNorm l.1.val.val * idealNorm a.val := by
        simp only [he, idealNorm, map_mul, Nat.cast_mul]
      have hh : ha n = (l.1, a) := (factor_unique Sf n).unique (hha n) ⟨he, heNorm⟩
      apply Prod.ext
      · exact congrArg (fun p : SupportedIdeal Sf × Exterior Sf => p.1) hh
      · apply dyadic_unique (idealNorm a.val)
        · simpa only [hh] using hk n
        · exact hband
  let T := (finite_norm_set (F := F) N).toFinset
  let L := T.image label
  let B : (SupportedIdeal Sf × ℕ) → Finset (NonzeroIdeal F) :=
    fun l => T.filter (fun n => label n = l)
  have hT (n : NonzeroIdeal F) : n ∈ T ↔ idealNorm n.val ≤ N :=
    Set.Finite.mem_toFinset _
  have hL (n : NonzeroIdeal F) (hn : n ∈ T) : label n ∈ L :=
    Finset.mem_image.mpr ⟨n, hn, rfl⟩
  have hB (n : NonzeroIdeal F) (l : SupportedIdeal Sf × ℕ) :
      n ∈ B l ↔ n ∈ T ∧ label n = l := Finset.mem_filter
  have hbounds (l : SupportedIdeal Sf × ℕ) (hl : l ∈ L) :
      (B l).Nonempty ∧ idealNorm l.1.val.val ≤ N ∧ (2 : ℝ)^l.2 ≤ 2*N := by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hl
    have hnN := (hT n).mp hn
    have hh1 := idealNorm_ge_one _ (ha n).1.val.property
    have ha1 := idealNorm_ge_one _ (ha n).2.property.1
    have hhN : idealNorm (ha n).1.val.val ≤ N := by
      nlinarith [(hha n).2]
    have haN : idealNorm (ha n).2.val ≤ N := by
      nlinarith [(hha n).2]
    exact ⟨⟨n, (hB n _).mpr ⟨hn, rfl⟩⟩, hhN,
      (dyadic_upper _ ha1 _ (hk n)).trans (by linarith)⟩
  refine ⟨T, L, B, hT, hbounds, ?_, ?_, ?_, ?_⟩
  · intro l hl n
    rw [hB, hlabel]
  · intro n hn
    refine ⟨⟨label n, hL n hn⟩, (hB n _).mpr ⟨hn, rfl⟩, ?_⟩
    intro l hl
    apply Subtype.ext
    exact ((hB n l.val).mp hl).2.symm
  · exact label_card_real Sf L N hN (fun l hl => (hbounds l hl).2.1)
      (fun l hl => (hbounds l hl).2.2)
  · intro b
    exact Finset.sum_fiberwise_of_maps_to hL (fun n => ‖b n‖^2)

end
end DedekindZetaZeroFree.Detector.SSupportedPartition

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.DirichletSeriesRightEdgeBounds
section







namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField Classical

private theorem right_edge_term_bound (F : Type) [Field F] [NumberField F]
    (σ : ℝ) (s : ℂ) (hs : σ ≤ s.re) (a : Ideal (𝓞 F) → ℂ)
    (ha0 : a ⊥ = 0) (ha : ∀ I, ‖a I‖ ≤ 1) (I : Ideal (𝓞 F)) :
    ‖a I * (Ideal.absNorm I : ℂ) ^ (-s)‖ ≤ idealAbsoluteWeight F σ I := by
  by_cases hI : I = ⊥
  · subst I
    simp [ha0, idealAbsoluteWeight]
  · have hn : 0 < Ideal.absNorm I :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
    have hnR : 0 < (Ideal.absNorm I : ℝ) := by exact_mod_cast hn
    have hn1 : 1 ≤ (Ideal.absNorm I : ℝ) := by exact_mod_cast hn
    rw [idealAbsoluteWeight, if_neg hI, norm_mul]
    have hp : ‖(Ideal.absNorm I : ℂ) ^ (-s)‖ =
        (Ideal.absNorm I : ℝ) ^ (-s.re) := by
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos hnR (-s)
    rw [hp]
    calc
      ‖a I‖ * (Ideal.absNorm I : ℝ) ^ (-s.re) ≤
          1 * (Ideal.absNorm I : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (ha I) (Real.rpow_nonneg hnR.le _)
      _ ≤ (Ideal.absNorm I : ℝ) ^ (-σ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hs)

private theorem right_edge_of_bound (F : Type) [Field F] [NumberField F]
    (σ : ℝ) (hσ : 1 < σ) (s : ℂ) (hs : σ ≤ s.re)
    (a : Ideal (𝓞 F) → ℂ) (ha0 : a ⊥ = 0) (ha : ∀ I, ‖a I‖ ≤ 1) :
    Summable (fun I : Ideal (𝓞 F) => a I * (Ideal.absNorm I : ℂ) ^ (-s)) ∧
      ‖∑' I : Ideal (𝓞 F), a I * (Ideal.absNorm I : ℂ) ^ (-s)‖ ≤
        idealAbsoluteSum F σ := by
  have hw := (idealAbsoluteSum_converges F σ hσ).1
  have hb := right_edge_term_bound F σ s hs a ha0 ha
  have hf := hw.of_norm_bounded hb
  refine ⟨hf, (norm_tsum_le_tsum_norm hf.norm).trans ?_⟩
  exact hf.norm.tsum_le_tsum hb hw

theorem heckeDirichlet_right_edge (F : Type) [Field F] [NumberField F]
    (σ : ℝ) (hσ : 1 < σ) (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥)
    (η : RayClassCharacter F 𝔪) (s : ℂ) (hs : σ ≤ s.re) :
    Summable (fun I : Ideal (𝓞 F) => η I * (Ideal.absNorm I : ℂ) ^ (-s)) ∧
      ‖∑' I : Ideal (𝓞 F), η I * (Ideal.absNorm I : ℂ) ^ (-s)‖ ≤
        idealAbsoluteSum F σ := by
  apply right_edge_of_bound F σ hσ s hs (fun I => η I)
  · exact (η.eq_zero_iff' ⊥).mpr (Or.inl rfl)
  · exact RayUnitary.ray_character_norm_le_one F 𝔪 h𝔪 η

theorem conjugateHeckeDirichlet_right_edge (F : Type) [Field F] [NumberField F]
    (σ : ℝ) (hσ : 1 < σ) (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥)
    (η : RayClassCharacter F 𝔪) (s : ℂ) (hs : σ ≤ s.re) :
    Summable (fun I : Ideal (𝓞 F) =>
      (starRingEnd ℂ) (η I) * (Ideal.absNorm I : ℂ) ^ (-s)) ∧
      ‖∑' I : Ideal (𝓞 F),
        (starRingEnd ℂ) (η I) * (Ideal.absNorm I : ℂ) ^ (-s)‖ ≤
        idealAbsoluteSum F σ := by
  apply right_edge_of_bound F σ hσ s hs (fun I => (starRingEnd ℂ) (η I))
  · rw [show η ⊥ = 0 from (η.eq_zero_iff' ⊥).mpr (Or.inl rfl), map_zero]
  · intro I
    simpa using RayUnitary.ray_character_norm_le_one F 𝔪 h𝔪 η I

theorem heckeDirichlet_hasSum_norm_le (F : Type) [Field F] [NumberField F]
    (σ : ℝ) (hσ : 1 < σ) (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥)
    (η : RayClassCharacter F 𝔪) (s : ℂ) (hs : σ ≤ s.re) (v : ℂ)
    (hv : HasSum (fun I : Ideal (𝓞 F) => η I * (Ideal.absNorm I : ℂ) ^ (-s)) v) :
    ‖v‖ ≤ idealAbsoluteSum F σ := by
  rw [← hv.tsum_eq]
  exact (heckeDirichlet_right_edge F σ hσ 𝔪 h𝔪 η s hs).2

end

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.RationalPrimePrincipalIdeals
section






namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

noncomputable def rationalPrincipalIdeal (F : Type) [Field F] [NumberField F]
    (p : ℕ) : Ideal (𝓞 F) :=
  Ideal.span ({(p : 𝓞 F)} : Set (𝓞 F))

theorem rationalPrincipalIdeal_ne_bot (F : Type) [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) : rationalPrincipalIdeal F p ≠ ⊥ := by
  intro h
  exact Nat.cast_ne_zero.mpr hp.ne_zero ((Ideal.span_singleton_eq_bot).mp h)

theorem rationalPrincipalIdeal_absNorm (F : Type) [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) :
    Ideal.absNorm (rationalPrincipalIdeal F p) = p ^ Module.finrank ℚ F := by
  rw [rationalPrincipalIdeal, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]

theorem rationalPrincipalIdeal_squarefree (F : Type) [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) (hunramified : ¬ (p : ℤ) ∣ NumberField.discr F) :
    Squarefree (rationalPrincipalIdeal F p) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hne : rationalPrincipalIdeal F p ≠ ⊥ := rationalPrincipalIdeal_ne_bot F hp
  rw [squarefree_iff_no_irreducibles hne]
  intro Q hirr hdvd
  have hprime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hQprime : Q.IsPrime := Ideal.isPrime_of_prime hprime
  have hle : rationalPrincipalIdeal F p ≤ Q * Q := Ideal.dvd_iff_le.mp hdvd
  have hpQnat : (p : 𝓞 F) ∈ Q :=
    (SetLike.le_def.mp (le_trans hle Ideal.mul_le_right)) (Ideal.mem_span_singleton_self _)
  have hpQ : ((p : ℤ) : 𝓞 F) ∈ Q := by simpa using hpQnat
  have hlies : Q.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hQprime.ne_top hpZ).mpr hpQ
  haveI := hlies
  haveI := hQprime
  have hunram : Algebra.IsUnramifiedAt ℤ Q :=
    (NumberField.not_dvd_discr_iff_forall_mem F (𝓞 F) hpZ).mp hunramified Q hQprime hpQ
  haveI := hunram
  have h1 : Ideal.ramificationIdx' (Ideal.span {(p : ℤ)}) Q = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(p : ℤ)}) Q
      (Ideal.span_singleton_eq_bot.not.mpr hpZ.ne_zero)]
    exact Ideal.ramificationIdx_eq_one Q ℤ
  have hmap_eq : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)) =
      rationalPrincipalIdeal F p := by
    rw [Ideal.map_span, Set.image_singleton, rationalPrincipalIdeal]
    simp
  have hmap_le : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)) ≤ Q := by
    rw [hlies.over]
    exact Ideal.map_comap_le
  exact (Ideal.ramificationIdx'_ne_one_iff hmap_le).mpr
    (by rw [hmap_eq, pow_two]; exact hle) h1

theorem rationalPrincipalIdeal_sup_eq_top (F : Type) [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (havoid : ¬ p ∣ Ideal.absNorm I) :
    rationalPrincipalIdeal F p ⊔ I = ⊤ := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_contra hne
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
  have hPprime : P.IsPrime := hPmax.isPrime
  have hpP : (p : 𝓞 F) ∈ P :=
    (SetLike.le_def.mp hle) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have hlies : P.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hPprime.ne_top hpZ).mpr (by simpa using hpP)
  haveI := hlies
  haveI := hPprime
  have habs : Ideal.absNorm P = p ^ P.inertiaDeg ℤ := (Ideal.pow_inertiaDeg p P).symm
  have hk : 0 < P.inertiaDeg ℤ := Ideal.inertiaDeg_pos (q := P) (R := ℤ)
  have hdvd : Ideal.absNorm P ∣ Ideal.absNorm I :=
    Ideal.absNorm_dvd_absNorm_of_le (le_trans le_sup_right hle)
  have hpP' : p ∣ Ideal.absNorm P := by
    rw [habs]
    simpa using pow_dvd_pow p hk
  exact havoid (dvd_trans hpP' hdvd)

theorem rationalPrincipalIdeal_squarefree_coprime (F : Type) [Field F]
    [NumberField F] {p : ℕ} (hp : p.Prime) (q : Ideal (𝓞 F)) (hq : q ≠ ⊥)
    (hlarge : max (NumberField.discr F).natAbs (Ideal.absNorm q) < p) :
    Squarefree (rationalPrincipalIdeal F p) ∧
      rationalPrincipalIdeal F p ⊔ q = ⊤ := by
  have hdiscr : ¬ (p : ℤ) ∣ NumberField.discr F := by
    intro h
    have h1 : p ∣ (NumberField.discr F).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr h
      simpa using this
    have hpos : 0 < (NumberField.discr F).natAbs :=
      Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
    have h2 : p ≤ (NumberField.discr F).natAbs := Nat.le_of_dvd hpos h1
    have h3 := le_max_left (NumberField.discr F).natAbs (Ideal.absNorm q)
    omega
  have havoid : ¬ p ∣ Ideal.absNorm q := by
    intro h
    have hpos : 0 < Ideal.absNorm q := by
      rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
      exact hq
    have h2 : p ≤ Ideal.absNorm q := Nat.le_of_dvd hpos h
    have h3 := le_max_right (NumberField.discr F).natAbs (Ideal.absNorm q)
    omega
  exact ⟨rationalPrincipalIdeal_squarefree F hp hdiscr,
    rationalPrincipalIdeal_sup_eq_top F hp q hq havoid⟩

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.HilbertFactorAndSexticConjugation
section







open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SArithmeticData.GaussCorrection.CorrectedWeilSource
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

theorem inverse_four_hilbert_eq_star_residue (A : SArithmeticData F)
    (σ : F →+* ℂ) (I : A.Exterior) (p : A.R) (hp : A.Generates I p)
    (a : Fˣ) (hap : (a : F) = (p : F)) :
    (σ (((A.H_S (A.diagonal CubicWeilCorrection.fourS)
      (A.diagonal a) : Fˣ) : F)))⁻¹ =
        star (σ (A.sexticResidue I (4 : A.R))) := by
  have htwo (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
      v.valuation F (2 : F) = 1 := by
    have hnot : (2 : 𝓞 F) ∉ v.asIdeal := by
      intro h
      apply hv
      apply A.above_six
      convert v.asIdeal.mul_mem_right 3 h using 1 <;> norm_num
    convert (v.valuation_eq_one_iff_notMem (K := F)).mpr hnot using 1
    rw [map_ofNat (algebraMap (𝓞 F) F)]
  have hfour : CubicWeilCorrection.fourS (F := F) ∈ A.U := by
    intro v hv
    change v.valuation F (4 : F) = 1
    rw [show (4 : F) = 2 ^ 2 by norm_num, map_pow, htwo v hv, one_pow]
  let eps : A.U := ⟨CubicWeilCorrection.fourS, hfour⟩
  have heps : (A.unitEquiv eps : A.R) = 4 := by
    apply Subtype.ext
    rfl
  have hrec := ArithmeticContext.actual_sextic_sunit_symbol A I p a eps hp hap
  rw [heps] at hrec
  rw [hrec]
  apply Complex.inv_eq_conj
  have hroot := (mem_rootsOfUnity 6 _).mp
    (A.H_S (A.diagonal CubicWeilCorrection.fourS) (A.diagonal a)).property
  have hpow : (σ (((A.H_S (A.diagonal CubicWeilCorrection.fourS)
      (A.diagonal a) : Fˣ) : F))) ^ 6 = 1 := by
    rw [← map_pow]
    have hf := congrArg (fun u : Fˣ => (u : F)) hroot
    simpa using congrArg σ hf
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (6 : ℕ) ≠ 0)).mp
  rw [← Complex.norm_pow, hpow, norm_one]

end
end DedekindZetaZeroFree.SArithmeticData.GaussCorrection.CorrectedWeilSource

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.SexticHilbertReciprocity
section






open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.ArithmeticContext
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

private theorem coprime_of_residue_unit {R : Type*} [CommRing R]
    (M : Ideal R) (x : R) (hx : IsUnit (Ideal.Quotient.mk M x)) :
    Ideal.span {x} ⊔ M = ⊤ := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R ⧸ M)
  have hxy : Ideal.Quotient.mk M (x * y - 1) = 0 := by
    simp only [map_sub, map_mul, map_one, hy, ← hu, Units.mul_inv]
    exact sub_self _
  have hmem : x * y - 1 ∈ M := Ideal.Quotient.eq_zero_iff_mem.mp hxy
  apply (Ideal.eq_top_iff_one _).mpr
  have hxmem : x * y ∈ Ideal.span {x} :=
    Ideal.mul_mem_right y _ (Ideal.subset_span (Set.mem_singleton x))
  have hm1 : x * y ∈ Ideal.span {x} ⊔ M :=
    (show Ideal.span {x} ≤ Ideal.span {x} ⊔ M from le_sup_left) hxmem
  have hm2 : x * y - 1 ∈ Ideal.span {x} ⊔ M :=
    (show M ≤ Ideal.span {x} ⊔ M from le_sup_right) hmem
  have := (Ideal.span {x} ⊔ M).sub_mem hm1 hm2
  simpa only [sub_sub_cancel] using this

private theorem extended_sup_ne_top (A : SArithmeticData F) (I J : A.Exterior)
    (h : I.val ⊔ J.val ≠ ⊤) : A.extendIdeal I ⊔ A.extendIdeal J ≠ ⊤ := by
  let K : A.Exterior := ⟨I.val ⊔ J.val, by
    constructor
    · intro he
      have hl : I.val ≤ (⊥ : Ideal (𝓞 F)) := le_sup_left.trans he.le
      exact I.property.1 (le_bot_iff.mp hl)
    · apply top_unique
      exact I.property.2.ge.trans (sup_le_sup_right le_sup_left _)⟩
  have hcon : (A.extendIdeal K).comap (algebraMap (𝓞 F) A.R) ≤ K.val := by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply ArithGaussCRT.exteriorQuotientMap_injective A K
    rw [map_zero, Ideal.quotientMap_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  intro he
  have hk : A.extendIdeal K = ⊤ := by
    simpa only [SArithmeticData.extendIdeal, K, Ideal.map_sup] using he
  rw [hk, Ideal.comap_top] at hcon
  exact h (top_unique hcon)

theorem actual_sextic_noncoprime_vanishing (A : SArithmeticData F)
    (I J : A.Exterior) (a b : A.R) (ha : A.Generates I a) (hb : A.Generates J b)
    (h : I.val ⊔ J.val ≠ ⊤) :
    A.sexticResidue I b = 0 ∧ A.sexticResidue J a = 0 := by
  have hmap := extended_sup_ne_top A I J h
  constructor
  · apply MulChar.map_nonunit
    intro hunit
    apply hmap
    rw [← hb.2, sup_comm]
    exact coprime_of_residue_unit _ _ hunit
  · apply MulChar.map_nonunit
    intro hunit
    apply hmap
    rw [← ha.2]
    exact coprime_of_residue_unit _ _ hunit

theorem actual_sextic_unit_twisted_of_coprime_law (A : SArithmeticData F)
    (B : Subgroup A.V)
    (hrec : ∀ (I J : A.Exterior) (a b : A.R) (ua ub : Fˣ),
      A.Generates I a → A.Generates J b →
      (ua : F) = (a : F) → (ub : F) = (b : F) →
      A.IsAllowed B ua → A.IsAllowed B ub → I.val ⊔ J.val = ⊤ →
      A.sexticResidue I b = A.sexticResidue J a)
    (I J : A.Exterior) (a b : A.R) (ua ub : Fˣ) (ε : A.U)
    (ha : A.Generates I a) (hb : A.Generates J b)
    (hua : (ua : F) = (a : F)) (hub : (ub : F) = (b : F))
    (hBa : A.IsAllowed B ua) (hBb : A.IsAllowed B ub) :
    A.sexticResidue I ((A.unitEquiv ε : A.R) * b) =
      A.sexticResidue I (A.unitEquiv ε : A.R) * A.sexticResidue J a := by
  have he : A.sexticResidue I b = A.sexticResidue J a := by
    by_cases hc : I.val ⊔ J.val = ⊤
    · exact hrec I J a b ua ub ha hb hua hub hBa hBb hc
    · obtain ⟨hi, hj⟩ := actual_sextic_noncoprime_vanishing A I J a b ha hb hc
      exact hi.trans hj.symm
  change MulChar.ofUnitHom (A.sexticResidueFamily I)
    (Ideal.Quotient.mk (A.extendIdeal I) ((A.unitEquiv ε : A.R) * b)) = _
  rw [map_mul, map_mul]
  change A.sexticResidue I (A.unitEquiv ε : A.R) * A.sexticResidue I b = _
  rw [he]

theorem actual_hilbert_sextic_reciprocity (A : SArithmeticData F)
    (H : A.V → A.V → Fˣ) (B : Subgroup A.V)
    (hActual : ∀ x y : A.G,
      H (QuotientGroup.mk' A.sixthPowers x) (QuotientGroup.mk' A.sixthPowers y) =
        (A.H_S x y : Fˣ))
    (hB : A.IsSUnitIsotropicComplement H B) :
    A.SexticReciprocitySpec B H := by
  have hrec : ∀ (I J : A.Exterior) (a b : A.R) (ua ub : Fˣ),
      A.Generates I a → A.Generates J b →
      (ua : F) = (a : F) → (ub : F) = (b : F) →
      A.IsAllowed B ua → A.IsAllowed B ub → I.val ⊔ J.val = ⊤ →
      A.sexticResidue I b = A.sexticResidue J a := by
    intro I J a b ua ub ha hb hua hub hBa hBb hc
    have hH : (A.H_S (A.diagonal ua) (A.diagonal ub) : Fˣ) = 1 := by
      rw [← hActual]
      exact hB.2.1 (A.sClass ua) hBa (A.sClass ub) hBb
    have hr := actual_sextic_coprime_reciprocity A I J a b ua ub ha hb hua hub hc
    simpa only [Subgroup.coe_inv, hH, inv_one, Units.val_one, one_mul] using hr
  refine ⟨hrec, ?_, ?_, actual_sextic_noncoprime_vanishing A⟩
  · intro I a ua ε ha hua _
    rw [actual_sextic_sunit_symbol A I a ua ε ha hua]
    exact congrArg (fun u : Fˣ => (u : F)) (hActual (A.diagonal ε.val) (A.diagonal ua)).symm
  · exact actual_sextic_unit_twisted_of_coprime_law A B hrec

end
end DedekindZetaZeroFree.ArithmeticContext

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.UniformSquareUnitModulus
section






namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

def squareUnitOrdTwo (v : HeightOneSpectrum (𝓞 F)) : ℤ :=
  ((IsDiscreteValuationRing.addVal (v.adicCompletionIntegers F)
    (2 : v.adicCompletionIntegers F)).toNat : ℤ)

def squareUnitDepth (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  2 * (squareUnitOrdTwo v).toNat + 1

theorem squareUnitDepth_bounds (v : HeightOneSpectrum (𝓞 F)) :
    1 ≤ squareUnitDepth v ∧ 2 * squareUnitOrdTwo v < (squareUnitDepth v : ℤ) := by
  dsimp [squareUnitDepth]
  omega

def squareUnitModulus (Sf : Finset (HeightOneSpectrum (𝓞 F)))
    (r : HeightOneSpectrum (𝓞 F) → ℕ) : Ideal (𝓞 F) :=
  ∏ v ∈ Sf, v.asIdeal ^ r v

theorem squareUnitModulus_ne_bot (Sf : Finset (HeightOneSpectrum (𝓞 F)))
    (r : HeightOneSpectrum (𝓞 F) → ℕ) : squareUnitModulus Sf r ≠ ⊥ := by
  rw [squareUnitModulus]
  rw [show (⊥ : Ideal (𝓞 F)) = 0 from rfl]
  exact Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ v.prime.ne_zero)

private theorem prime_dvd_prime_pow_iff {p q : Ideal (𝓞 F)} (hp : Prime p) (hq : Prime q)
    (n : ℕ) : p ∣ q ^ n ↔ p = q ∧ 1 ≤ n := by
  have hp' : p.IsPrime := Ideal.isPrime_of_prime hp
  have hq' : q.IsPrime := Ideal.isPrime_of_prime hq
  constructor
  · intro h
    have hn : n ≠ 0 := by
      rintro rfl
      have h1 : (⊤ : Ideal (𝓞 F)) ≤ p := Ideal.dvd_iff_le.mp (by simpa using h)
      exact hp'.ne_top (top_le_iff.mp h1)
    have hpq : p ∣ q := hp.dvd_of_dvd_pow h
    exact ⟨(hq'.isMaximal hq.ne_zero |>.eq_of_le hp'.ne_top (Ideal.dvd_iff_le.mp hpq)).symm,
      Nat.one_le_iff_ne_zero.mpr hn⟩
  · intro h
    rw [h.1]
    exact dvd_pow_self q (Nat.one_le_iff_ne_zero.mp h.2)

theorem squareUnitModulus_support (Sf : Finset (HeightOneSpectrum (𝓞 F)))
    (r : HeightOneSpectrum (𝓞 F) → ℕ)
    (hr : ∀ v : HeightOneSpectrum (𝓞 F), v ∈ Sf → 1 ≤ r v)
    (v : HeightOneSpectrum (𝓞 F)) :
    squareUnitModulus Sf r ≤ v.asIdeal ↔ v ∈ Sf := by
  rw [← Ideal.dvd_iff_le, squareUnitModulus, Prime.dvd_finsetProd_iff v.prime]
  constructor
  · rintro ⟨w, hw, hdvd⟩
    obtain ⟨hvw, -⟩ := (prime_dvd_prime_pow_iff v.prime w.prime (r w)).mp hdvd
    have hv : v = w := HeightOneSpectrum.ext hvw
    rwa [hv]
  · intro hv
    exact ⟨v, hv, (prime_dvd_prime_pow_iff v.prime v.prime (r v)).mpr ⟨rfl, hr v hv⟩⟩

theorem squareUnitModulus_primeSupport (Sf : Finset (HeightOneSpectrum (𝓞 F)))
    (r : HeightOneSpectrum (𝓞 F) → ℕ)
    (hr : ∀ v : HeightOneSpectrum (𝓞 F), v ∈ Sf → 1 ≤ r v) :
    idealPrimeSupport (squareUnitModulus Sf r) = Sf.image HeightOneSpectrum.asIdeal := by
  have hne : squareUnitModulus Sf r ≠ ⊥ := squareUnitModulus_ne_bot Sf r
  ext q
  rw [idealPrimeSupport, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hne,
    Finset.mem_image]
  constructor
  · rintro ⟨hq, hle⟩
    have hq0 : q ≠ ⊥ := fun h => hne (le_bot_iff.mp (h ▸ hle))
    exact ⟨⟨q, hq, hq0⟩,
      (squareUnitModulus_support Sf r hr ⟨q, hq, hq0⟩).mp hle, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.isPrime, (squareUnitModulus_support Sf r hr v).mpr hv⟩

def uniformSquareUnitModulus (Sf : Finset (HeightOneSpectrum (𝓞 F))) :
    Ideal (𝓞 F) :=
  squareUnitModulus Sf squareUnitDepth

theorem uniformSquareUnitModulus_spec (Sf : Finset (HeightOneSpectrum (𝓞 F))) :
    uniformSquareUnitModulus Sf ≠ ⊥ ∧
      (∀ v : HeightOneSpectrum (𝓞 F),
        uniformSquareUnitModulus Sf ≤ v.asIdeal ↔ v ∈ Sf) ∧
      idealPrimeSupport (uniformSquareUnitModulus Sf) = Sf.image HeightOneSpectrum.asIdeal := by
  exact ⟨squareUnitModulus_ne_bot Sf squareUnitDepth,
    fun v => squareUnitModulus_support Sf squareUnitDepth
      (fun w _ => (squareUnitDepth_bounds w).1) v,
    squareUnitModulus_primeSupport Sf squareUnitDepth
      (fun w _ => (squareUnitDepth_bounds w).1)⟩

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.SIntegerResidueCharacters
section






open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.Detector.FixedSResidue

noncomputable section

variable {F : Type} [Field F] [NumberField F]

abbrev FullLocalCharacters (A : SArithmeticData F) :=
  ((w : InfinitePlace F) → (w.Completionˣ →* ℂˣ)) ×
    ((v : {v // v ∈ A.Sf}) → ((v.val.adicCompletion F)ˣ →* ℂˣ))

def HasFiniteOrder (A : SArithmeticData F) (σ : FullLocalCharacters A) : Prop :=
  ∃ k : ℕ, 0 < k ∧
    (∀ (w : InfinitePlace F) (x : w.Completionˣ), σ.1 w x ^ k = 1) ∧
    (∀ (v : {v // v ∈ A.Sf}) (x : (v.val.adicCompletion F)ˣ), σ.2 v x ^ k = 1)

abbrev NonzeroSInteger (A : SArithmeticData F) := {n : A.R // n ≠ 0}

def fieldUnit (A : SArithmeticData F) (n : NonzeroSInteger A) : Fˣ :=
  Units.mk0 (n.val : F) (by
    intro h
    apply n.property
    exact Subtype.ext h)

def localInverseProduct (A : SArithmeticData F) (σ : FullLocalCharacters A)
    (n : NonzeroSInteger A) : ℂ :=
  (∏ w : InfinitePlace F, ((σ.1 w ((A.diagonal (fieldUnit A n)).1 w) : ℂ)⁻¹)) *
    ∏ v : {v // v ∈ A.Sf}, ((σ.2 v ((A.diagonal (fieldUnit A n)).2 v) : ℂ)⁻¹)

def ConductorSplit (A : SArithmeticData F)
    (f fS qO : Ideal (𝓞 F)) : Prop :=
  f ≠ ⊥ ∧ fS ≠ ⊥ ∧ qO ≠ ⊥ ∧ f = fS * qO ∧
    (∀ v : HeightOneSpectrum (𝓞 F), fS ≤ v.asIdeal → v ∈ A.Sf) ∧
    qO ⊔ A.cS = ⊤

def residueModulus (A : SArithmeticData F) (qO : Ideal (𝓞 F)) : Ideal A.R :=
  Ideal.map (algebraMap (𝓞 F) A.R) qO

abbrev ResidueCharacter (A : SArithmeticData F) (q : Ideal A.R) :=
  (A.R ⧸ q)ˣ →* ℂˣ

def residueZeroExtension (A : SArithmeticData F) (q : Ideal A.R)
    (lam : ResidueCharacter A q) : MulChar (A.R ⧸ q) ℂ :=
  MulChar.ofUnitHom lam

def ExteriorDecomposition (A : SArithmeticData F)
    (f : Ideal (𝓞 F)) (omega : RayClassCharacter F f)
    (sigma : FullLocalCharacters A) (q : Ideal A.R)
    (lam : ResidueCharacter A q) : Prop :=
  ∀ (a : A.Exterior) (n : NonzeroSInteger A),
    Ideal.span {n.val} = A.extendIdeal a →
      omega a.val = localInverseProduct A sigma n *
        residueZeroExtension A q lam (Ideal.Quotient.mk q n.val)

theorem infiniteComponent_norm (A : SArithmeticData F)
    (σ : FullLocalCharacters A) (hσ : HasFiniteOrder A σ)
    (w : InfinitePlace F) (x : w.Completionˣ) : ‖(σ.1 w x : ℂ)‖ = 1 := by
  obtain ⟨k, hk, hi, _⟩ := hσ
  exact Complex.norm_eq_one_of_pow_eq_one
    (by simpa using congrArg (fun u : ℂˣ => (u : ℂ)) (hi w x)) (Nat.ne_of_gt hk)

theorem finiteComponent_norm (A : SArithmeticData F)
    (σ : FullLocalCharacters A) (hσ : HasFiniteOrder A σ)
    (v : {v // v ∈ A.Sf}) (x : (v.val.adicCompletion F)ˣ) :
    ‖(σ.2 v x : ℂ)‖ = 1 := by
  obtain ⟨k, hk, _, hf⟩ := hσ
  exact Complex.norm_eq_one_of_pow_eq_one
    (by simpa using congrArg (fun u : ℂˣ => (u : ℂ)) (hf v x)) (Nat.ne_of_gt hk)

theorem localInverseProduct_norm (A : SArithmeticData F)
    (σ : FullLocalCharacters A) (hσ : HasFiniteOrder A σ)
    (n : NonzeroSInteger A) : ‖localInverseProduct A σ n‖ = 1 := by
  simp [localInverseProduct, norm_mul, norm_prod, norm_inv,
    infiniteComponent_norm A σ hσ, finiteComponent_norm A σ hσ]

theorem conductorSplit_norm_le (A : SArithmeticData F)
    (f fS qO : Ideal (𝓞 F)) (hf : ConductorSplit A f fS qO) :
    Ideal.absNorm qO ≤ Ideal.absNorm f := by
  obtain ⟨hf0, _, _, hfactor, _⟩ := hf
  have hpos : 0 < Ideal.absNorm f :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hf0)
  apply Nat.le_of_dvd hpos
  apply Ideal.absNorm_dvd_absNorm_of_le
  rw [hfactor]
  exact Ideal.mul_le_right

@[simp]
theorem residueZeroExtension_unit (A : SArithmeticData F) (q : Ideal A.R)
    (lam : ResidueCharacter A q) (x : (A.R ⧸ q)ˣ) :
    residueZeroExtension A q lam (x : A.R ⧸ q) = (lam x : ℂ) :=
  MulChar.ofUnitHom_coe lam x

theorem residueZeroExtension_top (A : SArithmeticData F)
    (lam : ResidueCharacter A ⊤) (x : A.R ⧸ (⊤ : Ideal A.R)) :
    residueZeroExtension A ⊤ lam x = 1 := by
  have hx : x = 1 := Subsingleton.elim _ _
  rw [hx, map_one]

end
end DedekindZetaZeroFree.Detector.FixedSResidue

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.ExteriorResidueCharacterInjectivity
section







open scoped NumberField Classical
open NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace DedekindZetaZeroFree.Detector.FixedSInjectivity

noncomputable section

open FixedSResidue

variable {F : Type} [Field F] [NumberField F]

def ExteriorPrincipalization (A : SArithmeticData F) : Prop :=
  ∀ a : A.Exterior, ∃ n : NonzeroSInteger A,
    Ideal.span {n.val} = A.extendIdeal a

def SPrimeCompatibility (A : SArithmeticData F)
    (f : Ideal (𝓞 F)) (omega : RayClassCharacter F f)
    (sigma : FullLocalCharacters A) : Prop :=
  ∀ v : {v // v ∈ A.Sf},
    (∀ x : (v.val.adicCompletion F)ˣ,
      CRTLocalHigherUnits F v.val (idealPrimeExponent v.val.asIdeal f) x →
        sigma.2 v x = 1) ∧
    (∀ k : ℕ, k < idealPrimeExponent v.val.asIdeal f →
      ∃ x : (v.val.adicCompletion F)ˣ,
        CRTLocalHigherUnits F v.val k x ∧ sigma.2 v x ≠ 1) ∧
    (v.val.asIdeal ⊔ f = ⊤ →
      ∀ pi : (v.val.adicCompletion F)ˣ,
        ‖(pi : v.val.adicCompletion F)‖ = (Ideal.absNorm v.val.asIdeal : ℝ)⁻¹ →
        omega v.val.asIdeal = (sigma.2 v pi : ℂ))

private theorem exponent_zero_iff (v : HeightOneSpectrum (𝓞 F))
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥) :
    idealPrimeExponent v.asIdeal f = 0 ↔ v.asIdeal ⊔ f = ⊤ := by
  rw [idealPrimeExponent, Multiset.count_eq_zero]
  rw [mem_normalizedFactors_iff hf]
  simp only [v.prime, true_and, Ideal.dvd_iff_le]
  constructor
  · intro h
    exact (Ideal.isMaximal_def.mp v.isMaximal).2 _ (show v.asIdeal < v.asIdeal ⊔ f from
      lt_of_le_of_ne le_sup_left (by
        intro he
        exact h (he ▸ le_sup_right)))
  · intro h hle
    have : v.asIdeal ⊔ f = v.asIdeal := sup_eq_left.mpr hle
    exact v.isPrime.ne_top (this.symm.trans h)

private theorem exponent_eq (A : SArithmeticData F) (sigma : FixedSResidue.FullLocalCharacters A)
    (f₁ f₂ : Ideal (𝓞 F)) (o₁ : RayClassCharacter F f₁) (o₂ : RayClassCharacter F f₂)
    (h₁ : SPrimeCompatibility A f₁ o₁ sigma) (h₂ : SPrimeCompatibility A f₂ o₂ sigma)
    (v : {v // v ∈ A.Sf}) :
    idealPrimeExponent v.val.asIdeal f₁ = idealPrimeExponent v.val.asIdeal f₂ := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨x, hx, hn⟩ := (h₁ v).2.1 _ h
    exact hn ((h₂ v).1 x hx)
  · by_contra! h
    obtain ⟨x, hx, hn⟩ := (h₂ v).2.1 _ h
    exact hn ((h₁ v).1 x hx)

private theorem uniformizer_exists (v : HeightOneSpectrum (𝓞 F)) :
    ∃ pi : (v.adicCompletion F)ˣ,
      ‖(pi : v.adicCompletion F)‖ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
  obtain ⟨r, hr⟩ := v.valuation_exists_uniformizer F
  have hr0 : r ≠ 0 := by
    intro h
    have hz : (v.valuation F) r = 0 := by simp [h]
    rw [hr] at hz
    exact WithZero.coe_ne_zero hz
  refine ⟨Units.map (FinitePlace.embedding v).toMonoidHom (Units.mk0 r hr0), ?_⟩
  change ‖FinitePlace.embedding v r‖ = _
  rw [FinitePlace.norm_embedding', hr]
  simp [WithZeroMulInt.toNNReal]

private theorem exterior_prime (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) : v.asIdeal ⊔ A.cS = ⊤ := by
  apply Ideal.sup_prod_eq_top
  intro w hw
  apply v.isMaximal.coprime_of_ne w.isMaximal
  intro he
  exact hv (HeightOneSpectrum.ext he ▸ hw)

private theorem s_prime_eq (A : SArithmeticData F) (sigma : FixedSResidue.FullLocalCharacters A)
    (f₁ f₂ : Ideal (𝓞 F)) (hf₁ : f₁ ≠ ⊥) (hf₂ : f₂ ≠ ⊥)
    (o₁ : RayClassCharacter F f₁) (o₂ : RayClassCharacter F f₂)
    (h₁ : SPrimeCompatibility A f₁ o₁ sigma) (h₂ : SPrimeCompatibility A f₂ o₂ sigma)
    (v : {v // v ∈ A.Sf}) : o₁ v.val.asIdeal = o₂ v.val.asIdeal := by
  have he := exponent_eq A sigma f₁ f₂ o₁ o₂ h₁ h₂ v
  have hc : v.val.asIdeal ⊔ f₁ = ⊤ ↔ v.val.asIdeal ⊔ f₂ = ⊤ := by
    rw [← exponent_zero_iff v.val f₁ hf₁, ← exponent_zero_iff v.val f₂ hf₂, he]
  by_cases hv : v.val.asIdeal ⊔ f₁ = ⊤
  · obtain ⟨pi, hpi⟩ := uniformizer_exists v.val
    rw [(h₁ v).2.2 hv pi hpi, (h₂ v).2.2 (hc.mp hv) pi hpi]
  · have hv₂ : v.val.asIdeal ⊔ f₂ ≠ ⊤ := fun h => hv (hc.mpr h)
    rw [(o₁.eq_zero_iff' _).mpr (Or.inr hv), (o₂.eq_zero_iff' _).mpr (Or.inr hv₂)]

 def charHom (f : Ideal (𝓞 F)) (o : RayClassCharacter F f) :
    Ideal (𝓞 F) →* ℂ where
  toFun := o.toFun
  map_one' := by simpa using o.map_top'
  map_mul' := o.map_mul'

theorem ideal_character_eq (A : SArithmeticData F)
    (hprincipal : ExteriorPrincipalization A)
    (sigma : FullLocalCharacters A) (hsigma : HasFiniteOrder A sigma)
    (f₁ f₂ fS₁ fS₂ qO : Ideal (𝓞 F))
    (omega₁ : RayClassCharacter F f₁) (omega₂ : RayClassCharacter F f₂)
    (hprimitive₁ : omega₁.IsPrimitive) (hprimitive₂ : omega₂.IsPrimitive)
    (hsplit₁ : ConductorSplit A f₁ fS₁ qO)
    (hsplit₂ : ConductorSplit A f₂ fS₂ qO)
    (hlocal₁ : SPrimeCompatibility A f₁ omega₁ sigma)
    (hlocal₂ : SPrimeCompatibility A f₂ omega₂ sigma)
    (lam₁ lam₂ : ResidueCharacter A (residueModulus A qO))
    (hbridge₁ : ExteriorDecomposition A f₁ omega₁ sigma (residueModulus A qO) lam₁)
    (hbridge₂ : ExteriorDecomposition A f₂ omega₂ sigma (residueModulus A qO) lam₂)
    (hlam : lam₁ = lam₂) :
    omega₁.toFun = omega₂.toFun := by
  subst lam₂
  have hp : ∀ p : Ideal (𝓞 F), Prime p → omega₁ p = omega₂ p := by
    intro p hp
    let v : HeightOneSpectrum (𝓞 F) := ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    by_cases hv : v ∈ A.Sf
    · exact s_prime_eq A sigma f₁ f₂ hsplit₁.1 hsplit₂.1 omega₁ omega₂ hlocal₁ hlocal₂ ⟨v, hv⟩
    · let a : A.Exterior := ⟨p, hp.ne_zero, exterior_prime A v hv⟩
      obtain ⟨n, hn⟩ := hprincipal a
      exact (hbridge₁ a n hn).trans (hbridge₂ a n hn).symm
  funext I
  by_cases hI : I = ⊥
  · subst I
    exact ((omega₁.eq_zero_iff' _).mpr (Or.inl rfl)).trans
      ((omega₂.eq_zero_iff' _).mpr (Or.inl rfl)).symm
  · have hprod : (normalizedFactors I).prod = I := by
      simpa using prod_normalizedFactors_eq hI
    change charHom f₁ omega₁ I = charHom f₂ omega₂ I
    rw [← hprod, map_multiset_prod, map_multiset_prod]
    congr 1
    apply Multiset.map_congr rfl
    intro p hpI
    exact hp p (prime_of_normalized_factor p hpI)

end
end DedekindZetaZeroFree.Detector.FixedSInjectivity

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.ResidueConductorMinimality
section








open scoped NumberField Classical

namespace DedekindZetaZeroFree.Detector.FixedSResidue

noncomputable section

variable {F : Type} [Field F] [NumberField F]

def unitReduction (A : SArithmeticData F) (q q' : Ideal A.R)
    (hqq' : q ≤ q') : (A.R ⧸ q)ˣ →* (A.R ⧸ q')ˣ :=
  Units.map (Ideal.Quotient.factor hqq').toMonoidHom

def FactorsThrough (A : SArithmeticData F) (q q' : Ideal A.R)
    (hqq' : q ≤ q') (lam : ResidueCharacter A q) : Prop :=
  ∃ lam' : ResidueCharacter A q',
    ∀ u : (A.R ⧸ q)ˣ, lam u = lam' (unitReduction A q q' hqq' u)

def IsConductorMinimal (A : SArithmeticData F) (q : Ideal A.R)
    (lam : ResidueCharacter A q) : Prop :=
  ∀ (q' : Ideal A.R) (hqq' : q < q'),
    ¬ FactorsThrough A q q' hqq'.le lam

def SLocalConductorTrivial (A : SArithmeticData F)
    (fS : Ideal (𝓞 F)) (sigma : FullLocalCharacters A) : Prop :=
  ∀ (alpha : 𝓞 F) (n : NonzeroSInteger A),
    (n.val : F) = (alpha : F) → alpha - 1 ∈ fS →
      Ideal.span {alpha} ⊔ A.cS = ⊤ → localInverseProduct A sigma n = 1

private theorem unit_mk_of_coprime {R : Type*} [CommRing R]
    (q : Ideal R) (x : R) (hc : Ideal.span {x} ⊔ q = ⊤) :
    IsUnit (Ideal.Quotient.mk q x) := by
  have h : Ideal.map (Ideal.Quotient.mk q) (Ideal.span {x}) = ⊤ := by
    have hh := congrArg (Ideal.map (Ideal.Quotient.mk q)) hc
    simpa only [Ideal.map_sup, Ideal.map_top, Ideal.map_quotient_self, sup_bot_eq] using hh
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top] at h
  exact h

theorem exterior_principal_value_one_of_factorization
    (A : SArithmeticData F) (f fS qO : Ideal (𝓞 F))
    (omega : RayClassCharacter F f)
    (sigma : FullLocalCharacters A)
    (lam : ResidueCharacter A (residueModulus A qO))
    (hdecomp : ExteriorDecomposition A f omega sigma (residueModulus A qO) lam)
    (hlocal : SLocalConductorTrivial A fS sigma)
    (q' : Ideal A.R) (hqq' : residueModulus A qO ≤ q')
    (hfactor : FactorsThrough A (residueModulus A qO) q' hqq' lam)
    (alpha : 𝓞 F) (ha : alpha ≠ 0) (haS : Ideal.span {alpha} ⊔ A.cS = ⊤)
    (hafS : alpha - 1 ∈ fS)
    (haq : Ideal.span {alpha} ⊔ qO = ⊤)
    (haq' : algebraMap (𝓞 F) A.R (alpha - 1) ∈ q') :
    omega (Ideal.span {alpha}) = 1 := by
  let n : NonzeroSInteger A := ⟨algebraMap (𝓞 F) A.R alpha, by
    exact (FaithfulSMul.algebraMap_injective (𝓞 F) A.R).ne ha⟩
  let a : A.Exterior := ⟨Ideal.span {alpha}, Ideal.span_singleton_eq_bot.not.mpr ha, haS⟩
  have he : Ideal.span {n.val} = A.extendIdeal a := by
    simp [SArithmeticData.extendIdeal, a, n, Ideal.map_span]
  have hv := hdecomp a n he
  have hl := hlocal alpha n rfl hafS haS
  have hc : Ideal.span {n.val} ⊔ residueModulus A qO = ⊤ := by
    have hh := congrArg (Ideal.map (algebraMap (𝓞 F) A.R)) haq
    simpa only [Ideal.map_sup, Ideal.map_top, Ideal.map_span, Set.image_singleton, n, residueModulus] using hh
  obtain ⟨u, hu⟩ := unit_mk_of_coprime (residueModulus A qO) n.val hc
  have hr : unitReduction A (residueModulus A qO) q' hqq' u = 1 := by
    apply Units.ext
    change Ideal.Quotient.factor hqq' (u : A.R ⧸ residueModulus A qO) = 1
    rw [hu]
    change Ideal.Quotient.mk q' n.val = Ideal.Quotient.mk q' 1
    apply Ideal.Quotient.eq.mpr
    simpa [n] using haq'
  obtain ⟨lam', hlam'⟩ := hfactor
  have hlu : lam u = 1 := by rw [hlam', hr, map_one]
  change omega (Ideal.span {alpha}) = _ at hv
  rw [hl, one_mul, ← hu, residueZeroExtension_unit, hlu] at hv
  exact hv.trans (by simp)

private theorem lift_divisor (A : SArithmeticData F) (qO : Ideal (𝓞 F))
    (hq0 : qO ≠ ⊥) (hq : qO ⊔ A.cS = ⊤) (q' : Ideal A.R)
    (hlt : residueModulus A qO < q') :
    ∃ Q : Ideal (𝓞 F), qO < Q ∧ residueModulus A Q = q' := by
  let qo : A.Exterior := ⟨qO, hq0, hq⟩
  have hq' : q' ≠ ⊥ := ne_bot_of_gt (lt_of_le_of_lt bot_le hlt)
  let Q := A.exteriorIdealEquiv.symm ⟨q', hq'⟩
  have heQ : A.extendIdeal Q = q' := by
    rw [← A.exteriorIdealEquiv_apply Q]
    exact congrArg Subtype.val (A.exteriorIdealEquiv.apply_symm_apply ⟨q', hq'⟩)
  let B : A.Exterior := ⟨qO ⊔ Q.val, ne_bot_of_le_ne_bot hq0 le_sup_left,
    (le_antisymm le_top (by calc
      ⊤ = qO ⊔ A.cS := hq.symm
      _ ≤ (qO ⊔ Q.val) ⊔ A.cS := sup_le_sup_right le_sup_left _))⟩
  have heB : A.extendIdeal B = q' := by
    change Ideal.map _ (qO ⊔ Q.val) = q'
    rw [Ideal.map_sup]
    change residueModulus A qO ⊔ A.extendIdeal Q = q'
    rw [heQ, sup_eq_right.mpr hlt.le]
  have hBQ : B = Q := A.exteriorIdealEquiv.injective (Subtype.ext (by
    rw [A.exteriorIdealEquiv_apply, A.exteriorIdealEquiv_apply, heB, heQ]))
  have hle : qO ≤ Q.val := (show qO ≤ B.val from le_sup_left).trans_eq
    (congrArg Subtype.val hBQ)
  refine ⟨Q.val, lt_of_le_of_ne hle ?_, heQ⟩
  intro he
  apply ne_of_lt hlt
  exact (congrArg (residueModulus A) he).trans heQ

private theorem coprime_of_sub_one_mem {R : Type*} [CommRing R]
    (m : Ideal R) (a : R) (h : a - 1 ∈ m) : Ideal.span {a} ⊔ m = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have ha : a ∈ Ideal.span {a} ⊔ m := Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)
  have hb : a - 1 ∈ Ideal.span {a} ⊔ m := Ideal.mem_sup_right h
  simpa using (Ideal.span {a} ⊔ m).sub_mem ha hb

private theorem exterior_representative (A : SArithmeticData F)
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊤) (a : 𝓞 F)
    (hc : Ideal.span {a} ⊔ f = ⊤) :
    ∃ b : 𝓞 F, b ≠ 0 ∧ b - a ∈ f ∧ Ideal.span {b} ⊔ A.cS = ⊤ := by
  let s := A.Sf.filter (fun v => ¬ f ≤ v.asIdeal)
  let B : Ideal (𝓞 F) := ∏ v ∈ s, v.asIdeal
  have hcop : f ⊔ B = ⊤ := by
    apply Ideal.sup_prod_eq_top
    intro v hv
    have hn : ¬ f ≤ v.asIdeal := (Finset.mem_filter.mp hv).2
    rw [sup_comm]
    exact (Ideal.isMaximal_def.mp v.isMaximal).2 _
      (lt_of_le_of_ne le_sup_left (fun he => hn (he ▸ le_sup_right)))
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp
    (show (1 : 𝓞 F) ∈ f ⊔ B by rw [hcop]; trivial)
  let b : 𝓞 F := a * y + x
  have hba : b - a ∈ f := by
    have he : b - a = (1 - a) * x := by dsimp [b]; linear_combination a * hxy
    rw [he]
    exact f.mul_mem_left _ hx
  have hb1 : b - 1 ∈ B := by
    have he : b - 1 = (a - 1) * y := by dsimp [b]; linear_combination hxy
    rw [he]
    exact B.mul_mem_left _ hy
  have hbc : Ideal.span {b} ⊔ f = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    have hab : a ∈ Ideal.span {b} ⊔ f := by
      have h1 : b ∈ Ideal.span {b} ⊔ f := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
      have h2 : b - a ∈ Ideal.span {b} ⊔ f := Ideal.mem_sup_right hba
      simpa using (Ideal.span {b} ⊔ f).sub_mem h1 h2
    have hle : Ideal.span {a} ⊔ f ≤ Ideal.span {b} ⊔ f :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hab) le_sup_right
    exact hle (by rw [hc]; trivial)
  have hb0 : b ≠ 0 := by
    intro hb
    apply hf
    simpa [hb] using hbc
  refine ⟨b, hb0, hba, ?_⟩
  apply Ideal.sup_prod_eq_top
  intro v hv
  by_cases hfv : f ≤ v.asIdeal
  · apply top_unique
    calc
      ⊤ = Ideal.span {b} ⊔ f := hbc.symm
      _ ≤ Ideal.span {b} ⊔ v.asIdeal := sup_le_sup_left hfv _
  · apply coprime_of_sub_one_mem
    have hvB : B ≤ v.asIdeal := by
      apply le_trans (Ideal.prod_le_inf (s := s) (f := fun w => w.asIdeal))
      exact Finset.inf_le (by simp [s, hfv, hv])
    exact hvB hb1

private theorem no_real_embedding (A : SArithmeticData F) (phi : F →+* ℝ) : False := by
  have hp : phi A.zeta12 ^ 6 = -1 := by simpa using congrArg phi A.zeta12_pow_six
  have hn := sq_nonneg (phi A.zeta12 ^ 3)
  rw [← pow_mul] at hn
  norm_num at hn
  linarith

 theorem principal_value_congr
    (A : SArithmeticData F) (f : Ideal (𝓞 F)) (omega : RayClassCharacter F f)
    (alpha beta : 𝓞 F) (ha : alpha ≠ 0) (hb : beta ≠ 0)
    (hac : Ideal.span {alpha} ⊔ f = ⊤) (hc : alpha - beta ∈ f) :
    omega (Ideal.span {alpha}) = omega (Ideal.span {beta}) := by
  have hpos (x : 𝓞 F) : ∀ phi : F →+* ℝ, 0 < phi (x : F) := by
    intro phi
    exact (no_real_embedding A phi).elim
  by_cases hft : f = ⊤
  · rw [omega.map_span' alpha ha (by simp [hft]) (hpos alpha),
        omega.map_span' beta hb (by simp [hft]) (hpos beta)]
  obtain ⟨u, hu⟩ := unit_mk_of_coprime f alpha hac
  obtain ⟨gamma, hg⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (𝓞 F ⧸ f)ˣ).val
  have haeq : Ideal.Quotient.mk f (alpha * gamma) = 1 := by
    rw [map_mul, ← hu, hg]
    exact u.val_inv
  have hag : alpha * gamma - 1 ∈ f := Ideal.Quotient.eq.mp (by simpa using haeq)
  have hg0 : gamma ≠ 0 := by
    intro h
    subst gamma
    have h1 : (1 : 𝓞 F) ∈ f := by simpa using f.neg_mem hag
    exact hft (Ideal.eq_top_of_isUnit_mem f h1 isUnit_one)
  have hbeq : Ideal.Quotient.mk f beta = Ideal.Quotient.mk f alpha :=
    (Ideal.Quotient.eq.mpr hc).symm
  have hbg : beta * gamma - 1 ∈ f := by
    apply Ideal.Quotient.eq.mp
    simpa only [map_mul, map_one, hbeq] using haeq
  have hoa : omega (Ideal.span {alpha * gamma}) = 1 :=
    omega.map_span' _ (mul_ne_zero ha hg0) hag (hpos _)
  have hob : omega (Ideal.span {beta * gamma}) = 1 :=
    omega.map_span' _ (mul_ne_zero hb hg0) hbg (hpos _)
  rw [← Ideal.span_singleton_mul_span_singleton, omega.map_mul'] at hoa hob
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hoa) (hoa.trans hob.symm)

theorem hecke_conductor_implies_residue_minimality
    (A : SArithmeticData F) (f fS qO : Ideal (𝓞 F))
    (omega : RayClassCharacter F f) (hprimitive : omega.IsPrimitive)
    (hsplit : ConductorSplit A f fS qO)
    (sigma : FullLocalCharacters A) (horder : HasFiniteOrder A sigma)
    (lam : ResidueCharacter A (residueModulus A qO))
    (hdecomp : ExteriorDecomposition A f omega sigma (residueModulus A qO) lam)
    (hlocal : SLocalConductorTrivial A fS sigma) :
    IsConductorMinimal A (residueModulus A qO) lam := by
  intro q' hlt hfactor
  obtain ⟨hf0, hfS0, hqO0, hsplit, hS, hqS⟩ := hsplit
  obtain ⟨Q, hQ, heQ⟩ := lift_divisor A qO hqO0 hqS q' hlt
  have hff' : f < fS * Q := by
    rw [hsplit]
    exact mul_lt_mul_of_pos_left hQ (bot_lt_iff_ne_bot.mpr hfS0)
  have hf : f ≠ ⊤ := ne_top_of_lt hff'
  obtain ⟨a, ha, ham, hpos, hc, hne⟩ := hprimitive (fS * Q) hff'
  obtain ⟨b, hb, hba, hbS⟩ := exterior_representative A f hf a hc
  have hbf : Ideal.span {b} ⊔ f = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    have hab : a ∈ Ideal.span {b} ⊔ f := by
      have h1 : b ∈ Ideal.span {b} ⊔ f := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
      have h2 : b - a ∈ Ideal.span {b} ⊔ f := Ideal.mem_sup_right hba
      simpa using (Ideal.span {b} ⊔ f).sub_mem h1 h2
    have hle : Ideal.span {a} ⊔ f ≤ Ideal.span {b} ⊔ f :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hab) le_sup_right
    exact hle (by rw [hc]; trivial)
  have hbm : b - 1 ∈ fS * Q := by
    have hba' : b - a ∈ fS * Q := hff'.le hba
    convert (fS * Q).add_mem hba' ham using 1 <;> ring
  have hbq : Ideal.span {b} ⊔ qO = ⊤ := by
    apply top_unique
    calc
      ⊤ = Ideal.span {b} ⊔ f := hbf.symm
      _ ≤ Ideal.span {b} ⊔ qO := sup_le_sup_left (by rw [hsplit]; exact Ideal.mul_le_right) _
  have hone : omega (Ideal.span {b}) = 1 :=
    exterior_principal_value_one_of_factorization A f fS qO omega sigma lam hdecomp hlocal
      q' hlt.le hfactor b hb hbS (Ideal.mul_le_left hbm) hbq (by
        rw [← heQ]
        exact Ideal.mem_map_of_mem (algebraMap (𝓞 F) A.R) (Ideal.mul_le_right hbm))
  exact hne ((principal_value_congr A f omega a b ha hb hc (by simpa using f.neg_mem hba)).trans hone)

theorem nonunit_stabilizer_witness (A : SArithmeticData F) (q : Ideal A.R)
    [Finite (A.R ⧸ q)] (lam : ResidueCharacter A q)
    (hminimal : IsConductorMinimal A q lam)
    (x : A.R ⧸ q) (hx : ¬ IsUnit x) :
    ∃ u : (A.R ⧸ q)ˣ, (u : A.R ⧸ q) * x = x ∧ lam u ≠ 1 := by
  let J : Ideal (A.R ⧸ q) :=
    (Submodule.span (A.R ⧸ q) {x}).annihilator
  have hJ (y : A.R ⧸ q) : y ∈ J ↔ y * x = 0 := by
    exact Submodule.mem_annihilator_span_singleton x y
  let q' : Ideal A.R := Ideal.comap (Ideal.Quotient.mk q) J
  have hle : q ≤ q' := by
    intro y hy
    change Ideal.Quotient.mk q y ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hy]
    exact J.zero_mem
  have hlt : q < q' := by
    refine lt_of_le_of_ne hle ?_
    intro he
    apply hx
    apply IsRightRegular.isUnit_of_finite
    intro a b hab
    change a * x = b * x at hab
    have hz : (a - b) * x = 0 := by rw [sub_mul, hab, sub_self]
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (a - b)
    have hymem : y ∈ q' := (hJ _).mpr (hy.symm ▸ hz)
    rw [← he] at hymem
    have : a - b = 0 := hy.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hymem)
    exact sub_eq_zero.mp this
  by_contra hn
  have htrivial : ∀ u : (A.R ⧸ q)ˣ, (u : A.R ⧸ q) * x = x → lam u = 1 := by
    intro u hu
    by_contra hl
    exact hn ⟨u, hu, hl⟩
  let rho := unitReduction A q q' hle
  have hker : rho.ker ≤ lam.ker := by
    intro u hu
    apply htrivial u
    change rho u = 1 at hu
    have hval := congrArg (fun v : (A.R ⧸ q')ˣ => (v : A.R ⧸ q')) hu
    have hmem : (u : A.R ⧸ q) - 1 ∈ J := by
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (u : A.R ⧸ q)
      have he : Ideal.Quotient.mk q' y = Ideal.Quotient.mk q' 1 := by
        simpa [rho, unitReduction, ← hy] using hval
      have hm : y - 1 ∈ q' := Ideal.Quotient.eq.mp he
      change Ideal.Quotient.mk q (y - 1) ∈ J at hm
      rw [RingHom.map_sub, hy, RingHom.map_one] at hm
      exact hm
    have hz := (hJ _).mp hmem
    rw [sub_mul, one_mul] at hz
    exact sub_eq_zero.mp hz
  let rr := rho.rangeRestrict
  have hker' : rr.ker ≤ lam.ker := by simpa [rr] using hker
  let lc : rho.range →* ℂˣ := rr.liftOfSurjective rho.rangeRestrict_surjective ⟨lam, hker'⟩
  letI : Finite (A.R ⧸ q') :=
    Finite.of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
  obtain ⟨lext, hext⟩ := MonoidHom.domRestrict_surjective (G := (A.R ⧸ q')ˣ) ℂ rho.range lc
  apply hminimal q' hlt
  refine ⟨lext, ?_⟩
  intro u
  have he := congrArg (fun c : rho.range →* ℂˣ => c (rr u)) hext
  have hlc : lc (rr u) = lam u :=
    rr.liftOfRightInverse_comp_apply _ _ _ _
  exact hlc.symm.trans he.symm

private theorem finite_residueModulus (A : SArithmeticData F)
    (qO : Ideal (NumberField.RingOfIntegers F)) (hqO : qO ≠ ⊥) :
    Finite (A.R ⧸ residueModulus A qO) := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hqO
  let b : A.R := algebraMap (𝓞 F) A.R a
  have hb : b ≠ 0 := by
    intro h
    apply ha0
    exact (FaithfulSMul.algebraMap_injective (𝓞 F) A.R) h
  letI := (sProductModulus_eq_principalIdeal_index F A.Sf b hb).1
  have hle : Ideal.span {b} ≤ residueModulus A qO := by
    apply Ideal.span_le.mpr
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    exact Ideal.mem_map_of_mem (algebraMap (𝓞 F) A.R) ha
  exact Finite.of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)

theorem hecke_nonunit_stabilizer_witness
    (A : SArithmeticData F) (f fS qO : Ideal (𝓞 F))
    (omega : RayClassCharacter F f) (hprimitive : omega.IsPrimitive)
    (hsplit : ConductorSplit A f fS qO)
    (sigma : FullLocalCharacters A) (horder : HasFiniteOrder A sigma)
    (lam : ResidueCharacter A (residueModulus A qO))
    (hdecomp : ExteriorDecomposition A f omega sigma (residueModulus A qO) lam)
    (hlocal : SLocalConductorTrivial A fS sigma)
    (x : A.R ⧸ residueModulus A qO) (hx : ¬ IsUnit x) :
    ∃ u : (A.R ⧸ residueModulus A qO)ˣ,
      (u : A.R ⧸ residueModulus A qO) * x = x ∧ lam u ≠ 1 := by
  letI := finite_residueModulus A qO hsplit.2.2.1
  exact nonunit_stabilizer_witness A (residueModulus A qO) lam
    (hecke_conductor_implies_residue_minimality A f fS qO omega hprimitive
      hsplit sigma horder lam hdecomp hlocal) x hx

theorem hecke_zeroExtension_isPrimitiveResidueCharacter
    (A : SArithmeticData F) (f fS qO : Ideal (𝓞 F))
    (omega : RayClassCharacter F f) (hprimitive : omega.IsPrimitive)
    (hsplit : ConductorSplit A f fS qO)
    (sigma : FullLocalCharacters A) (horder : HasFiniteOrder A sigma)
    (lam : ResidueCharacter A (residueModulus A qO))
    (hdecomp : ExteriorDecomposition A f omega sigma (residueModulus A qO) lam)
    (hlocal : SLocalConductorTrivial A fS sigma) :
    IsPrimitiveResidueCharacter (residueZeroExtension A (residueModulus A qO) lam) := by
  intro x hx
  obtain ⟨u, hu, hlu⟩ := hecke_nonunit_stabilizer_witness
    A f fS qO omega hprimitive hsplit sigma horder lam hdecomp hlocal x hx
  refine ⟨u, ?_, ?_⟩
  · rw [residueZeroExtension_unit]
    intro h
    apply hlu
    exact Units.ext h
  · rw [mul_sub, mul_one, mul_comm x (u : A.R ⧸ residueModulus A qO), hu, sub_self]

end
end DedekindZetaZeroFree.Detector.FixedSResidue

end
