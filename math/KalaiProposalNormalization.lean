module

public import KalaiSamplerCost

@[expose] public section

/-! Astra 6.2. Normalize the accepted mass by counting inside the entire
finite proposal population, including all rejected boxes and roots. -/

noncomputable section
namespace KalaiProposalNormalization
open Finset KalaiClassLaw KalaiDyadicProposal KalaiAcceptedIdeal
open scoped Classical BigOperators

def Box (K : ℕ) (ij : labels K) :=
  Fin (2 ^ ij.val.1) × Fin (2 ^ ij.val.2) ×
    Fin (2 ^ (K - 2 * ij.val.1 - ij.val.2)) × Fin (2 ^ (ij.val.1 + 1))

private instance boxFintype (K : ℕ) (ij : labels K) : Fintype (Box K ij) := by
  unfold Box
  infer_instance

def Raw (K : ℕ) := Σ ij : labels K, Box K ij

private instance rawFintype (K : ℕ) : Fintype (Raw K) := by
  unfold Raw
  infer_instance

private theorem raw_card (K : ℕ) : Fintype.card (Raw K) = (labels K).card * 2 ^ (K + 1) := by
  change Fintype.card (Σ ij : labels K, Box K ij) = _
  rw [Fintype.card_sigma]
  have hcard (ij : labels K) : Fintype.card (Box K ij) = 2 ^ (K + 1) := by
    have h := mem_labels.mp ij.property
    change 2 * ij.val.1 + ij.val.2 ≤ K at h
    have he : ij.val.1 + (ij.val.2 + (K - 2 * ij.val.1 - ij.val.2 + (ij.val.1 + 1))) = K + 1 := by
      omega
    simp only [Box, Fintype.card_prod, Fintype.card_fin, ← pow_add, he]
  simp only [hcard, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  rfl

private def rawOf {K a : ℕ} (x : Proposal K a) : Raw K := by
  have hd : x.d - 2 ^ x.i < 2 ^ x.i := by
    have h := x.d_upper
    rw [pow_succ] at h
    omega
  have hu : x.u - 2 ^ x.j < 2 ^ x.j := by
    have h := x.u_upper
    rw [pow_succ] at h
    omega
  exact ⟨⟨(x.i, x.j), mem_labels.mpr x.budget⟩,
    ⟨x.d - 2 ^ x.i, hd⟩, ⟨x.u - 2 ^ x.j, hu⟩,
    ⟨x.v - 1, by change x.v - 1 < 2 ^ (K - 2 * x.i - x.j)
                 have := x.v_upper; have := x.hv; omega⟩,
    ⟨x.b - 1, by change x.b - 1 < 2 ^ (x.i + 1)
                 have := index_in_draw x; have := x.hb; omega⟩⟩

private def rawFields {K : ℕ} (x : Raw K) : List ℕ :=
  [x.1.val.1, x.1.val.2, x.2.1.val + 2 ^ x.1.val.1, x.2.2.1.val + 2 ^ x.1.val.2,
    x.2.2.2.1.val + 1, x.2.2.2.2.val + 1]

private theorem raw_roundtrip {K a : ℕ} (x : Proposal K a) :
    rawFields (rawOf x) = [x.i, x.j, x.d, x.u, x.v, x.b] := by
  simp only [rawFields, rawOf, Nat.sub_add_cancel x.d_lower, Nat.sub_add_cancel x.u_lower,
    Nat.sub_add_cancel x.hv, Nat.sub_add_cancel x.hb]

def Leading (N : ℕ) := Icc 1 (cap N)

private instance leadingFintype (N : ℕ) : Fintype (Leading N) := by
  unfold Leading
  infer_instance

theorem leading_pos {N : ℕ} (a : Leading N) : 0 < a.val := (mem_Icc.mp a.property).1
private theorem leading_le {N : ℕ} (a : Leading N) : a.val ≤ cap N := (mem_Icc.mp a.property).2

def Sources (N : ℕ) := Σ a : Leading N, indexed a.val

private instance sourcesFintype (N : ℕ) : Fintype (Sources N) := by
  unfold Sources
  infer_instance

private theorem sources_card_upper (N K : ℕ) (hK : cap N ≤ 2 ^ K) :
    Fintype.card (Sources N) ≤ (labels K).card * 2 ^ (K + 1) := by
  let decode (a : Leading N) : indexed a.val ≃ Proposal K a.val :=
    ((proposed_decompositions K a.val ((leading_le a).trans hK)).trans
      (decomposition_indices a.val)).symm
  let f (x : Sources N) : Raw K := rawOf (decode x.1 x.2)
  have hi : Function.Injective f := by
    intro x y he
    obtain ⟨⟨a, ha⟩, x⟩ := x
    obtain ⟨⟨b, hb⟩, y⟩ := y
    let xx := decode ⟨a, ha⟩ x
    let yy := decode ⟨b, hb⟩ y
    have hr := congrArg rawFields he
    change rawFields (rawOf xx) = rawFields (rawOf yy) at hr
    simp only [raw_roundtrip, List.cons.injEq, and_true] at hr
    obtain ⟨hi, hj, hd, hu, hv, hm⟩ := hr
    have hab : a = b := xx.product.symm.trans (by rw [hd, hu, hv]; exact yy.product)
    subst b
    have heq : xx = yy := by
      apply Proposal.ext <;> assumption
    have hxy : x = y := (decode ⟨a, ha⟩).injective heq
    subst y
    rfl
  exact (Fintype.card_le_of_injective f hi).trans_eq (raw_card K)

def Roots (N : ℕ) := Σ a : Leading N, KalaiRootCRT.ModularRoot (disc N) a.val

private instance leadingNeZero (N : ℕ) (a : Leading N) : NeZero a.val :=
  ⟨(leading_pos a).ne'⟩

private instance rootsFintype (N : ℕ) : Fintype (Roots N) := by
  unfold Roots
  infer_instance

private def acceptedRoot {N : ℕ} (x : Reduced N) : Roots N := by
  let a : Leading N := ⟨x.a, mem_Icc.mpr ⟨x.positive, Nat.le_sqrt'.mpr x.leading_square_bound⟩⟩
  letI : NeZero a.val := ⟨x.positive.ne'⟩
  exact ⟨a, (KalaiRootCRT.centered_equiv (disc N) a.val).symm
    ⟨x.r, x.lower, x.upper, x.divides⟩⟩

private theorem centeredBack {N : ℕ} (x : Reduced N) :
    ((KalaiRootCRT.centered_equiv (disc N) (acceptedRoot x).1.val) (acceptedRoot x).2).val = x.r := by
  letI : NeZero x.a := ⟨x.positive.ne'⟩
  let e := KalaiRootCRT.centered_equiv (disc N) x.a
  exact congrArg Subtype.val (e.apply_symm_apply ⟨x.r, x.lower, x.upper, x.divides⟩)

private theorem acceptedRoot_inj (N : ℕ) : Function.Injective (acceptedRoot (N := N)) := by
  intro x y he
  have ha := congrArg (fun r : Roots N => r.1.val) he
  have hr := congrArg (fun r : Roots N =>
    ((KalaiRootCRT.centered_equiv (disc N) r.1.val) r.2).val) he
  change x.a = y.a at ha
  simp only [centeredBack] at hr
  have hc : x.c = y.c := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr x.positive.ne')
    rw [x.equation, ha, hr, y.equation]
  exact Accepted.ext ha hr hc

private theorem roots_card_upper (N : ℕ) : Fintype.card (Roots N) ≤ 4 * Fintype.card (Sources N) := by
  change Fintype.card (Σ a : Leading N, KalaiRootCRT.ModularRoot (disc N) a.val) ≤
    4 * Fintype.card (Σ a : Leading N, indexed a.val)
  rw [Fintype.card_sigma, Fintype.card_sigma, Finset.mul_sum]
  apply sum_le_sum
  intro a _
  rw [multiplicity_eq_card, ← Nat.card_eq_fintype_card]
  exact KalaiRootBound.all_coefficient_root_count _ a.val (leading_pos a)

theorem proposal_probability (N K : ℕ) (hN : 0 < N) (hK : cap N ≤ 2 ^ K) :
    0 < proposalSuccess K hK ∧ proposalSuccess K hK ≤ 1 := by
  have hcard := (Fintype.card_le_of_injective acceptedRoot (acceptedRoot_inj N)).trans
    ((roots_card_upper N).trans (Nat.mul_le_mul_left 4 (sources_card_upper N K hK)))
  have hd : 0 < 4 * denominator K :=
    mul_pos (by norm_num) (mul_pos (Nat.cast_pos.mpr (card_pos.mpr (labels_nonempty _))) (by positivity))
  rw [proposal_success hK (KalaiRootBound.class_root_bound N)]
  letI := nonempty_reduced hN
  exact ⟨div_pos (Nat.cast_pos.mpr Fintype.card_pos) hd,
    (div_le_one hd).mpr (by unfold denominator; exact_mod_cast hcard)⟩

theorem eventual_pair_mass {N K : ℕ} (hN : 0 < N) (hK : cap N ≤ 2 ^ K) (x : Reduced N) :
    HasSum (fun t : ℕ => (1 - proposalSuccess K hK) ^ t * pairMass K hK x)
      (1 / (Fintype.card (Reduced N) : ℝ)) := by
  obtain ⟨hp, hP⟩ := proposal_probability N K hN hK
  have h := KalaiSamplerCost.outer_repeat_cost _ (pairMass K hK x) hp hP
  rwa [completed_pair_mass hN hK (KalaiRootBound.class_root_bound N) x] at h

theorem actual_repeat_cost {N K : ℕ} (hN : 0 < N) (hK : cap N ≤ 2 ^ K) (cost : ℝ) :
    HasSum (fun t : ℕ => (1 - proposalSuccess K hK) ^ t * cost)
      (cost / proposalSuccess K hK) := by
  obtain ⟨hp, hP⟩ := proposal_probability N K hN hK
  exact KalaiSamplerCost.outer_repeat_cost _ _ hp hP

theorem actual_completed_budget (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (primeStep rootCRT overhead : ℕ → ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, Odd N → 0 < N →
      let k := KalaiOuterAcceptance.scale N
      let P := proposalSuccess k (KalaiOuterAcceptance.scale_covers N)
      let budget := KalaiSamplerCost.proposalBudget k (primeStep N) (rootCRT N) (overhead N)
      0 ≤ budget →
        HasSum (fun t : ℕ => (1 - P) ^ t * budget) (budget / P) ∧
        budget / P ≤ 448 * ((k : ℝ) + 1) ^ 3 * budget := by
  let budget (N : ℕ) := KalaiSamplerCost.proposalBudget (KalaiOuterAcceptance.scale N)
    (primeStep N) (rootCRT N) (overhead N)
  filter_upwards [KalaiSamplerCost.eventually_completed_cost rh grh budget] with N hn
  intro ho hp
  dsimp only
  intro hb
  exact ⟨actual_repeat_cost hp (KalaiOuterAcceptance.scale_covers N) (budget N), hn ho hb⟩

end KalaiProposalNormalization

#print axioms KalaiProposalNormalization.proposal_probability
#print axioms KalaiProposalNormalization.eventual_pair_mass
#print axioms KalaiProposalNormalization.actual_completed_budget
