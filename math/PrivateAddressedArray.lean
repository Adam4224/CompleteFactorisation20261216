module

public import PrivateAddressedSlotPrices
public import PrivateAddressedTapeReplay
public import PrivateVirtualFubini

@[expose] public section

/-! Astra 6.2. The actual GoodTape predicate follows from these
per-address responses on the full independent raw array. -/
noncomputable section
namespace PrivateAddressedArray
open Finset Filter
open MainPrivateQuotaRun MainPrivateEpochSuccess
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient
open KalaiPhysicalPrivateRow
open PrivateAddressedSlots PrivateAddressedSlotPrices PrivateAddressedTapeReplay PrivateVirtualUniform
open scoped Classical BigOperators Topology
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option synthInstance.maxSize 4096

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

theorem bad_address_price {raw : ℕ} (X : Context (u*v)) (S : Finset (Reduced (u*v)))
    (endpoints : Fin raw→Classes u v) (prices : Prices X S) (i : Fin raw) :
    prob (fun book : ArrayBook X raw => addressBad X S endpoints book i)≤PrivateOriginalRows.failureBudget (u*v) := by
  by_cases good : covered S (endpoints i)
  · have e :
        (fun book : ArrayBook X raw => addressBad X S endpoints book i) =
          (fun book => adverse X (endpointKey (endpoints i)) (book i)) := by
      funext book
      simp only [addressBad,good,true_and]
    rw [e]
    have select := prob_pi_at (A:=fun _ : Fin raw => SlotBook X) i (adverse X (endpointKey (endpoints i)))
    have price := local_price X prices (endpointKey (endpoints i)) (classEquiv.symm (endpoints i)) good
      (canonical_norm (endpoints i)).symm
    exact prob_transfer_le (select.trans_le (prob_transfer_le price))
  · have e :
        (fun book : ArrayBook X raw => addressBad X S endpoints book i) = (fun _ => False) := by
      funext book
      simp only [addressBad,good,false_and]
    rw [e,prob_false]
    unfold PrivateOriginalRows.failureBudget
    positivity

theorem fixed_array_debit {raw : ℕ} (X : Context (u*v)) (S : Finset (Reduced (u*v)))
    (endpoints : Fin raw→Classes u v) (prices : Prices X S) :
    prob (fun book : ArrayBook X raw => ¬GoodTape (tapes X book) (covered S) endpoints [])≤
      (raw:ℝ)*PrivateOriginalRows.failureBudget (u*v) := by
  have witness (book : ArrayBook X raw) (bad : ¬GoodTape (tapes X book) (covered S) endpoints []) :
      ∃ i,addressBad X S endpoints book i := by
    by_contra missing
    exact bad (good_if_no_bad X S endpoints book prices.clean (fun i h => missing ⟨i,h⟩))
  apply (prob_mono witness).trans
  apply (prob_union (fun i book => addressBad X S endpoints book i)).trans
  have total := sum_le_sum (s:=univ) (fun i _ => bad_address_price X S endpoints prices i)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using total

def physicalWeight {raw : ℕ} (X : Context (u*v)) (_book : ArrayBook X raw) : ℝ :=
  1/(Fintype.card (ArrayBook X raw):ℝ)

theorem weight_nonneg {raw : ℕ} (X : Context (u*v)) (book : ArrayBook X raw) :
    0≤physicalWeight X book := by unfold physicalWeight; positivity

theorem weight_normalized {raw : ℕ} (X : Context (u*v)) :
    (∑ book : ArrayBook X raw,physicalWeight X book)=1 := by
  unfold physicalWeight
  have live : (Fintype.card (ArrayBook X raw):ℝ)≠0 := by
    have h : Nonempty (ArrayBook X raw) := ⟨fun _ => Classical.choice inferInstance⟩
    letI := h
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one_div,div_self live]

def prequotaFailure {raw : ℕ} (X : Context (u*v)) (S : Finset (Reduced (u*v)))
    (I : Classes u v) (book : ArrayBook X raw) (halves : Fin raw→Classes u v) : Prop :=
  ¬GoodTape (tapes X book) (covered S) (endpointClasses I halves) []

private theorem physical_uniform {ι : Type*} {k : ℕ} [Fintype ι] (hK : cap (u*v)≤2^k)
    (event : (ι→Classes u v)→Prop) :
    physicalEventMass hK event=prob event := by
  unfold prob physicalEventMass
  rw [Finset.sum_div]
  apply sum_congr (by ext h; simp only [mem_univ])
  intro x _
  rw [physical_array_uniform]
  by_cases hx : event x <;> simp [hx,indicator]

-- A general index type keeps the finite function-space instance shared with physical_uniform.
private theorem independent_debit {A ι : Type*} [Fintype A] [Fintype ι] {k : ℕ}
    (hK : cap (u*v)≤2^k) (event : A → (ι → Classes u v) → Prop)
    (r : ℝ) (each : ∀ halves, prob (fun book => event book halves) ≤ r) :
    (∑ book : A, (1/(Fintype.card A:ℝ))*physicalEventMass hK (event book)) ≤ r := by
  letI : Nonempty (ι → Classes u v) := ⟨fun _ => 1⟩
  simp_rw [physical_uniform, one_div_mul_eq_div]
  exact average_of_section_bounds event r each

theorem original_law_debit {raw k : ℕ} (hK : cap (u*v)≤2^k)
    (X : Context (u*v)) (S : Finset (Reduced (u*v))) (I : Classes u v) (prices : Prices X S) :
    (∑ book : ArrayBook X raw,physicalWeight X book*
      physicalEventMass hK (prequotaFailure X S I book)) ≤
      (raw:ℝ)*PrivateOriginalRows.failureBudget (u*v) := by
  exact independent_debit (A:=ArrayBook X raw) (ι:=Fin raw) hK (prequotaFailure X S I) _
    (fun halves => fixed_array_debit X S (endpointClasses I halves) prices)

theorem with_independent_continuation {T : Type*} [Fintype T] {raw k : ℕ} (hK : cap (u*v)≤2^k)
    (X : Context (u*v)) (S : Finset (Reduced (u*v))) (I : Classes u v) (prices : Prices X S)
    (w : T→ℝ) (total : (∑ r,w r)=1) :
    (∑ coins : ArrayBook X raw × T, (physicalWeight X coins.1*w coins.2)*
      physicalEventMass hK (prequotaFailure X S I coins.1)) ≤
      (raw:ℝ)*PrivateOriginalRows.failureBudget (u*v) := by
  rw [extend_average w total (physicalWeight X) (fun book => physicalEventMass hK (prequotaFailure X S I book))]
  exact original_law_debit hK X S I prices

end PrivateAddressedArray
