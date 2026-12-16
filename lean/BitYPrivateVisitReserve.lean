module

public import BitYPrivateCaptureBudget
public import BitPrivateJoinedBudget

@[expose] public section

/-! Use the reached screen trace to reserve evaluator work by screen.
The same trace records a started screen even when the tape ends inside it. -/
namespace BitYPrivate

open MainPrivateScreenScan (Caps Counts)
open MainPrivateStoppedDriver (SlotReply)
open BitPrivateScreenEpoch (Measure Meter reserve Fits Sound Conserves nextCounts)
open PrivateWordProduct (Records)
open scoped BigOperators

def traceCost {R : Type*} (fee : Fin 5 → ℕ) (r : BitScreenTraffic.Receipt R) : ℕ :=
  ∑ i : Fin 5, r.uses i*fee i

def repricedScreens {N : ℕ} (m : Measure N) (fee : Fin 5 → ℕ) : Meter N := fun b c a w =>
  let reached := m b c a w
  ⟨reached.result,traceCost fee reached⟩

theorem repriced_stop {N : ℕ} {caps : Caps} {m : Measure N} {coinFee : Fin 5 → ℕ}
    (h : Sound caps coinFee m) (fee : Fin 5 → ℕ) (b : ℕ) (c : Counts) (a : ℕ) (w : List Bool)
    (fit : Fits caps c) : (repricedScreens m fee b c a w).work≤reserve caps c fee := by
  unfold repricedScreens traceCost reserve
  dsimp only
  apply Finset.sum_le_sum
  intro j _
  have cap := h.within b c a w fit j
  exact Nat.mul_le_mul_right _ (by omega)

theorem repriced_advance {N : ℕ} {caps : Caps} {m : Measure N} {coinFee : Fin 5 → ℕ}
    (h : Sound caps coinFee m) (fee : Fin 5 → ℕ) (b : ℕ) (c : Counts) (a : ℕ) (w : List Bool)
    (fit : Fits caps c) (next : Counts)
    (seen : ((m b c a w).result.bind (fun z=>BitScreenTraffic.slotVisits z.1))=some next.visits) :
    Fits caps next ∧ (repricedScreens m fee b c a w).work+reserve caps next fee≤reserve caps c fee := by
  have count := h.commit b c a w _ seen
  have cap := h.within b c a w fit
  refine ⟨fun i => (count i).trans_le (cap i),?_⟩
  unfold repricedScreens traceCost reserve
  rw [←Finset.sum_add_distrib]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  rw [←Nat.add_mul]
  exact congrArg (·*fee j) (by have := count j; have := cap j; omega)

theorem repriced_conserves {N : ℕ} {caps : Caps} {m : Measure N} {coinFee : Fin 5 → ℕ}
    (h : Sound caps coinFee m) (fee : Fin 5 → ℕ) :
    Conserves (repricedScreens m fee) (Fits caps) (fun c=>reserve caps c fee) where
  stop := repriced_stop h fee
  advance b c a w reply tail next fit reached count := by
    apply repriced_advance h fee b c a w fit next
    change (m b c a w).result=some (reply,tail) at reached
    rw [reached]
    cases reply with
    | discarded v => exact congrArg (fun x=>some x.visits) (Option.some.inj count)
    | retained v row => exact congrArg (fun x=>some x.visits) (Option.some.inj count)
    | halted why => cases count

end BitYPrivate
