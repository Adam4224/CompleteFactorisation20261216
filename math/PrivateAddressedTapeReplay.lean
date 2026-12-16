module

public import PrivateAddressedSlots
public import MainPrivateEpochSuccess

@[expose] public section

/-! Astra 6.2. The actual GoodTape predicate follows from these
per-address responses on the full independent raw array. -/
noncomputable section
namespace PrivateAddressedTapeReplay
open Finset Filter
open MainPrivateQuotaRun MainPrivateEpochSuccess
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient
open KalaiPhysicalPrivateRow
open PrivateAddressedSlots PrivateVirtualUniform
open scoped Classical BigOperators Topology
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option synthInstance.maxSize 4096

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

theorem good_from_length {n : ℕ} (X : Context (u*v)) {raw : ℕ} (book : ArrayBook X raw)
    (p : Classes u v→Prop) (data : Fin n→Classes u v) (history : List (NormRep u v))
    (localGood : ∀ (i : Fin n) (h : List (NormRep u v)),h.length=history.length+i.val →
      p (data i) → GoodSlot (tapes X book) h (data i)) :
    GoodTape (tapes X book) p data history := by
  induction n generalizing history with
  | zero => with_unfolding_all exact True.intro
  | succ n ih =>
    rw [goodTape_succ]
    constructor
    · exact localGood 0 history (by simp)
    · apply ih
      intro i h len
      apply localGood i.succ h
      simp only [List.length_cons,Fin.val_succ] at len ⊢
      omega

def addressBad {raw : ℕ} (X : Context (u*v)) (S : Finset (Reduced (u*v)))
    (endpoints : Fin raw→Classes u v) (book : ArrayBook X raw) (i : Fin raw) : Prop :=
  covered S (endpoints i) ∧ adverse X (endpointKey (endpoints i)) (book i)

theorem good_if_no_bad {raw : ℕ} (X : Context (u*v)) (S : Finset (Reduced (u*v)))
    (endpoints : Fin raw→Classes u v) (book : ArrayBook X raw)
    (clean : ∀ z∈S,MainPrivateScreenRepresented.CleanNorm (u*v) z.a) (none : ∀ i,¬addressBad X S endpoints book i) :
    GoodTape (tapes X book) (covered S) endpoints [] := by
  apply good_from_length
  intro i h len good
  apply slot_good
  · rw [canonical_norm]
    exact clean _ good
  · rw [show h.length=i.val by simpa only [List.length_nil,zero_add] using len,fetch_known book i]
    exact fun bad => none i ⟨good,bad⟩

end PrivateAddressedTapeReplay
