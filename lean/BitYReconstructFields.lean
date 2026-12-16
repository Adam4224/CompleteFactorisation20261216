module

public import BitYReconstructFieldPrice
public import BitYReconstructItinerary
public import BitYReconstructAnswer

@[expose] public section

/-! The same recovery callback and field closure serve every reached
slot. The bound can be supplied uniformly or chosen for an individual
finite family when only the value is needed. -/
noncomputable section
namespace BitYReconstruct.Field
open BitXCode BitYCost
open NativeMixedLedger (Archive Family FieldSlot)
open BitYFamily (slot)
open BitYReconstructArchive (Valid rows RIndex rowFee fieldArchiveWork)
open BitYPublic (RRecords)
open LiteralPublicOrder (Word)
open PrivateWordProduct (Records)
open NativeInitializedField (Proposal)
open LiteralPhysicalFieldData (low)
open BitPublicOrderClock (width Run)
open BitPublicBackendClock (fieldRun productsOn)
open BitPublicModularClock (answerRun unitTicks)
open BitArchiveProductCost (mass)
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
variable {N k raw n A B K L U : ℕ}
variable {ar : Archive raw k} {F : Family N k} {ids : List ar.Row} {j : FieldSlot k}
variable {x t f answer ρ u v w y : T}

variable {recov : T → T → T → T} {budget : ℕ → ℕ}

theorem fields (ok : Recovers recov budget) (pos : 1<N)
    (ha : Valid ar x) (hi : RL (RIndex ar) ids t) (ready : BitYFlag.Ready F f K)
    (levels : ∀ j, F.level j+3 ≤ B)
    (fees : ∀ j, proposalFee N (F.level j) K ≤ L)
    (A : ℕ) (js : List (FieldSlot k)) (ρ : T) :
    Itinerary.Fields A ar F ids js (closure A N x f t (.pair (answerBody recov) ρ))
      (price B N k K L (answerWork (A.size+N.size+B) (budget B))) B := by
  intro j _ fit
  obtain ⟨s⟩ := ready j
  apply call pos s (fees j) ha hi _ fit
  let P := F.proposal j
  let rs := ids.flatMap (ar.fieldRecord j)
  have size : (low P).length+1 ≤ B := by
    rw [LiteralPhysicalFieldData.width]
    exact levels j
  have q := (Nat.size_le_size (bounds A ar F ids j fit).2.1).trans fit
  exact answer_counted (A:=A) (q:=(uv A P rs).1.2) (m:=anchor P)
    ok pos (length_uv A P rs).le size q ρ

theorem finite_fields (ok : Recovers recov budget) (pos : 1<N)
    (ha : Valid ar x) (hi : RL (RIndex ar) ids t) (ready : BitYFlag.Ready F f K)
    (A B : ℕ) (js : List (FieldSlot k)) (ρ : T) :
    ∃ U, Itinerary.Fields A ar F ids js (closure A N x f t (.pair (answerBody recov) ρ)) U B := by
  let level := fun j => F.level j+3
  let fee := fun j => proposalFee N (F.level j) K
  let C := B + Finset.univ.sup level
  let L := Finset.univ.sup fee
  have dims : ∀ j, F.level j+3 ≤ C := fun j =>
    (Finset.le_sup (f:=level) (Finset.mem_univ j)).trans (Nat.le_add_left _ _)
  have prices : ∀ j, proposalFee N (F.level j) K ≤ L :=
    fun j => Finset.le_sup (f:=fee) (Finset.mem_univ j)
  have all := fields ok pos ha hi ready dims prices A js ρ
  exact ⟨_,fun j hj fit => all j hj (fit.trans (Nat.le_add_right _ _))⟩

end BitYReconstruct.Field
#print axioms BitYReconstruct.Field.fields
#print axioms BitYReconstruct.Field.finite_fields
