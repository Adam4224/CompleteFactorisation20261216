module

public import LateAuxiliaryPoolSupply
public import LateAuxiliaryPoolBudget
public import RetainedRationalProvenance
import all RetainedPivotQueue

@[expose] public section

/-! Astra 6.2. Route the retained rational occurrences to the exact
rounded base of the chosen late auxiliary schedule. -/
noncomputable section
namespace LateAuxiliaryPivotQueue
open Finset LateAuxiliarySchedule LateAuxiliaryPoolSupply
open KalaiAdaptiveTranscript RetainedPivotQueue
open PrivateWordProduct (Records)
open scoped Classical
open private members from RetainedPivotQueue
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 17000

variable {Obs Res : Type*} {l : ℕ}

def demanded (j N : ℕ) (L : Log Obs Records Res l) : List ℕ :=
  ((occurrences L).filter (fun p=>decide (baseCut j N<p)) |>.mergeSort (·≤·)).destutter (·<·)

theorem demand_iff (j N : ℕ) (L : Log Obs Records Res l) (p : ℕ) :
    p∈demanded j N L ↔ baseCut j N<p ∧ ∃ row∈L.retained, ∃ w∈row.2,∃ a∈w.2,∃ e,(p,e)∈a.rational := by
  unfold demanded
  rw [members p _ (List.pairwise_mergeSort' _ _),(List.mergeSort_perm _ _).mem_iff]
  simp only [List.mem_filter,decide_eq_true_eq,occurrences,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨⟨row,hr,w,hw,a,ha,⟨p₀,e⟩,he,eq⟩,big⟩
    change p₀=p at eq
    subst p₀
    exact ⟨big,row,hr,w,hw,a,ha,e,he⟩
  · rintro ⟨big,row,hr,w,hw,a,ha,e,he⟩
    exact ⟨⟨row,hr,w,hw,a,ha,(p,e),he,rfl⟩,big⟩

theorem unique (j N : ℕ) (L : Log Obs Records Res l) : (demanded j N L).Nodup := by
  exact (List.isChain_iff_pairwise.mp (List.isChain_destutter (·<·) _)).imp Nat.ne_of_lt

def covered (N : ℕ) (L : Log Obs Records Res l) : Prop :=
  ∀row∈L.retained,∀w∈row.2,PrivatePhysicalColumns.coveredRational N w.2

theorem fromReports (N r : ℕ) (L : Log Obs Records Res l)
    (verified : ∀row∈L.retained,∀w∈row.2,∀a∈w.2,
      RetainedRationalProvenance.Verified (FifthOwnRationalPopulation.rationalCutoff N) r a) : covered N L := by
  intro row hr w hw a ha pe he
  obtain ⟨h,_,accepted⟩:=verified row hr w hw a ha
  exact accepted.2.1 pe he

theorem in_range (j N : ℕ) (L : Log Obs Records Res l) (valid : covered N L)
    (p : ℕ) (needed : p∈demanded j N L) : p∈targets j N := by
  obtain ⟨ab,row,hr,w,hw,a,ha,e,he⟩:=(demand_iff j N L p).mp needed
  obtain ⟨prime,bound,_⟩:=valid row hr w hw a ha (p,e) he
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ab,bound⟩,prime⟩

theorem size (j N : ℕ) (L : Log Obs Records Res l) (valid : covered N L) :
    (demanded j N L).length≤LateAuxiliaryPoolBudget.upper N := by
  have inc : (demanded j N L).toFinset⊆Finset.Icc 1 (LateAuxiliaryPoolBudget.upper N) := by
    intro p hp
    obtain ⟨rng,prime⟩:=mem_filter.mp (in_range j N L valid p (List.mem_toFinset.mp hp))
    exact mem_Icc.mpr ⟨prime.pos,(mem_Ioc.mp rng).2⟩
  have h:=card_le_card inc
  simpa only [List.toFinset_card_of_nodup (unique j N L),Nat.card_Icc,Nat.add_sub_cancel] using h

end LateAuxiliaryPivotQueue
set_option linter.hashCommand false in
#print axioms LateAuxiliaryPivotQueue.in_range
