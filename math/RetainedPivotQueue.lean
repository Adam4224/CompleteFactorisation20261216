module

public import PrivatePhysicalColumns
public import MainPrivateRecordedRows
public import AuxiliaryPrintedFieldSupply
public import Mathlib.Data.List.Destutter
public import Mathlib.Data.List.Sort

@[expose] public section

/-! Astra 6.2. The distinct auxiliary requests arise from the rational
corrections in the actual retained words, without enumerating the prime range. -/
noncomputable section
namespace RetainedPivotQueue
open Finset FifthWindowCase FifthOwnRationalPopulation
open PrivateWordProduct (Records)
open KalaiAdaptiveTranscript MainPrivateStoppedDriver
open scoped Classical
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000

variable {Obs Result : Type*} {n : ℕ}

def occurrences (L : Log Obs Records Result n) : List ℕ :=
  L.retained.flatMap (fun kr=>kr.2.flatMap (fun w=>w.2.flatMap (fun a=>a.rational.map Prod.fst)))

def demanded (N : ℕ) (L : Log Obs Records Result n) : List ℕ :=
  ((occurrences L).filter (fun p=>decide (2^baseBits N<p)) |>.mergeSort (·≤·)).destutter (·<·)

private theorem mem_unique (a p : ℕ) (xs : List ℕ) (sorted : List.Pairwise (·≤·) (a::xs)) :
    p∈xs.destutter' (·<·) a ↔ p∈a::xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b tail ih =>
    have ab : a≤b := (List.pairwise_cons.mp sorted).1 b (List.mem_cons_self)
    have bt : List.Pairwise (·≤·) (b::tail) := (List.pairwise_cons.mp sorted).2
    by_cases strict : a<b
    · simp only [List.destutter'_cons_pos tail strict,List.mem_cons,ih b bt]
    · have eq := Nat.le_antisymm ab (Nat.le_of_not_gt strict)
      subst b
      simp only [List.destutter'_cons_neg tail (Nat.lt_irrefl a),List.mem_cons,ih a bt]
      tauto

private theorem members (p : ℕ) (xs : List ℕ) (sorted : List.Pairwise (·≤·) xs) :
    p∈xs.destutter (·<·) ↔ p∈xs := by
  cases xs with
  | nil => rfl
  | cons a tail => exact mem_unique a p tail sorted

theorem demand_iff (N : ℕ) (L : Log Obs Records Result n) (p : ℕ) :
    p∈demanded N L ↔ 2^baseBits N<p ∧ ∃ row∈L.retained, ∃ w∈row.2,∃ a∈w.2,∃ e,(p,e)∈a.rational := by
  unfold demanded
  rw [members p _ (List.pairwise_mergeSort' _ _),(List.mergeSort_perm _ _).mem_iff]
  simp only [List.mem_filter,decide_eq_true_eq,occurrences,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨⟨row,hr,w,hw,a,ha,⟨l,e⟩,he,eq⟩,big⟩
    change l=p at eq
    subst l
    exact ⟨big,row,hr,w,hw,a,ha,e,he⟩
  · rintro ⟨big,row,hr,w,hw,a,ha,e,he⟩
    exact ⟨⟨row,hr,w,hw,a,ha,(p,e),he,rfl⟩,big⟩

theorem unique (N : ℕ) (L : Log Obs Records Result n) : (demanded N L).Nodup := by
  exact (List.isChain_iff_pairwise.mp (List.isChain_destutter (·<·) _)).imp Nat.ne_of_lt

theorem size (N : ℕ) (L : Log Obs Records Result n)
    (valid : ∀row∈L.retained,∀w∈row.2, PrivatePhysicalColumns.coveredRational N w.2) :
    (demanded N L).length ≤ rationalCutoff N := by
  have sub : (demanded N L).toFinset⊆Finset.Icc 1 (rationalCutoff N) := by
    intro p hp
    obtain ⟨_,row,hr,w,hw,a,ha,e,he⟩ := (demand_iff N L p).mp (List.mem_toFinset.mp hp)
    have good := valid row hr w hw a ha (p,e) he
    exact Finset.mem_Icc.mpr ⟨good.1.one_le,good.2.1⟩
  have cnt := card_le_card sub
  simpa only [List.toFinset_card_of_nodup (unique N L),Nat.card_Icc,Nat.add_sub_cancel] using cnt

theorem in_range (N : ℕ) (L : Log Obs Records Result n)
    (valid : ∀row∈L.retained,∀w∈row.2, PrivatePhysicalColumns.coveredRational N w.2)
    (p : ℕ) (hp : p∈demanded N L) :
    p.Prime ∧ 2^baseBits N<p ∧ p≤AuxiliaryPrintedProfile.parentCap AuxiliaryPrintedFieldSupply.first N := by
  obtain ⟨big,row,hr,w,hw,a,ha,e,he⟩ := (demand_iff N L p).mp hp
  have good := valid row hr w hw a ha (p,e) he
  rw [AuxiliaryPrintedFieldSupply.firstCap]
  exact ⟨good.1,big,good.2.1⟩

end RetainedPivotQueue
