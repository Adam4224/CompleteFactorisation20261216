module

public import BitPublicDemandClock

@[expose] public section

/-! Structural, key-width and sort costs of the reserve demand list.
The row envelope counts record and atom heads as well as rational labels,
so rows without numerical labels are charged too. -/
namespace BitPrepQuote
open PrivateWordProduct (Records)
open BitPublicDemandClock (order select keyWidth)
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

def rowLabels (w : Records) : List ℕ :=
  w.flatMap (fun r => r.2.flatMap (fun a => a.rational.map Prod.fst))

def rowCells (w : Records) : ℕ :=
  (rowLabels w).length + w.length + (w.map fun r => r.2.length).sum + 1

variable {ι : Type}
def labels (rows : List (ι × Records)) := rows.flatMap (fun r => rowLabels r.2)

def cells : List (ι × Records) → ℕ
  | [] => 0
  | r::rs => rowCells r.2 + cells rs

def rowWidth : List (ι × Records) → ℕ
  | [] => 0
  | r::rs => max (rowCells r.2) (rowWidth rs)

def volume (rows : List (ι × Records)) := rows.length * rowWidth rows

theorem cells_le (rows : List (ι × Records)) : cells rows ≤ volume rows := by
  induction rows with
  | nil => simp [volume,cells]
  | cons r rs ih =>
    unfold volume at *
    rw [cells,List.length_cons,rowWidth,Nat.succ_mul,add_comm (rowCells _)]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ (le_max_right _ _))) (le_max_left _ _)

theorem labels_le (rows : List (ι × Records)) : (labels rows).length ≤ cells rows := by
  induction rows with
  | nil => exact le_rfl
  | cons r rs ih =>
    rw [cells]
    change (rowLabels r.2 ++ labels rs).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add (by unfold rowCells; omega) ih

/-- This covers flattening, width scan, comparison with the base, selection,
and a pass to count the distinct output. -/
def scanBits (A w count : ℕ) := 128*(A+1)*(w+1)*(count+1)

def demand (A base : ℕ) (rows : List (ι × Records)) : List ℕ × ℕ :=
  let xs := labels rows
  let sorted := order A base xs
  (sorted.value,scanBits A (keyWidth base xs) (cells rows) + sorted.work)

theorem demand_length (A base : ℕ) (rows : List (ι × Records)) :
    (demand A base rows).1.length ≤ cells rows := by
  dsimp only [demand]
  rw [(order A base _).agrees,SparseOrderedColumns.ordered]
  apply List.Sublist.length_le (List.destutter_sublist _ _) |>.trans
  rw [List.length_mergeSort]
  exact (List.length_filter_le _ _).trans (labels_le rows)

/-- The paid sort has at most one level per input label. Retaining the
actual comparison receipt in demand makes the charged cost smaller. -/
def sortCap (n u : ℕ) :=
  (n+1)*(n+1)*(2*u+2+32)+4*(n+1)+(n*(2*u+9)+5)

theorem sort_le {x n : ℕ} (h : x ≤ n) (u : ℕ) :
    BitMountColumns.bill x u ≤ sortCap n u := by
  have hs : x.size ≤ n := (Nat.size_le.mpr (Nat.lt_two_pow_self (n:=x))).trans h
  have one : max 1 x ≤ n+1 := by omega
  unfold BitMountColumns.bill BitMountSort.budget sortCap
  gcongr

def demandCap (A base : ℕ) (rows : List (ι × Records)) : ℕ :=
  let w := keyWidth base (labels rows)
  scanBits A w (volume rows) + sortCap (volume rows) (4*(A+1)*(w+1))

theorem demand_bound (A base : ℕ) (rows : List (ι × Records)) :
    (demand A base rows).2 ≤ demandCap A base rows := by
  apply Nat.add_le_add
  · unfold scanBits
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (cells_le rows) 1)
  · exact (order A base (labels rows)).fits.trans (sort_le
      ((List.length_filter_le _ _).trans ((labels_le rows).trans (cells_le rows))) _)

end BitPrepQuote
#print axioms BitPrepQuote.demand_bound
#print axioms BitPrepQuote.demand_length
