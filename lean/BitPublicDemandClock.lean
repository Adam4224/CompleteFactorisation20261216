module

public import BitPublicPivotCursor
public import BitMountColumns

@[expose] public section

/-! Astra 6.2. The public request list visits the rational entries of
the retained rows and uses the shared paid sort/dedup routine. -/
namespace BitPublicDemandClock

open BitSparsePaidFold (Paid charge)
open KalaiAdaptiveTranscript (Log)
open PrivateWordProduct (Records)

set_option maxHeartbeats 3200000

def structural {O X : Type*} {l : ℕ} (L : Log O Records X l) : ℕ :=
  L.retained.foldl (fun acc row=>row.2.foldl (fun acc record=>
    record.2.foldl (fun acc a=>acc+a.rational.length+1) (acc+1)) (acc+1)) 1

def keyWidth (base : ℕ) (xs : List ℕ) : ℕ := xs.foldl (fun w x=>max w x.size) base.size

def select (base : ℕ) (xs : List ℕ) : List ℕ := xs.filter (fun p=>decide (base<p))

def order (A base : ℕ) (xs : List ℕ) :
    Paid (SparseOrderedColumns.ordered id (select base xs))
      (BitMountColumns.bill (select base xs).length (4*(A+1)*(keyWidth base xs+1))) :=
  BitMountColumns.ordered (fun x=>charge x (4*(A+1)*(keyWidth base xs+1))) (select base xs)

def run {O X : Type*} {l : ℕ} (A base : ℕ) (L : Log O Records X l) : List ℕ×ℕ :=
  let xs := RetainedPivotQueue.occurrences L
  let W := keyWidth base xs
  let selected := select base xs
  let paid := BitMountColumns.ordered (fun x=>charge x (4*(A+1)*(W+1))) selected
  (paid.value,paid.work+32*(A+1)*(structural L+1)*(W+1))

theorem value {O X : Type*} {l : ℕ} (A base : ℕ) (L : Log O Records X l) :
    (run A base L).1=BitPublicPivotCursor.demands base L :=
  (order A base (RetainedPivotQueue.occurrences L)).agrees

def receipt {O X : Type*} {l : ℕ} (A base : ℕ) (L : Log O Records X l) : ℕ :=
  let xs := RetainedPivotQueue.occurrences L
  let W := keyWidth base xs
  BitMountColumns.bill xs.length (4*(A+1)*(W+1))+32*(A+1)*(structural L+1)*(W+1)

theorem bound {O X : Type*} {l : ℕ} (A base : ℕ) (L : Log O Records X l) :
    (run A base L).2≤receipt A base L := by
  let xs := RetainedPivotQueue.occurrences L
  let W := keyWidth base xs
  let u := 4*(A+1)*(W+1)
  have count : (select base xs).length≤xs.length := List.length_filter_le _ _
  have addr := Nat.size_le_size count
  have sorted : BitMountColumns.bill (select base xs).length u≤BitMountColumns.bill xs.length u := by
    unfold BitMountColumns.bill BitMountSort.budget
    gcongr
  have paid := (order A base xs).fits.trans sorted
  exact Nat.add_le_add_right paid _

end BitPublicDemandClock

set_option linter.hashCommand false in
#print axioms BitPublicDemandClock.value
set_option linter.hashCommand false in
#print axioms BitPublicDemandClock.bound
