module

public import BitTapePickFilter
public import BitTapePickUnkey
public import BitTapeChronoStrip
public import BitTapeValidateMath

@[expose] public section

namespace BitTape.Pick
open ScaleRun (maskRow)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 16384
variable {X : Type}

inductive Stack where
  | data | answer | status | rows | ids
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.data,.answer,.status,.rows,.ids},by intro i;cases i <;> simp⟩

def bank (m a s r i : L) : Store Stack Cell
  | .data => m
  | .answer => a
  | .status => s
  | .rows => r
  | .ids => i

def initial (w : ℕ) (m : L) (ans : Answer) := bank m (Validate.binary w ans) [.bit ans.isSome] [] []

def stripLink : Link Bool Stack where
  toSlot b := if b then none else some .answer
  fromSlot
    | .answer => some false
    | _ => none
  forward := by rintro (_|_) j h <;> cases h; rfl
  backward := by intro j i h;cases j <;> cases h; rfl

def filterLink : Link Filter.Stack Stack where
  toSlot
    | .tags => some .answer
    | .data => some .data
    | .rows => some .rows
    | .ids => some .ids
    | _ => none
  fromSlot
    | .answer => some (.tags)
    | .data => some (.data)
    | .rows => some (.rows)
    | .ids => some (.ids)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def radixLink : Link StableRadix.Stack Stack where
  toSlot
    | .src => some .ids
    | _ => none
  fromSlot
    | .ids => some (.src)
    | _ => none
  forward := by intro i j h; cases i <;> cases h; rfl
  backward := by intro j i h; cases j <;> cases h; rfl

def unkeyLink : Link Unkey.Stack Stack where
  toSlot
    | .src => some .ids
    | _ => none
  fromSlot
    | .ids => some (.src)
    | _ => none
  forward := by intro i j h; cases i <;> cases h; rfl
  backward := by intro j i h; cases j <;> cases h; rfl


def strip := stripLink.call Chrono.Strip.rule .seek .done Chrono.Strip.stopped
def pick := filterLink.call Filter.rule .test .done Filter.stopped
def sort := radixLink.call StableRadix.rule .start .done StableRadix.stopped
def unkey := unkeyLink.call Unkey.rule .seek .done Unkey.stopped

def organize := sort.seq unkey
def program := (strip.seq pick).seq organize

theorem batch_input (W : ℕ) (ids : List ℕ) : batch W ids = input W (records ids) := by
  rw [records,input,block,List.flatMap_map]
  rfl

theorem batch_length (W : ℕ) (ids : List ℕ) : (batch W ids).length = ids.length*(W+3) := by
  induction ids with
  | nil => rw [List.length_nil,Nat.zero_mul]; rfl
  | cons i ids ih =>
    rw [show batch W (i::ids) = incomingID W i++batch W ids from rfl,
      List.length_append,ih,List.length_cons,Nat.succ_mul]
    simp [incomingID,pack,bits,low]
    omega

theorem radix_records {W : ℕ} {ids : List ℕ} (fit : ∀ i∈ids,i<2^W) :
    radix W (records ids) = records (ids.mergeSort (·≤·)) := by
  have hb : ∀ v∈records ids,v.1<2^W := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact fit i hi
  have p := (radix_perm W (records ids)).trans ((List.mergeSort_perm ids (·≤·)).symm.map
    (fun i=>(i,([] : List Bool))))
  have ordered : (records (ids.mergeSort (·≤·))).Pairwise (fun x y=>x.1≤y.1) := by
    rw [records,List.pairwise_map]
    exact List.pairwise_mergeSort' _ _
  apply List.Perm.eq_of_pairwise _ (radix_pairwise hb) ordered p
  intro a b ha hb ab ba
  obtain ⟨i,_,hi⟩ := List.mem_map.mp (p.subset ha)
  obtain ⟨j,_,hj⟩ := List.mem_map.mp hb
  exact Prod.ext (Nat.le_antisymm ab ba) (by rw [←hi,←hj])

def sortPrice (W q : ℕ) := W*(3*(q*(W+3))+3)+1
def orderPrice (W q : ℕ) := sortPrice W q+1+Unkey.price W q

theorem sort_run {W : ℕ} {ids : List ℕ} (fit : ∀ i∈ids,i<2^W) (m s r : L) :
    sort.Exec (bank m [] s r (batch W ids))
      (bank m [] s r (output W (records (ids.mergeSort (·≤·))))) (sortPrice W ids.length) := by
  have h := StableRadix.runs_sharp W (records ids)
  rw [radix_records fit,←batch_input,batch_length] at h
  apply radixLink.invoke StableRadix.stopped h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

theorem unkey_run (W : ℕ) (ids : List ℕ) (m s r : L) :
    unkey.Exec (bank m [] s r (output W (records ids))) (bank m [] s r (Tickets.plain W ids))
      (Unkey.price W ids.length) := by
  apply unkeyLink.invoke Unkey.stopped (Unkey.run W ids)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

theorem organize_run {W : ℕ} {ids : List ℕ} (fit : ∀ i∈ids,i<2^W) (m s r : L) :
    organize.Exec (bank m [] s r (batch W ids))
      (bank m [] s r (Tickets.plain W (ids.mergeSort (·≤·)))) (orderPrice W ids.length) := by
  have h := unkey_run W (ids.mergeSort (·≤·)) m s r
  rw [List.length_mergeSort] at h
  exact (sort_run fit m s r).seq h

end BitTape.Pick
#print axioms BitTape.Pick.organize_run
