module

public import BitTapePackDemandProgram

@[expose] public section

/-! Logical identification of the scanned packet. Threshold filtering
is row-local but deduplication is global. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape frame)
open Walk (Step Rounds glyph cells)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 195000
set_option synthInstance.maxSize 60000

open BitYPrivate (listTree)
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Word)
open Survey (wr state largest)
open BitPublicDemandClock (select)
noncomputable section
namespace Demand
variable {n M k N : ℕ}


open BitPublicPivotDebit (needed)
open BitAuxiliaryNumberSchedule (Schedule)
open Survey.Before (Info)

def load (b : ℕ) (rs : Returned n) := rs.map fun r=>selected b r.2
def labels (rs : List (List ℕ)) := SparseOrderedColumns.ordered id rs.flatten

theorem filtered (b : ℕ) (rs : Returned n) :
    select b (rs.flatMap fun r=>fromRecords r.2) = (load b rs).flatten := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [select] at ih
    simp only [List.flatMap_cons,select,List.filter_append,ih,load,List.map_cons,List.flatten_cons,
      selected]

theorem agrees (S : Schedule) (rs : Returned (LatePrivateCutoffs.raw k N)) :
    needed (k:=k) (N:=N) S rs=labels (load S.base rs) := by
  simp only [needed,BitSparsePaidFold.Paid.agrees,labels]
  apply congrArg (SparseOrderedColumns.ordered id)
  simpa only [fromRecords,fromWord] using filtered S.base rs

def info (b : ℕ) (rs : Returned n) : Info :=
  ⟨rs.length,largest (load b rs),resident b⟩

variable {rs : Returned n} {b : ℕ}
variable (hb : b.size≤M) (w : ∀ r∈rs,width (privateTree r) ≤ M)
include hb w

theorem small : largest (load b rs) ≤ M := by
  apply Survey.largest_le.mpr
  intro x hx
  obtain ⟨r,h,rfl⟩ := List.mem_map.mp hx
  exact (eval b hb r (w _ h)).1

theorem measured :
    let f := Survey.solver code
    Rounds f.code (f.fee (Survey.cap (cap M rs.length))) (retained rs) (state (resident b) 0 0)
      (Survey.records (load b rs) 0) (info b rs).h rs.length := by
  have e := Genus.width_num b
  have s : width (resident b) ≤ cap M rs.length := by
    unfold resident cap;rw [TreeIO.pair_width,TreeIO.nil_width];omega
  have a := Survey.run (p:=code) (i:=0) (d:=0) privateTree
    (fun r=>selected b r.2) rs s (by rw [zero_add];unfold cap;omega) (Nat.zero_le _)
    (fun r hr=>by
      obtain ⟨l,v⟩ := eval b hb r (w _ hr)
      have m : M ≤ cap M rs.length := by unfold cap;omega
      exact ⟨(w _ hr).trans m,l.trans m,clock M,by unfold cap;omega,v⟩)
  rw [zero_add,Nat.zero_max] at a
  exact a

theorem allowed : (info b rs).size ≤ room M rs.length := by
  have e := Genus.width_num b
  have d := small hb w
  have a : width (resident b) ≤ cap M rs.length := by
    unfold resident cap;rw [TreeIO.pair_width,TreeIO.nil_width];omega
  have h := Survey.hsize (i:=rs.length) (d:=largest (load b rs)) a
    (by unfold cap;omega) (by unfold cap;omega)
  simp only [info,Info.size,Info.h,Info.u,Emit.space,room]
  unfold cap at h ⊢
  omega

omit hb w in
theorem count (b : ℕ) (rs : Returned n) : (load b rs).length=rs.length := by
  simp only [load,List.length_map]

theorem budget :
    (Emit.pairs (load b rs) 0).length ≤ rs.length*M ∧
      (labels (load b rs)).length ≤ rs.length*M := by
  have a := Emit.pair_limit (load b rs)
  have h := Rank.order_le (Emit.fits (load b rs))
  rw [Rank.order,Emit.pairs_snd,Emit.pairs_length] at h
  have v : (load b rs).length=rs.length := count b rs
  rw [v] at a
  rw [Emit.pairs_length]
  have l := a.trans (Nat.mul_le_mul_left _ (small hb w))
  exact ⟨l,h.trans l⟩

omit hb w in
theorem emitted :
    Rounds Emit.fast.code (Emit.fast.fee (Emit.cap (info b rs).u))
      (Survey.records (load b rs) 0) (num (info b rs).u)
      (Emit.stream (info b rs).u (load b rs) 0) (num (info b rs).u) rs.length := by
  have a := Emit.compiled (load b rs)
  dsimp only at a
  rw [count b rs] at a
  exact a

end Demand
end
end BitTape.Packing
#print axioms BitTape.Packing.Demand.agrees
#print axioms BitTape.Packing.Demand.measured
