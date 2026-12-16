module

public import BitTapePackArchive
public import BitTapePickStage

@[expose] public section

/-! One forward pass over each chronology. The endpoint is the actual
body and ID stream for selection, and the sorted scalar table used by
the subsequent lookup. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape frame)
open Walk (Step Rounds glyph cells)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 60000

namespace Archive

open Pick.Content (bundle)


open NativePhysicalPrepared (Returned)
open NativeObservedArchive (PivotRows)
open BitYPrivate (pairCodeTree)
open Genus (width_num)
variable {n N W b M k : ℕ}

def privatePart (W : ℕ) (rs : Returned n) :=
  rs.flatMap fun x=>kept W x.1.val x.2
def pivotPart (W : ℕ) (ps : PivotRows k) :=
  ps.flatMap fun x=>pivot W x.2.1.val (x.1,x.2.2)

private theorem entries {A : Type} (xs : List A) (f : A→L) :
    (List.finRange xs.length).flatMap (fun i=>f (xs.get i)) = xs.flatMap f := by
  have eq : (List.finRange xs.length).map xs.get = xs := by
    rw [←List.ofFn_eq_map]
    simp
  calc
    _ = ((List.finRange xs.length).map xs.get).flatMap f := (List.flatMap_map ..).symm
    _ = _ := congrArg (List.flatMap f) eq

theorem parts (A : NativeMixedLedger.Archive n k) (W : ℕ) :
    Pick.source W A (Pick.Content.body A) = privatePart W A.privateRows ++ pivotPart W A.pivotRows := by
  rw [Pick.source,Pick.archive,RetainedBitPreparation.orderedRows,List.flatMap_append,
    List.flatMap_map,List.flatMap_map]
  exact congrArg₂ List.append
    (entries A.privateRows (fun x=>kept W x.1.val x.2))
    (entries A.pivotRows (fun x=>pivot W x.2.1.val (x.1,x.2.2)))

theorem header_size (hw : W ≤ M) (hb : b ≤ M) : width (header W b) ≤ 8*M+3 := by
  rw [header,TreeIO.pair_width]
  have a := width_num W
  have c := width_num b
  have h := Nat.size_le.mpr (Nat.lt_two_pow_self (n:=W))
  have i := Nat.size_le.mpr (Nat.lt_two_pow_self (n:=b))
  omega

def extra (M : ℕ) := 10*M+10

theorem run_private (rs : Returned n) (fit : n ≤ 2^W)
    (hw : W ≤ M) (hb : b ≤ M)
    (hs : ∀ r∈rs,width (privateTree r) ≤ M)
    (hr : ∀ r∈rs,(body 0 r.2).length ≤ M) :
    Rounds main_code.code (main_code.fee (extra M)) (retained rs) (header W b)
      (privatePart W rs) (header W b) rs.length := by
  apply Walk.all
  intro r mem
  let v : Main := ⟨W,b,r.1.val,r.2,r.1.isLt.trans_le fit⟩
  have x : width v.source ≤ M := hs r mem
  have y : width v.ctx ≤ 8*M+3 := header_size hw hb
  have a : v.out.length ≤ W+1+(M+1) := by
    have u := hr r mem
    simp [Main.out,kept,v,Pick.record,Pick.header,ScaleRun.maskRow,bits,low]
    omega
  have e : v.W = W := rfl
  exact main_code.step v (by unfold Main.size extra;omega) (by unfold extra;omega)
    (by unfold extra;omega) (by unfold extra;omega) (by unfold extra;omega)

theorem run_pivot (ps : PivotRows k) (hw : W ≤ M) (hb : b ≤ M)
    (hs : ∀ r∈ps,width (pivotTree r) ≤ M)
    (hr : ∀ r∈ps,(body (r.2.1.val+1) [(r.1,r.2.2)]).length ≤ M) :
    Rounds pivot_code.code (pivot_code.fee (extra M)) (pivots ps) (header W b)
      (pivotPart W ps) (header W b) ps.length := by
  apply Walk.all
  intro r mem
  let v : Pivot := ⟨W,b,r.2.1.val,r.1,r.2.2⟩
  have x : width v.source ≤ M := hs r mem
  have y : width v.ctx ≤ 8*M+3 := header_size hw hb
  have a : v.out.length ≤ M+2 := by
    have u := hr r mem
    simp [Pivot.out,pivot,v,Pick.record,Pick.header,ScaleRun.maskRow,bits]
    omega
  exact pivot_code.step v (by unfold Pivot.size extra;omega) (by unfold extra;omega)
    (by unfold extra;omega) (by unfold extra;omega) (by unfold extra;omega)

theorem run_scalar (xs : List (ℕ × PrivateChronological.Row N)) (pos : 0<N)
    (hw : W ≤ M) (hb : N.size ≤ M)
    (hs : ∀ r∈xs,width (scalarTree r) ≤ M) (hr : ∀ r∈xs,r.1<2^W) :
    Rounds scalar_code.code (scalar_code.fee (extra M)) (scalars xs) (header W N.size)
      (Chrono.Scalar.table W xs) (header W N.size) xs.length := by
  rw [Chrono.Scalar.table,output,BitTape.block,Sparse.payloads,List.flatMap_map]
  apply Walk.all
  intro r mem
  let _ : NeZero N := ⟨pos.ne'⟩
  let v : Scalar := ⟨W,N.size,r.1,r.2.scalar.val,pairCodeTree r.2.endpoint,
    hr r mem,(ZMod.val_lt r.2.scalar).trans (Nat.lt_size_self N)⟩
  have e : v.source = scalarTree r := by
    cases N with
    | zero => omega
    | succ N => rfl
  have x : width v.source ≤ M := by rw [e];exact hs r mem
  have y : width v.ctx ≤ 8*M+3 := header_size hw hb
  have a : v.out.length = W+N.size+3 := by
    simp [Scalar.out,logEntry,v,ready,stage,pack,high,bits,low]
    omega
  have h := scalar_code.step v (m:=extra M) (by unfold Scalar.size;dsimp [v,extra];omega)
    (by unfold extra;omega) (by unfold extra;omega) (by unfold extra;omega) (by unfold extra;omega)
  rw [e] at h
  exact h

end Archive
end BitTape.Packing
#print axioms BitTape.Packing.Archive.parts
#print axioms BitTape.Packing.Archive.run_scalar
