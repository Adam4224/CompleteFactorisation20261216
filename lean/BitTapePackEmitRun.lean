module

public import BitTapePackPairs
public import BitTapePackEmit
public import BitTapeOrientSwap

@[expose] public section

/-! The clipped bit streams entering Rank are exactly the records
of all nonzero entries. No row placeholders are used for empty rows. -/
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

open BitYPrivate (listTree)
open Survey (wr numbered records largest largest_le)
noncomputable section
namespace Emit

def stream (u : ℕ) (rs : List (List ℕ)) (i : ℕ) :=
  Orient.raw u ((pairs rs i).map Prod.swap)

theorem stream_cons (u i : ℕ) (cs : List ℕ) (rs : List (List ℕ)) :
    stream u (cs::rs) i = row u i cs ++ stream u rs (i+1) := by
  simp only [stream,Orient.raw,pairs_cons,List.map_append,BitTape.input,BitTape.block,
    List.flatMap_append,List.flatMap_map]
  rfl

theorem run {u i : ℕ} (rs : List (List ℕ)) (id : i+rs.length≤2^u)
    (fit : largest rs≤ u) :
    Rounds fast.code (fast.fee (cap u)) (records rs i) (num u) (stream u rs i) (num u) rs.length := by
  induction rs generalizing i with
  | nil => exact Rounds.stop _
  | cons cs rs ih =>
    rw [List.length_cons] at id
    rw [largest] at fit
    obtain ⟨a,b⟩ := max_le_iff.mp fit
    let r : Request := ⟨u,i,cs,by omega,a⟩
    have val := Rounds.step (run_one r) (ih (i:=i+1) (by omega) b)
    rw [stream_cons]
    simpa only [records,batch,List.zipIdx_cons,List.flatMap_cons,List.length_cons,
      Request.arg,Request.out,Request.ctx,r] using val

theorem compiled (rs : List (List ℕ)) :
    let u := space rs.length (largest rs)
    Rounds fast.code (fast.fee (cap u)) (records rs 0) (num u)
      (stream u rs 0) (num u) rs.length := by
  dsimp only
  apply run
  · have := room rs
    omega
  · unfold space;omega

end Emit
end
end BitTape.Packing
#print axioms BitTape.Packing.Emit.compiled
