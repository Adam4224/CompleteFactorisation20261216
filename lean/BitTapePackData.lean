module

public import BitTapePackPorts
public import BitTapePrivateLog
public import BitTapeRationalPrepare
public import BitYSparseScheduled

@[expose] public section

/-! A separate, width-independent tree word per reached row. A pivot
index is serialized by its value, so the lift across auxiliary slots
does not require a new code or a second indexing pass. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitTape.TreeIO (width tape)
open BitTape.Compact (bin)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 60000
variable {k N : ℕ}
open BitYBackend (Final Rate)
open NativePhysicalPrepared (Returned)
open NativeObservedArchive (PivotRows)
open BitTape.Private
open BitYPrivate (rowTree)
open BitPrivateInitializedSlot (raw)


def privateTree {n : ℕ} (r : Fin n × PrivateWordProduct.Records) : T :=
  .pair (num r.1.val) (Log.recordsTree r.2)
def pivotTree (r : (ℕ×ℕ)×(Fin k × MainInternalRequestLoop.Word)) : T :=
  .pair (Log.pointTree r.1) (.pair (num r.2.1.val) (Log.wordTree r.2.2))
def scalarTree (x : ℕ × PrivateChronological.Row N) : T :=
  .pair (num x.1) (rowTree x.2)

def retained {n : ℕ} (rs : Returned n) := batch privateTree rs
def pivots (ps : PivotRows k) := batch pivotTree ps
def scalars (xs : List (ℕ × PrivateChronological.Row N)) := batch scalarTree xs

theorem kept_eq {n : ℕ} (rs : Returned n) :
    retained rs = Log.kept (rs.map fun x => (x.1.val,x.2)) := by
  simp only [retained,batch,Log.kept,Log.encode,List.flatMap_map];rfl
theorem scalars_eq (xs : List (ℕ × PrivateChronological.Row N)) :
    scalars xs = Log.scalars xs := rfl

noncomputable def input (z : Final k N) (ctx : T) : Store Input Cell :=
  supply (retained z.call.archive.privateRows) (pivots z.call.archive.pivotRows)
    (scalars z.scalars) (bin z.start) (tape ctx) (bin k) (bin N)
    (BitTape.Rational.Build.Prepare.source z.call.F) (bin (raw k N)) (bin z.call.mark)

end BitTape.Packing
#print axioms BitTape.Packing.kept_eq
