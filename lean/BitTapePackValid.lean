module

public import BitTapePackData
public import BitTapeProbeCacheFlag

@[expose] public section

/-! Only the short context and the actual individual input records
need a size certificate. The rows, pivots and chronological scalar
stream have no a priori shared length here. -/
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

open BitYPrivate (rowTree)
open BitPrivateInitializedSlot (raw)


open BitTape.Probe.Cache (flagCode flagPrice flagTime)
open BitYCost (Call)


structure Valid (z : Final k N) (ctx : T) (M : ℕ) : Prop where
  kept : ∀ r∈z.call.archive.privateRows, width (privateTree r) ≤ M
  pivots : ∀ r∈z.call.archive.pivotRows, width (pivotTree r) ≤ M
  scalars : ∀ r∈z.scalars,width (scalarTree r) ≤ M
  start : z.start.size ≤ N.size+3
  short : width ctx ≤ M
  family : ∃ f, Call flagCode ctx f (flagTime k N) ∧ BitYFlag.Ready z.call.F f (flagPrice k N)

theorem Valid.mono {z : Final k N} {ctx : T} {M B : ℕ} (v : Valid z ctx M) (h : M≤B) :
    Valid z ctx B :=
  ⟨fun r e=>(v.kept r e).trans h, fun r e=>(v.pivots r e).trans h,
   fun r e=>(v.scalars r e).trans h, v.start, v.short.trans h, v.family⟩

end BitTape.Packing
#print axioms BitTape.Packing.Valid.mono
