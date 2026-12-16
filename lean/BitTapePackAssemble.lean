module

public import BitTapePackArrival
public import BitTapePackValid

@[expose] public section

/-! Transfer the actual chronology and pivot bounds to the packing
input. The retained-slot check changes only the type of the IDs. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitTape.TreeIO (width tape)
open BitTape.Compact (bin)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 60000
variable {k N : ℕ}

open BitTape.Private
open BitTape.Probe.Cache (flagCode flagTime flagPrice)
open BitYCost (Call)
open BitYBackend (Final)
open BitPublicFinalCursor (Raw readSlotsWith readSlotsWith_value)
open BitPublicPaidTerminal (numericalRows)
variable [NeZero N] {M : ℕ}

omit [NeZero N] in
private theorem preserved {n m : ℕ} (h : n=m) (rs : NativePhysicalPrepared.Returned n)
    (ok : ∀ r∈rs,width (privateTree r) ≤ M) :
    ∀ r∈cast (congrArg NativePhysicalPrepared.Returned h) rs,width (privateTree r) ≤ M := by
  subst m; exact ok

theorem valid {s : PreHit.Main.Stage k N} (p : s.Panel)
    (ws : BitYSparse.PivotData s.D) (suffix : List Bool)
    (arrive : p.piv=some (.row ws,suffix)) (marks : List (ℕ×ZMod 2))
    {z : Final k N} {ctx : T}
    (hc : z.call=p.call ws suffix arrive marks)
    (ha : z.start=p.start) (hs : z.scalars=p.scalars)
    (priv : ∀ r∈p.kept,width (.pair (num r.1) (Log.recordsTree r.2)) ≤ M)
    (piv : ∀ r∈ws,width (pivotTree r) ≤ M)
    (sca : ∀ r∈p.scalars,width (scalarTree r) ≤ M)
    (start : p.start.size ≤ N.size+3)
    (size : width ctx ≤ M)
    (proof : ∃ f, Call flagCode ctx f (flagTime k N) ∧ BitYFlag.Ready s.family f (flagPrice k N)) :
    Valid z ctx M := by
  constructor
  · rw [hc]
    change ∀ r∈numericalRows k N p.log,width (privateTree r) ≤ M
    unfold numericalRows
    apply preserved (BitPrivateInitializedSlot.raw_eq (NeZero.pos N) k).symm p.log
    have sl := p.slots
    rw [readSlotsWith_value] at sl
    intro r hr
    apply priv (r.1.val,r.2)
    rw [←slots sl]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩
  · rw [hc]
    change ∀ r∈BitPublicSparseReserve.pack s.D ws,width (pivotTree r) ≤ M
    intro r hr
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp hr
    exact piv q qm
  · rw [hs];exact sca
  · rw [ha];exact start
  · exact size
  · rw [hc];exact proof

end BitTape.Packing
#print axioms BitTape.Packing.valid
