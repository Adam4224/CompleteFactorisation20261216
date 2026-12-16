module

public import BitTapePackData
public import BitTapePreHitMainFinal

@[expose] public section

/-! Neither the validation of the retained IDs nor the auxiliary
finite-index cast changes a single on-tape bit. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitTape.TreeIO (width tape)
open BitTape.Compact (bin)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 60000
variable {k N : ℕ}

open BitPublicFinalCursor (Raw readSlotsWith readSlotsWith_value)
open BitYBackend (Final)
open NativePhysicalPrepared (Returned)
open BitTape.Private
open LiteralReachedArchive (readSlots)
open PrivateWordProduct (Records)
open BitPublicPaidTerminal (numericalRows)

theorem slots {n : ℕ} {xs : List (ℕ×Records)} {rs : Returned n}
    (ok : readSlots xs = some rs) :
    rs.map (fun r => (r.1.val,r.2))=xs := by
  induction xs generalizing rs with
  | nil =>
    rw [readSlots] at ok
    cases ok;rfl
  | cons x xs ih =>
    rcases x with ⟨i,w⟩
    rw [readSlots] at ok
    split at ok
    · obtain ⟨l,hl,eq⟩ := Option.map_eq_some_iff.mp ok
      subst rs
      exact congrArg (List.cons (i,w)) (ih hl)
    · cases ok

theorem retained_cast {n m : ℕ} (rs : Returned n) (h : n=m) :
    retained (cast (congrArg Returned h) rs) = retained rs := by
  cases h; rfl

variable [NeZero N]
theorem numerical {xs : List (ℕ×Records)} {rs : Returned (Raw (k:=k) (N:=N))}
    (ok : readSlotsWith k N xs=some rs) :
    retained (numericalRows k N rs) = Log.kept xs := by
  rw [readSlotsWith_value] at ok
  unfold numericalRows
  rw [retained_cast rs (BitPrivateInitializedSlot.raw_eq (NeZero.pos N) k).symm,kept_eq,slots ok]

theorem packed {n m : ℕ} (D : LateOpenedProbePayoff.Data k N n m) (ws : BitYSparse.PivotData D) :
    pivots (BitPublicSparseReserve.pack D ws)=batch pivotTree ws := by
  simp only [pivots,BitPublicSparseReserve.pack,batch,List.flatMap_map]
  rfl

theorem arrived {s : PreHit.Main.Stage k N} (p : s.Panel)
    (ws : BitYSparse.PivotData s.D) (suffix : List Bool)
    (arrive : p.piv=some (.row ws,suffix)) (marks : List (ℕ×ZMod 2)) :
    let x := p.call ws suffix arrive marks
    retained x.archive.privateRows=Log.kept p.kept ∧
      pivots x.archive.pivotRows=batch pivotTree ws :=
  ⟨numerical p.slots,packed s.D ws⟩

end BitTape.Packing
#print axioms BitTape.Packing.arrived
