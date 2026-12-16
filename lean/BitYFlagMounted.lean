module

public import BitYFlagTable
public import BitYFlagAccess
public import BitXUncutSparse

@[expose] public section

/-! The installed mount and solver applied to the table of an arbitrary
family. This gives the total representation theorem without a promise
that the archive arose on a winning path. -/
namespace BitYFlag
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open NativeMixedLedger (Family FieldSlot slotID)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
noncomputable section

open BitYSparseMount (data vec)
open BitYSparseCode (push)
open BitYProbeCount (packList)
open BitYPublic (RRows RRecords RPair RWord)
open NativePhysicalPrepared (Returned)
open NativeObservedArchive (PivotRows)
open BitSparseResidentLayout (archiveFlags)
open SparseParityRuns (flags)
open RetainedColumnCodes (code)
open LiteralPublicFlags (emit)
variable {N k K B m : ℕ} {F : Family N k} {f x y : T}

open BitYSparseMount (append_run appendBody lengthBody length_run vec_map)
open BitYSparseCode (tick)
open BitFlagScan (scan peak_spec)
variable {rs : Returned m} {ps : PivotRows k}


open BitYSparseMount (run issue chartBody chartCost)
open BitYSparseCode (paid idx)
open BitYSparseCore (RMount coreBody coreCost core_counted)
open BitSparsePaidMounted (solve)
open BitYPacket (cost solve_counted RAnswer)

def board (F : Family N k) (rs : Returned m) (ps : PivotRows k) :=
  (BitFlagMountedCall.build 0 F rs ps).1

def packed (F : Family N k) (rs : Returned m) (ps : PivotRows k) (j : ℕ) (bits : List Bool) :=
  T.pair (num (rs.length+ps.length)) (.pair (table F rs ps) (.pair (num j) (.bits bits)))

def receipt (F : Family N k) (rs : Returned m) (ps : PivotRows k) (j : ℕ) (B : ℕ) :=
  let M := board F rs ps
  let n := rs.length+ps.length
  chartCost n M.1 (archiveFlags F rs ps).flatten.length (16*B) +
    (cost coreCost n M.1 M.2.visits j+46)+48

theorem mount (room : (scan F rs ps).1≤B) (ρ : T) :
    ∃ v, Within chartBody (push (.pair (num (rs.length+ps.length)) (table F rs ps)) chartBody ρ)
      (.pair (num (board F rs ps).1) v)
      (chartCost (rs.length+ps.length) (board F rs ps).1 (archiveFlags F rs ps).flatten.length (16*B)) ∧
      RMount (rs.length+ps.length) (board F rs ps).1 (board F rs ps).2 v := by
  unfold board
  rw [BitFlagMountedCall.build_value,BitMountArchive.reached_value]
  refine BitYSparseMount.chart _ _ (BitYSparse.flags_length F rs ps)
    (RetainedColumnCodes.injective F.probeCount) ?_ ρ
  unfold scan at room
  dsimp only at room
  obtain ⟨pa,pb⟩ := max_le_iff.mp room
  have tags := (peak_spec _ _).1.trans pa
  intro a ha
  apply BitArchiveKeys.code_width _ tags
  obtain ⟨xs,hxs,ha⟩ := List.mem_flatten.mp ha
  rw [archiveFlags,LiteralPublicFlags.flags,List.mem_append] at hxs
  rcases hxs with hxs|hxs
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hxs
    have ok := BitFlagScan.room 0 F none r.2 true B tags
      (((peak_spec _ rs).2 r hr).trans pa)
    have fit := (BitFlagArchiveProfile.output_room _ _ _ _ _ _ _ _ tags ok).2.2
    rw [BitFlagRows.row_value] at fit
    exact fit _ ha
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hxs
    have ok := BitFlagScan.room 0 F (some r.2.1) [(r.1,r.2.2)] false B tags
      (((peak_spec _ ps).2 r hr).trans pb)
    have fit := (BitFlagArchiveProfile.output_room _ _ _ _ _ _ _ _ tags ok).2.2
    rw [BitFlagRows.row_value] at fit
    exact fit _ ha

theorem mounted (room : (scan F rs ps).1≤B) (j : ℕ) (bits : List Bool) (ρ : T) :
    ∃ t, Within run (push (packed F rs ps j bits) run ρ)
      (paid t (solve (board F rs ps).2 j bits).work) (receipt F rs ps j B) ∧
      RAnswer (solve (board F rs ps).2 j bits).value t := by
  let env := push (packed F rs ps j bits) run ρ
  have a : Within .arg env (packed F rs ps j bits) 2 := .arg
  obtain ⟨v,matrix,hv⟩ := mount room env
  have start := Within.app .lam (a.left.mk a.right.left) matrix
  let sub := push (.pair (num (board F rs ps).1) v) issue env
  have prev := idx 1 (packed F rs ps j bits) (env:=sub) rfl
  have u : Within .arg sub (.pair (num (board F rs ps).1) v) 2 := .arg
  obtain ⟨t,ev,r⟩ := solve_counted core_counted hv prev.left u.left u.right
    prev.right.right.left prev.right.right.right
  exact ⟨t,(Within.app .lam start ev).mono (by unfold receipt; dsimp only; omega),r⟩

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.mounted
