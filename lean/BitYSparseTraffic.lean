module

public import BitYSparseWidth
public import BitFlagScan
public import BitMountTraffic
public import BitXUncutSparse

@[expose] public section

/-! Specialize the mounted estimate to the actual flag matrix. Every
surviving flag comes from a raw output, and each support is traversed
once in each orientation. No uniqueness hypothesis on inputs is needed. -/
namespace BitYSparse
open BitSparseResidentLayout
open BitSparseLiveReserve (fromSupports)
open BitSparseCoreMounted (area)
open LatePublicSparseErasure (keys supports)
open NativeMixedLedger (Family)
open NativeObservedArchive (PivotRows)
open NativePhysicalPrepared (Returned)
open BitFlagEmitterProfile (outputCount)
open BitFlagScan (scan)
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000

theorem traffic {α : Type} (code : α→ℕ) (xs : List (List α)) (m : ℕ) (len : xs.length=m) :
    (keys code xs).length ≤ xs.flatten.length ∧
    (fromSupports (supports code xs m)).visits ≤ 2*xs.flatten.length := by
  subst m
  refine ⟨BitMountTraffic.key_count code xs,?_⟩
  rw [← BitMountPrepare.reference]
  simp only [BitMountPrepare.orient,BitSparsePublic.edges_tabulate]
  exact Nat.mul_le_mul_left 2 (BitMountTraffic.edge_count code xs)

variable {N raw s : ℕ} (F : Family N s) (rows : Returned raw) (pivots : PivotRows s)

theorem flags_length : (archiveFlags F rows pivots).length = rows.length+pivots.length := by
  simp only [archiveFlags,LiteralPublicFlags.flags,List.length_append,List.length_map]

theorem archive_traffic :
    let M := (BitFlagMountedCall.build 0 F rows pivots).1
    let I := (archiveFlags F rows pivots).flatten.length
    M.1 ≤ I ∧ M.2.visits ≤ 2*I := by
  rw [BitFlagMountedCall.build_value,BitMountArchive.reached_value]
  exact traffic (RetainedColumnCodes.code F.probeCount) _ _ (flags_length F rows pivots)

theorem flags_count (n : ℕ) (h : (scan F rows pivots).1 ≤ n) :
    (archiveFlags F rows pivots).flatten.length ≤ (rows.length+pivots.length)*outputCount n n := by
  unfold scan at h
  dsimp only at h
  obtain ⟨pa,pb⟩ := max_le_iff.mp h
  have tags := (BitFlagScan.peak_spec _ _).1.trans pa
  rw [←flags_length F rows pivots,List.length_flatten]
  apply BitFlagLists.sum_bound
  intro xs mem
  rw [archiveFlags,LiteralPublicFlags.flags,List.mem_append] at mem
  rcases mem with mem|mem
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    have room := BitFlagScan.room 0 F none x.2 true n tags
      (((BitFlagScan.peak_spec _ rows).2 x hx).trans pa)
    have ok := (BitFlagArchiveProfile.output_room _ _ _ _ _ _ _ _ tags room).2.1
    rwa [BitFlagRows.row_value] at ok
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    have room := BitFlagScan.room 0 F (some x.2.1) [(x.1,x.2.2)] false n tags
      (((BitFlagScan.peak_spec _ pivots).2 x hx).trans pb)
    have ok := (BitFlagArchiveProfile.output_room _ _ _ _ _ _ _ _ tags room).2.1
    rwa [BitFlagRows.row_value] at ok

theorem archive_bound (j : ℕ) :
    let M := (BitFlagMountedCall.build 0 F rows pivots).1
    let m := rows.length+pivots.length
    archiveBudget F rows pivots j ≤
      409654*(512*(m.size+M.1.size+M.2.visits.size+j+1))^5*area m M.1 M.2.visits j := by
  rw [BitFlagMountedCall.build_value,BitMountArchive.reached_value]
  exact mounted_bound (fromSupports (archiveSupports F rows pivots)) j

theorem archive_solve (j : ℕ) (bits : List Bool) :
    let M := (BitFlagMountedCall.build 0 F rows pivots).1
    let A := addressWidth (reachedFrame M.2 j)
    let m := rows.length+pivots.length
    (A+1)*(BitSparsePaidMounted.solve M.2 j bits).work ≤
      409654*(512*(m.size+M.1.size+M.2.visits.size+j+1))^5*area m M.1 M.2.visits j :=
  (BitXUncut.archive_price F rows pivots j bits).trans (archive_bound F rows pivots j)

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.flags_count
set_option linter.hashCommand false in
#print axioms BitYSparse.archive_solve
