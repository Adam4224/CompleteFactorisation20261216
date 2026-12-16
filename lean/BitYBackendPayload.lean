module

public import BitYBackendScalars

@[expose] public section

/-! A successful mounted solve returns exactly one binary mark per
archive row, irrespective of the sparse recovery branch taken. -/
namespace BitYBackend
open SparseSupportTranspose (Table)
open SparseBitPolynomial (Word)
open BitSparseCorePrice (Vector check trial)
open BitSparseCoreMounted (solvePacket run)
open BitSparseLiveReserve (Mounted)
open NativeMixedLedger (Family)
open NativeObservedArchive (PivotRows)
open NativePhysicalPrepared (Returned)
open LiteralLatePivotPhase (Packet)
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

variable {m c w : ℕ} {marks : List (ℕ×ZMod 2)}

theorem check_length (bw : Table c (List (Fin m))) (i : Fin m) (z : Vector m w)
    (hit : (check bw i z).1=some marks) : marks.length=m := by
  unfold check at hit
  split at hit
  · split at hit
    · contradiction
    · dsimp only at hit
      split at hit
      · rw [←Option.some.inj hit]
        exact BitSparseIndexed.keyed_length _
      · contradiction
  · contradiction

theorem trial_length (f : Word) (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (i : Fin m) (d : Vector m w) (e : Vector c w) (v u : Vector m w)
    (hit : (trial f fw bw i d e v u).reply=some marks) : marks.length=m := by
  unfold trial at hit
  dsimp only at hit
  split at hit
  · contradiction
  · split at hit
    · exact check_length _ _ _ hit
    · contradiction

theorem packet_length (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (p : Packet (SparseSolverField.width m)) (hit : solvePacket fw bw p=some marks) : marks.length=m := by
  unfold solvePacket at hit
  split at hit
  · obtain ⟨f,_,h⟩ := Option.bind_eq_some_iff.mp hit
    exact trial_length _ _ _ _ _ _ _ _ h
  · contradiction

theorem mounted_length (M : Mounted m c) (j : ℕ) (bits tail : List Bool)
    (hit : (BitSparsePaidMounted.solve M j bits).value=some (some marks,tail)) : marks.length=m := by
  rw [BitSparsePaidFold.Paid.agrees] at hit
  unfold BitSparseLiveReserve.solve at hit
  dsimp only at hit
  split at hit
  · contradiction
  · have h := congrArg Prod.fst (Option.some.inj hit)
    simp only [run] at h
    split at h
    · contradiction
    · exact packet_length _ _ _ h

theorem archive_length {N raw s : ℕ} (F : Family N s) (rows : Returned raw)
    (pivots : PivotRows s) (j : ℕ) (bits tail : List Bool) (G : Family N s) (ps : PivotRows s)
    (hit : BitXUncut.archive F rows pivots j bits = some (.row (G,ps,marks),tail)) :
    G=F ∧ ps=pivots ∧ marks.length=rows.length+pivots.length := by
  unfold BitXUncut.archive at hit
  obtain ⟨⟨_|x,t⟩,ok,eq⟩ := Option.map_eq_some_iff.mp hit
  · cases eq
  · cases eq
    exact ⟨rfl,rfl,mounted_length _ _ _ _ ok⟩

end BitYBackend
set_option linter.hashCommand false in
#print axioms BitYBackend.archive_length
