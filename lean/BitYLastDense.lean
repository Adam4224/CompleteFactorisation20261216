module

public import BitXUncutSparse

@[expose] public section

/-! The vector delivered to reconstruction is dense on precisely
the private rows followed by the public pivots. -/
namespace BitYLast
open SparseSupportTranspose (Table)
open BitSparseCoreMounted (run solvePacket)
open BitSparseCorePrice (Vector)
open BitSparseIndexed (keyed_length)
open NativeMixedLedger (Family)
open NativeObservedArchive (PivotRows)
set_option maxHeartbeats 3200000
set_option maxRecDepth 25000

variable {m c w : ℕ} {fw : Table m (List (Fin c))} {bw : Table c (List (Fin m))}
  {p : List (ℕ×ZMod 2)}

private theorem checked {i : Fin m} {z : Vector m w}
    (h : (BitSparseCorePrice.check bw i z).1=some p) : p.length=m := by
  unfold BitSparseCorePrice.check at h
  split at h
  · split at h
    · contradiction
    · dsimp only at h
      split at h
      · obtain rfl := Option.some.inj h
        exact keyed_length _
      · contradiction
  · contradiction

private theorem dense_trial {f : SparseBitPolynomial.Word} {i : Fin m} {d u v : Vector m w}
    {e : Vector c w} (h : (BitSparseCorePrice.trial f fw bw i d e v u).reply=some p) :
    p.length=m := by
  simp only [BitSparseCorePrice.trial] at h
  split at h
  · contradiction
  · split at h
    · exact checked h
    · contradiction

theorem dense_run {j : ℕ} {bits : List Bool} (h : (run fw bw j bits).1=some p) : p.length=m := by
  unfold run at h
  split at h
  · contradiction
  · simp only [solvePacket] at h
    split at h
    · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
      exact dense_trial eq
    · contradiction

theorem dense {N raw s : ℕ} {F F' : Family N s}
    {rows : NativePhysicalPrepared.Returned raw} {qs qs' : PivotRows s}
    {j : ℕ} {bits tail : List Bool}
    (h : BitXUncut.archive F rows qs j bits=some (.row (F',qs',p),tail)) :
    F'=F ∧ qs'=qs ∧ p.length=rows.length+qs.length := by
  rw [BitXUncut.archive_value] at h
  simp only [BitSparseDirectCursor.solve] at h
  split at h
  · contradiction
  · simp only [BitSparseCoreMounted.afterPivot,BitSparseCoreMounted.archive] at h
    split at h
    · simp at h
    · simp at h
    · rename_i hq
      split at hq
      · simp at hq
      · rename_i eq
        cases hq
        cases h
        exact ⟨rfl,rfl,dense_run eq⟩

end BitYLast
#print axioms BitYLast.dense
