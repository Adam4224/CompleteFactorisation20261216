module

public import BitFlagMountedCall
public import BitMountCoarse

@[expose] public section

/-! Astra 6.2. The bit charge for both matrix orientations is quadratic
in the number of emitted flags plus rows, at the actual key width. -/
namespace BitFlagMountPrice
open BitSparsePaidFold
open NativeMixedLedger NativeObservedArchive NativePrintedExtras
open BitMountCompact (compact)
open BitFlagMountedCall (cells tariff)
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem mount_bound {α : Type} {code : α→ℕ} {k : ℕ} (encode : (x:α)→Paid (code x) k) (xs : List (List α))
    (m : ℕ) (size : xs.length=m) :
    (BitMountArchive.mount (compact encode xs m)).work≤4096*(k+1)*(xs.length+xs.flatten.length+1+1)^2 := by
  subst m
  have h := (BitMountArchive.mount (compact encode xs xs.length)).fits
  have eq := congrArg List.length (BitSparsePublic.edges_tabulate (LatePublicSparseErasure.supports code xs xs.length))
  simp only [BitMountArchive.bill] at h
  have same := congrArg (fun e=>BitMountCoarse.budget xs.length xs.flatten.length
    (LatePublicSparseErasure.keys code xs).length (BitMountForward.visits xs.toArray xs.length) e k) eq
  exact (h.trans_eq same).trans (BitMountCoarse.actual code xs k)

variable {N raw s : ℕ} (A : ℕ) (F : Family N s) (rows : NativePhysicalPrepared.Returned raw) (pivots : PivotRows s)

theorem actual :
    let emitted := BitFlagRows.flags A F rows pivots
    let xs := emitted.1
    (BitFlagMountedCall.build A F rows pivots).2≤(A+1)*emitted.2+
      (4096*(51+1)*(xs.length+xs.flatten.length+1+1)^2+12*(cells xs+1))*tariff A F xs := by
  intro emitted xs
  have m : xs.length=rows.length+pivots.length := by
    change (BitFlagRows.flags A F rows pivots).1.length=_
    rw [BitFlagRows.flags_value]
    simp [BitSparseResidentLayout.archiveFlags,LiteralPublicFlags.flags]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (mount_bound (BitMountKeyCode.encode F.probeCount) xs _ m) _)) _

end BitFlagMountPrice
set_option linter.hashCommand false in
#print axioms BitFlagMountPrice.actual
