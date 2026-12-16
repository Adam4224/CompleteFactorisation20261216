module

public import BitSparsePaidEnvelope

@[expose] public section

/-! Astra 6.2. Use the costed mounted solver on the actual returned rows
and pivot payload. Both implementations charge the same reserve. -/
namespace BitSparsePaidArchive
open NativeMixedLedger NativeObservedArchive
open BitSparseResidentLayout (archiveSupports)
set_option autoImplicit false

def archive {N raw s : ℕ} (F : Family N s) (rows : NativePhysicalPrepared.Returned raw)
    (pivots : PivotRows s) (j left : ℕ) (bits : List Bool) :
    Option ((ReachedPublicCursor.Public N s×List Bool)×ℕ) :=
  let M := BitSparseLiveReserve.fromSupports (archiveSupports F rows pivots)
  (BitSparsePaidEnvelope.reserve M j left bits).map fun ((r,tail),left) =>
    (((match r with | none => .failed | some payload => .row (F,pivots,payload)),tail),left)

theorem archive_eq {N raw s : ℕ} (F : Family N s) (rows : NativePhysicalPrepared.Returned raw)
    (pivots : PivotRows s) (j left : ℕ) (bits : List Bool) :
    archive F rows pivots j left bits=BitSparseResidentLayout.archive F rows pivots j left bits := by
  simp only [archive,BitSparseResidentLayout.archive]
  rw [(BitSparsePaidEnvelope.reached
    (BitSparseLiveReserve.fromSupports (archiveSupports F rows pivots)) j left bits).1]
  cases BitSparseResidentLayout.reserve
      (BitSparseLiveReserve.fromSupports (archiveSupports F rows pivots)) j left bits with
  | none => rfl
  | some out =>
    obtain ⟨⟨r,tail⟩,budget⟩ := out
    cases r <;> rfl

theorem archive_value {N raw s : ℕ} (F : Family N s) (rows : NativePhysicalPrepared.Returned raw)
    (pivots : PivotRows s) (j left : ℕ) (bits : List Bool)
    (fit : BitSparseResidentLayout.archiveBudget F rows pivots j≤left) :
    (archive F rows pivots j left bits).map Prod.fst=
      BitSparseDirectCursor.solve F id rows j (.row pivots) bits := by
  rw [archive_eq]
  exact BitSparseResidentLayout.archive_value F rows pivots j left bits fit

end BitSparsePaidArchive
set_option linter.hashCommand false in
#print axioms BitSparsePaidArchive.archive_value
