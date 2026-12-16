module

public import BitFlagMountedCall

@[expose] public section

/-! The solver consumes its packet from the suffix of the actual pivot reply.
Only the comparison proof uses a reserve. -/
namespace BitXUncut

open NativeMixedLedger NativeObservedArchive
open MainInternalChildLoop (Outcome)
open ReachedPublicCursor (Public)
open BitSparseResidentLayout (archiveSupports archiveBudget addressWidth reachedFrame)

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

variable {N raw s : ℕ} (F : Family N s) (rows : NativePhysicalPrepared.Returned raw)
    (pivots : PivotRows s)

def archive (j : ℕ) (bits : List Bool) : Option (Public N s × List Bool) :=
  let M := (BitFlagMountedCall.build 0 F rows pivots).1
  (BitSparsePaidMounted.solve M.2 j bits).value.map fun (result,tail) =>
    ((match result with | none => .failed | some payload => .row (F,pivots,payload)),tail)

theorem archive_value (j : ℕ) (bits : List Bool) :
    archive F rows pivots j bits =
      BitSparseDirectCursor.solve F id rows j (.row pivots) bits := by
  rw [← BitSparsePaidArchive.archive_value F rows pivots j (archiveBudget F rows pivots j)
    bits le_rfl]
  unfold archive
  rw [BitFlagMountedCall.build_value,BitMountArchive.reached_value]
  simp only [
    BitSparsePaidArchive.archive,BitSparsePaidEnvelope.reserve,archiveBudget,le_refl,ite_true]
  cases (BitSparsePaidMounted.solve (BitSparseLiveReserve.fromSupports (archiveSupports F rows pivots))
    j bits).value with
  | none => rfl
  | some hit => obtain ⟨result,tail⟩ := hit; rfl

/-- Price of the reached solve, independent of any offered allowance. -/
theorem archive_price (j : ℕ) (bits : List Bool) :
    let M := (BitFlagMountedCall.build 0 F rows pivots).1.2
    let A := addressWidth (reachedFrame M j)
    (A+1)*(BitSparsePaidMounted.solve M j bits).work ≤ archiveBudget F rows pivots j := by
  rw [BitFlagMountedCall.build_value,BitMountArchive.reached_value]
  exact (BitSparsePaidEnvelope.reached _ j 0 bits).2

def solve {W : Type} (pack : W → PivotRows s) (j : ℕ) (p : Outcome N W) (bits : List Bool) :
    Option (Public N s × List Bool) :=
  match p with
  | .failed => some (.failed,bits)
  | .factor d cert => some (.factor d cert,bits)
  | .row w => archive F rows (pack w) j bits

theorem solve_value {W : Type} (pack : W → PivotRows s) (j : ℕ) :
    solve F rows pack j = BitSparseDirectCursor.solve F pack rows j := by
  funext p bits
  cases p with
  | failed | factor => rfl
  | row w => exact archive_value F rows (pack w) j bits

/-- Early exits consume zero bits. On rows the length is determined by
the actual matrix, including its reached column count. -/
theorem solve_length {W : Type} (pack : W → PivotRows s) (j : ℕ) (p : Outcome N W)
    {bits tail : List Bool} {answer : Public N s}
    (done : solve F rows pack j p bits = some (answer,tail)) :
    tail.length + ReachedNativePublicReader.quota F pack rows j p = bits.length := by
  rw [solve_value] at done
  exact BitSparseDirectCursor.solve_length F pack rows j p done

end BitXUncut

set_option linter.hashCommand false in
#print axioms BitXUncut.solve_value
set_option linter.hashCommand false in
#print axioms BitXUncut.archive_price
