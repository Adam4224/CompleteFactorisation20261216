module

public import BitFlagRows
public import BitMountArchive

@[expose] public section

/-! Astra 6.2. Construct the actual public flag rows and both sparse
orientations before the separate solver reservation. -/
namespace BitFlagMountedCall
open NativeMixedLedger NativeObservedArchive NativePrintedExtras
open ReachedPublicCursor (Public)
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {N raw s : ℕ} (A : ℕ) (F : Family N s) (rows : NativePhysicalPrepared.Returned raw) (pivots : PivotRows s)

def cells {α : Type} (xs : List (List α)) := (xs.map (fun row=>row.length+1)).sum

def tariff (xs : List (List (MatrixKey F))) :=
  let width := BitFlagRows.largest (BitFlagRows.largest (BitArchiveKeys.width F.probeCount)) xs
  BitMountKeyCode.unit (16*width+A+(cells xs).size+4)

def build :=
  let r := BitFlagRows.flags A F rows pivots
  let t := BitMountArchive.mount (BitMountCompact.compact (BitMountKeyCode.encode F.probeCount) r.1 (rows.length+pivots.length))
  (t.value,(A+1)*r.2+(t.work+12*(cells r.1+1))*tariff A F r.1)

theorem build_value : (build A F rows pivots).1=(BitMountArchive.reached F rows pivots).value := by
  let f := fun xs : List (List (MatrixKey F))=>
    (BitMountArchive.mount (BitMountCompact.compact (BitMountKeyCode.encode F.probeCount) xs (rows.length+pivots.length))).value
  exact congrArg f (BitFlagRows.flags_value A F rows pivots)

def archive (j left : ℕ) (input : List Bool) : Option ((Public N s×List Bool)×ℕ) :=
  let matrix := (build A F rows pivots).1
  (BitSparsePaidEnvelope.reserve matrix.2 j left input).map fun ((r,tail),left) =>
    (((match r with | none => .failed | some payload => .row (F,pivots,payload)),tail),left)

theorem archive_eq (j left : ℕ) (input : List Bool) : archive A F rows pivots j left input=
    BitSparsePaidArchive.archive F rows pivots j left input := by
  unfold archive BitSparsePaidArchive.archive
  rw [build_value,BitMountArchive.reached_value]; rfl

end BitFlagMountedCall
set_option linter.hashCommand false in
#print axioms BitFlagMountedCall.archive_eq
