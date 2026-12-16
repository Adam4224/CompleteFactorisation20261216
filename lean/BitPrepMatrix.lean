module

public import BitPublicPaidTerminal
public import BitFlagScan

@[expose] public section

/-! The projection to the mounted solver carries the work of building
the actual matrix. No build is charged when pivoting stops early.
The size scan is a proof bound and need not run in the solver. -/
namespace BitPrepMatrix
open NativeMixedLedger (Family)
open NativeObservedArchive (PivotRows)
open NativePhysicalPrepared (Returned)
open ReachedPublicCursor (Public)
open MainInternalChildLoop (Outcome)
open BitFlagMountedCall (build)
open BitFlagScan (scan cap)
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 23000

variable {N raw : ℕ} {W : Type} (A : ℕ) (F : Family N N.size) (pack : W→PivotRows N.size)
  (log : Returned raw)

def solve (j left : ℕ) (p : Outcome N W) (input : List Bool) :
    Option ((Public N N.size×List Bool)×ℕ) × ℕ :=
  match p with
  | .failed => (some ((.failed,input),left),0)
  | .factor d cert => (some ((.factor d cert,input),left),0)
  | .row v =>
    let pivots := pack v
    let matrix := build A F log pivots
    let run := (BitSparsePaidEnvelope.reserve matrix.1.2 j left input).map fun ((r,tail),rest) =>
      (((match r with | none => .failed | some payload => .row (F,pivots,payload)),tail),rest)
    (run,matrix.2)

def ceiling (p : Outcome N W) : ℕ :=
  match p with
  | .row v =>
    let pivots := pack v
    cap A (log.length+pivots.length) (scan F log pivots).1
  | _ => 0

theorem value (j left : ℕ) (p : Outcome N W) (input : List Bool) :
    (solve A F pack log j left p input).1 =
      BitPublicPaidTerminal.solvePrepared A F pack log j left p input := by
  cases p <;> rfl

theorem bound (j left : ℕ) (p : Outcome N W) (input : List Bool) :
    (solve A F pack log j left p input).2 ≤ ceiling A F pack log p := by
  cases p with
  | failed | factor => exact le_rfl
  | row v => exact BitFlagScan.actual A F log (pack v)

end BitPrepMatrix
