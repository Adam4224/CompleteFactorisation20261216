module

public import BitPrepTerminal
public import BitDenseSeededPaidTerminal
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! The same preparation debit covers slot reading, both quote passes
and the realized matrix. The ceiling is a proof certificate only.
No envelope or reference run is computed to decide a timeout. -/
namespace BitPrepDebit
open BitPrepTerminal (rows envelope rows_bound rows_value)
open BitPublicPaidTerminal (finish fits)
open BitPublicPrepRate (prep)
open LateOpenedProbePayoff (Data)
open NativeMixedLedger NativeObservedArchive
open RoughReachedSetupData (ProbeNumbers)
open BitPublicFinalCursor (Receipt Raw readSlotsWith)
open BitPublicPivotDebit (SourceForm auxForm reserveQuote)
open MainInternalChildLoop (Outcome)
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 26500

variable {k N n m : ℕ} [NeZero N] (D : Data k N n m) (out : D.Probes)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a : FieldSlot N.size→ProbeNumbers)
  (known : ∀i,a i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N))
  (form : SourceForm D)

def measured (A shared left prepare : ℕ) (state : ReachedPublicCursor.Private N)
    (bits : List Bool) : Option (Receipt N) × ℕ :=
  match state with
  | .returned _ kept .rows scalars =>
    rows D out rh grh a known form A shared left prepare kept scalars bits
  | s => (finish D out rh grh a known form A shared left prepare s bits,0)

def ceiling (A left prepare : ℕ) (state : ReachedPublicCursor.Private N) (bits : List Bool) :=
  match state with
  | .returned _ kept .rows _ => envelope D out rh grh a known form A left prepare kept bits
  | _ => 0

theorem measured_value (A shared left prepare : ℕ) (state : ReachedPublicCursor.Private N) (bits : List Bool) :
    (measured D out rh grh a known form A shared left prepare state bits).1 =
    finish D out rh grh a known form A shared left prepare state bits := by
  cases state with
  | factor | exhausted => rfl
  | returned spent kept result scalars =>
    cases result with
    | rows => exact rows_value D out rh grh a known form A shared left prepare spent kept scalars bits
    | factor | exhaustion | invalidNorm => rfl

theorem bound (A shared left prepare : ℕ) (state : ReachedPublicCursor.Private N) (bits : List Bool) :
    (measured D out rh grh a known form A shared left prepare state bits).2 ≤
      ceiling D out rh grh a known form A left prepare state bits := by
  cases state with
  | factor | exhausted => exact le_rfl
  | returned spent kept result scalars =>
    cases result with
    | rows => exact rows_bound D out rh grh a known form A shared left prepare kept scalars bits
    | factor | exhaustion | invalidNorm => exact le_rfl

def cutoff {α : Type} (fuel : ℕ) (run : Option α × ℕ) : Option α × ℕ :=
  if run.2 ≤ fuel then run else (none,fuel)

theorem cutoff_fits {α : Type} (fuel : ℕ) (run : Option α × ℕ) :
    (cutoff fuel run).2 ≤ fuel ∧
    ((cutoff fuel run).1 ≠ none → run.2 ≤ fuel ∧ (cutoff fuel run).1 = run.1) := by
  unfold cutoff
  split
  · next h => exact ⟨h,fun _ => ⟨h,rfl⟩⟩
  · exact ⟨le_rfl,fun h => (h rfl).elim⟩

def paid (A shared left pages : ℕ) (state : ReachedPublicCursor.Private N) (bits : List Bool) :=
  let budget := prep k N pages
  cutoff (min left budget) (measured D out rh grh a known form A shared left budget state bits)

theorem debit (A shared left pages : ℕ) (state : ReachedPublicCursor.Private N) (bits : List Bool) :
    let q := paid D out rh grh a known form A shared left pages state bits
    let r := measured D out rh grh a known form A shared left (prep k N pages) state bits
    q.2 ≤ min left (prep k N pages) ∧
      (q.1 ≠ none → r.2 ≤ min left (prep k N pages) ∧ q.1 = r.1) :=
  cutoff_fits _ _

theorem paid_value (A shared left pages : ℕ) (state : ReachedPublicCursor.Private N) (bits : List Bool)
    (room : ceiling D out rh grh a known form A left (prep k N pages) state bits ≤
      min left (prep k N pages)) :
    (paid D out rh grh a known form A shared left pages state bits).1 =
      finish D out rh grh a known form A shared left (prep k N pages) state bits := by
  have ok := (bound D out rh grh a known form A shared left (prep k N pages) state bits).trans room
  unfold paid
  dsimp only
  rw [cutoff,ite_eq_left ok,measured_value]

end BitPrepDebit
