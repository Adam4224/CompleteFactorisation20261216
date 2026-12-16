module

public import BitPrepRate
public import BitFlagScanRate
public import BitPrepQuoteRate
public import BitPrepDebit
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! A local sufficient condition for the initialized caller. Page counts
and word prices are tested separately. The proof does not run the
matrix solver to obtain either quantity. -/
namespace BitPrepProfile
open BitPrepRate (Profile Fits combine twice empty optional)
open BitPrepPivot (Log afterSlots)
open BitPrepTerminal (Kept envelope)
open BitPublicPrepRate (weight prep)
open LateOpenedProbePayoff (Data)
open NativeMixedLedger NativeObservedArchive
open RoughReachedSetupData (ProbeNumbers)
open BitPublicFinalCursor (Receipt Raw readSlotsWith)
open BitPublicPivotDebit (SourceForm auxForm reserveQuote)
open MainInternalChildLoop (Outcome)
open BitPublicPaidTerminal (numericalRows)
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 26500

variable {k N n m : ℕ} [NeZero N] (D : Data k N n m) (out : D.Probes)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a : FieldSlot N.size→ProbeNumbers)
  (known : ∀i,a i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N))
  (form : SourceForm D)


section Matrix
variable {r : ℕ} {W : Type} (A : ℕ) (F : Family N N.size) (pack : W → PivotRows N.size)
  (log : NativePhysicalPrepared.Returned r)

def matrix (p : Outcome N W) : Profile :=
  match p with
  | .row v =>
    let pivots := pack v
    let count := log.length+pivots.length
    ⟨count, BitFlagScanRate.rate A count (BitFlagScan.scan F log pivots).1⟩
  | _ => empty

omit [NeZero N] in
theorem matrix_fits (p : Outcome N W) :
    Fits (matrix A F pack log p) (BitPrepMatrix.ceiling A F pack log p) := by
  cases p with
  | failed | factor => exact BitPrepRate.nil
  | row v =>
    exact fun pages h => BitFlagScanRate.quadratic A (log.length+(pack v).length)
      (BitFlagScan.scan F log (pack v)).1 pages h

end Matrix

def quoted (A : ℕ) (rows : Log k N) (left : ℕ) (bits : List Bool) : Profile :=
  combine (twice ⟨rows.length,BitPrepQuoteRate.rate D a form rows⟩)
    (optional (BitPublicPivotDebit.reserve D rh grh a form rows left bits) fun u =>
      matrix A (BitPublicPaidTerminal.family D out a known) (BitPublicSparseReserve.pack D)
        (numericalRows k N rows) u.1.1)

theorem quoted_fits (A : ℕ) (rows : Log k N) (left : ℕ) (bits : List Bool) :
    Fits (quoted D out rh grh a known form A rows left bits)
      (afterSlots D out rh grh a known form A left bits rows) := by
  unfold quoted afterSlots
  apply BitPrepRate.add
  · exact BitPrepRate.double (BitPrepQuoteRate.quadratic D a form rows)
  · apply BitPrepRate.map
    exact fun u => matrix_fits A (BitPublicPaidTerminal.family D out a known)
      (BitPublicSparseReserve.pack D) (numericalRows k N rows) u.1.1

def archive (A left prepare : ℕ) (kept : Kept) (bits : List Bool) : Profile :=
  combine ⟨kept.length,BitPrepQuoteRate.slotsRate k N kept⟩
    (optional (readSlotsWith k N kept)
      (fun rows => quoted D out rh grh a known form A rows (left-prepare) bits))

theorem archive_fits (A left prepare : ℕ) (kept : Kept) (bits : List Bool) :
    Fits (archive D out rh grh a known form A left prepare kept bits)
      (envelope D out rh grh a known form A left prepare kept bits) := by
  unfold archive envelope
  apply BitPrepRate.add
  · exact BitPrepQuoteRate.slots_quadratic k N kept
  · apply BitPrepRate.map
    exact fun rows => quoted_fits D out rh grh a known form A rows (left-prepare) bits

def profile (A left prepare : ℕ) (state : ReachedPublicCursor.Private N) (bits : List Bool) : Profile :=
  match state with
  | .returned _ kept .rows _ => archive D out rh grh a known form A left prepare kept bits
  | _ => empty

theorem profile_fits (A left prepare : ℕ) (state : ReachedPublicCursor.Private N) (bits : List Bool) :
    Fits (profile D out rh grh a known form A left prepare state bits)
      (BitPrepDebit.ceiling D out rh grh a known form A left prepare state bits) := by
  cases state with
  | factor | exhausted => exact BitPrepRate.nil
  | returned spent kept result scalars =>
    cases result with
    | rows => exact archive_fits D out rh grh a known form A left prepare kept bits
    | factor | exhaustion | invalidNorm => exact BitPrepRate.nil

theorem adequate (A left pages : ℕ) (state : ReachedPublicCursor.Private N) (bits : List Bool)
    (available : prep k N pages ≤ left)
    (count : (profile D out rh grh a known form A left (prep k N pages) state bits).pages ≤ pages)
    (cost : (profile D out rh grh a known form A left (prep k N pages) state bits).coeff ≤ weight k N) :
    BitPrepDebit.ceiling D out rh grh a known form A left (prep k N pages) state bits ≤
      min left (prep k N pages) := by
  rw [min_eq_right available]
  exact BitPrepRate.reserve (profile_fits D out rh grh a known form A left (prep k N pages) state bits)
    k N pages count cost

end BitPrepProfile
set_option linter.hashCommand false in
#print axioms BitPrepProfile.adequate
