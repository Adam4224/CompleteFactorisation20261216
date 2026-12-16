module

public import BitPublicPivotDebit
public import BitPublicFinalCursor
public import BitPublicResidentField
public import BitFlagMountedCall

@[expose] public section

/-! Astra 6.2. Pass the verified resident family into the mounted sparse solver
after the actual auxiliary pivot, preserving its outcome, suffix and balance. -/
namespace BitPublicPaidTerminal

open LateOpenedProbePayoff (Data)
open NativeMixedLedger NativeObservedArchive
open RoughReachedSetupData (ProbeNumbers)
open BitPublicFinalCursor (Receipt Raw readSlotsWith)
open BitPublicPivotDebit (SourceForm auxForm reserveQuote)
open MainInternalChildLoop (Outcome)

set_option maxHeartbeats 10000000
set_option maxRecDepth 26500

variable {k N n m : ℕ} [NeZero N] (D : Data k N n m) (out : D.Probes)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a : FieldSlot N.size→ProbeNumbers)
  (known : ∀i,a i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N))

abbrev family : Family N N.size := BitPublicResidentField.family D out a known

def solvePrepared {r : ℕ} {W : Type} (A : ℕ) (F : Family N N.size) (pack : W→PivotRows N.size)
    (log : NativePhysicalPrepared.Returned r) (j left : ℕ) (p : Outcome N W)
    (input : List Bool) : Option ((ReachedPublicCursor.Public N N.size×List Bool)×ℕ) :=
  match p with
  | .failed => some ((.failed,input),left)
  | .factor d cert => some ((.factor d cert,input),left)
  | .row p => BitFlagMountedCall.archive A F log (pack p) j left input

theorem solvePrepared_value {r : ℕ} {W : Type} (A : ℕ) (F : Family N N.size) (pack : W→PivotRows N.size)
    (log : NativePhysicalPrepared.Returned r) (j left : ℕ) (p : Outcome N W)
    (input : List Bool) : solvePrepared A F pack log j left p input =
      BitPublicSparseReserve.solve F pack log j left p input := by
  cases p with
  | failed => rfl
  | factor d cert => rfl
  | row p => exact BitFlagMountedCall.archive_eq A F log (pack p) j left input

private theorem solve_cast {r s : ℕ} {W : Type} (same : r=s) (A : ℕ) (F : Family N N.size)
    (pack : W→PivotRows N.size) (log : NativePhysicalPrepared.Returned r)
    (j left : ℕ) (p : Outcome N W) (input : List Bool) :
    solvePrepared A F pack (cast (congrArg NativePhysicalPrepared.Returned same) log) j left p input=
      solvePrepared A F pack log j left p input := by
  cases same
  rfl

def rawAgreement (k N : ℕ) [NeZero N] :
    Raw (k:=k) (N:=N)=BitPrivateInitializedSlot.raw k N :=
  (BitPrivateInitializedSlot.raw_eq (Nat.pos_of_ne_zero (NeZero.ne N)) k).symm

def numericalRows (k N : ℕ) [NeZero N]
    (log : NativePhysicalPrepared.Returned (Raw (k:=k) (N:=N))) :
    NativePhysicalPrepared.Returned (BitPrivateInitializedSlot.raw k N) :=
  cast (congrArg NativePhysicalPrepared.Returned (rawAgreement k N)) log

def sparse (form : SourceForm D) (A : ℕ) (log : NativePhysicalPrepared.Returned (Raw (k:=k) (N:=N)))
    (left : ℕ) (input : List Bool) : Option ((ReachedPublicCursor.Public N N.size×List Bool)×ℕ) :=
  (BitPublicPivotDebit.reserve D rh grh a form log left input).bind fun ((p,tail),rest)=>
    let F := family D out a known
    solvePrepared A F (BitPublicSparseReserve.pack D) (numericalRows k N log)
      (BitPublicSparseReserve.markWidthWith k N n m a) rest p tail

theorem sparse_value (form : SourceForm D) (sameForm : ∀i,form i=auxForm D i)
    (ok : ∃Fs,D.auxResult=.row Fs) (A : ℕ) (log : NativePhysicalPrepared.Returned (Raw (k:=k) (N:=N)))
    (left : ℕ) (input : List Bool) (fit : reserveQuote D a form log≤left) :
    sparse D out rh grh a known form A log left input =
      BitPublicSparseReserve.reservedWith D out rh grh log a known (left-reserveQuote D a form log) input := by
  rw [sparse,BitPublicPivotDebit.reserve_value D rh grh a form sameForm ok log left input fit]
  let p := BitPublicPivotCursor.execute rh grh k N (BitPublicPivotCursor.draws D) D.auxSeed.base.form
      (fun i=>(a (BitPublicPivotCursor.auxSlot D i)).bad) (LiteralLatePivotPhase.snapshot log) input
  rw [show family D out a known = (BitPublicSparseReserve.preparedWith D out rh grh log a known).1 from
    BitPublicResidentField.prepared_family D out a known rh grh log]
  let F := (BitPublicSparseReserve.preparedWith D out rh grh log a known).1
  let w := BitPublicSparseReserve.markWidthWith k N n m a
  let rem := left-reserveQuote D a form log
  change (p.map (fun hit=>(hit,rem))).bind (fun ((got,tail),rest)=>
    solvePrepared A F (BitPublicSparseReserve.pack D) (numericalRows k N log) w rest got tail) =
      (match p with
      | none=>none
      | some (got,tail)=>BitPublicSparseReserve.solve F (BitPublicSparseReserve.pack D) log w rem got tail)
  cases p with
  | none => rfl
  | some row =>
    obtain ⟨got,tail⟩ := row
    exact (solve_cast (rawAgreement k N) A F (BitPublicSparseReserve.pack D) log w rem got tail).trans
      (solvePrepared_value A F (BitPublicSparseReserve.pack D) log w rem got tail)

end BitPublicPaidTerminal

set_option linter.hashCommand false in
#print axioms BitPublicPaidTerminal.sparse_value
