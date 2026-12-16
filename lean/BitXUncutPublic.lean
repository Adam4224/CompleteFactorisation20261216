module

public import BitXUncutSparse
public import BitDenseSeededPaidTerminal
public import Batteries.Tactic.OpenPrivate
import all BitPrivatePaidPublic

@[expose] public section

/-! One private capture and its public continuation. Each bind is on the actual
suffix. No local reserve, replay or refusal changes the value of the cursor. -/
namespace BitXUncut

open LateOpenedProbePayoff (Data)
open NativeMixedLedger NativeObservedArchive
open RoughReachedSetupData (ProbeNumbers)
open BitPublicFinalCursor (Raw readSlotsWith)
open BitPublicPivotDebit (SourceForm auxForm needed pivot)
open BitAuxiliaryNumberSchedule (mount)
open SmallFactorStreamedTrials (Input thenRead ret transform)
open ReachedVerifiedFactorOutput (Factor)
open BitPublicPaidTerminal (numericalRows)
open private public_cast from BitPrivatePaidPublic

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 27000

variable {k N n m : ℕ} [NeZero N] (D : Data k N n m) (out : D.Probes)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a : FieldSlot N.size→ProbeNumbers)
  (known : ∀i,a i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N))
  (form : SourceForm D)

/-- The paid queue projects to the same field scan for fee zero. The matrix
and mark width are requested only after the queue has actually returned. -/
def readPublic (log : NativePhysicalPrepared.Returned (Raw (k:=k) (N:=N))) :
    Input (ReachedPublicCursor.Public N N.size) :=
  let S := mount k N
  let ps := needed (k:=k) (N:=N) S log
  thenRead (BitAuxiliaryPaidDrive.cursor (pivot D rh grh 0 S a form ps)) fun reply =>
    solve (BitPublicResidentField.family D out a known) (numericalRows k N log)
      (BitPublicSparseReserve.pack D) (BitPublicSparseReserve.markWidthWith k N n m a) reply

omit [NeZero N] in
private theorem solve_cast {r s t : ℕ} {W : Type} (same : r=s)
    (F : Family N t) (log : NativePhysicalPrepared.Returned r) (pack : W→PivotRows t) (j : ℕ) :
    solve F (cast (congrArg NativePhysicalPrepared.Returned same) log) pack j =
      solve F log pack j := by
  cases same
  rfl

theorem readPublic_value (sameForm : ∀i,form i=auxForm D i)
    (ok : ∃Fs,D.auxResult=.row Fs) (log : NativePhysicalPrepared.Returned (Raw (k:=k) (N:=N))) :
    readPublic D out rh grh a known form log =
      (ReachedEveryProbeTable.publicReader D out rh grh log).read := by
  rw [← BitPublicSparseReserve.readCached_value D out rh grh log a known]
  unfold readPublic
  dsimp only
  rw [BitPublicPivotDebit.pivot_value D rh grh 0 a form sameForm ok log,
    BitPublicResidentField.prepared_family D out a known rh grh log]
  unfold numericalRows
  rw [solve_cast (BitPrivateInitializedSlot.raw_eq (Nat.pos_of_ne_zero (NeZero.ne N)) k).symm,
    solve_value]
  rfl

private theorem backend_cast {r s t : ℕ} (same : r=s)
    (log : NativePhysicalPrepared.Returned r) (pivots : PivotRows t)
    (F : Family N t) (shared : ℕ) (scalars : List (ℕ×PrivateChronological.Row N))
    (bits : List (ℕ×ZMod 2)) :
    (BitPublicFinalClock.finish 0 ⟨cast (congrArg NativePhysicalPrepared.Returned same) log,pivots⟩
      F shared scalars bits).1 = LiteralCompletedBackend.continuePayload ⟨log,pivots⟩ F shared scalars bits := by
  cases same
  exact BitPublicFinalClock.finish_value _ _ _ _ _ _

def finish (shared : ℕ) (captured : ReachedPublicCursor.Private N) : Input (Option (Factor N)) :=
  match captured with
  | .factor d _ => ret (LiteralChronologicalBackend.verify d)
  | .exhausted _ => ret none
  | .returned _ kept result scalars =>
    match result with
    | .factor d => ret (some d)
    | .exhaustion _ | .invalidNorm => ret none
    | .rows =>
      match readSlotsWith k N kept with
      | none => ret none
      | some log => transform (readPublic D out rh grh a known form log) fun reply =>
        match reply with
        | .failed => none
        | .factor d cert => some ⟨d,cert⟩
        | .row (F,pivots,bits) =>
          (BitPublicFinalClock.finish 0 ⟨numericalRows k N log,pivots⟩ F shared scalars bits).1

theorem finish_value (sameForm : ∀i,form i=auxForm D i)
    (ok : ∃Fs,D.auxResult=.row Fs) (shared : ℕ) (captured : ReachedPublicCursor.Private N) :
    finish D out rh grh a known form shared captured =
      (ReachedVerifiedFactorOutput.finish (ReachedEveryProbeTable.publicReader D out rh grh) shared captured).read := by
  rw [BitPublicPivotCursor.finish_value]
  cases captured with
  | factor | exhausted => rfl
  | returned spent kept result scalars =>
    cases result with
    | factor | invalidNorm | exhaustion => rfl
    | rows =>
      simp only [finish,BitPublicPivotCursor.finish,BitPublicFinalCursor.readSlotsWith_value]
      cases LiteralReachedArchive.readSlots (raw:=Raw (k:=k) (N:=N)) kept with
      | none => rfl
      | some log =>
        dsimp only
        rw [readPublic_value D out rh grh a known form sameForm ok log,
          BitPublicPivotCursor.readPublic_value]
        apply congrArg (transform _)
        funext reply
        cases reply with
        | failed | factor => rfl
        | row found =>
          obtain ⟨F,pivots,bits⟩ := found
          exact backend_cast (BitPrivateInitializedSlot.raw_eq (Nat.pos_of_ne_zero (NeZero.ne N)) k).symm
            log pivots F shared scalars bits

open BitDenseSeededWatchdog (Forms)
open FairCursorLaw (pureValue)
open FifthIncomingNormalization (M)

def continued (F : Forms N n m) (pos : 0<N) (tape : List Bool) : Option (Factor N) × List Bool :=
  BitPrivateCapture.forward (fun x =>
    BitPrivateDirectDriver.use
      (finish D out rh grh a known (BitDenseSeededWatchdog.auxForm D F) x.1 x.2) pureValue)
    (BitPrivatePaidPublic.capture D a rh grh pos tape)

theorem continued_eq (F : Forms N n m) (pos : 0<N) (same : ∀i,F i=(D.P i).form)
    (ok : ∃Fs,D.auxResult=.row Fs) (C d : ℕ) (big : 16≤M N) (tape : List Bool) :
    continued D out rh grh a known F pos tape = ReachedEveryProbeTable.run D out rh grh C d tape := by
  let ref := ReachedEveryProbeTable.publicReader D out rh grh
  let after : BitPrivateDenseEpoch.Public k N := fun rows =>
    (ref (cast (congrArg NativePhysicalPrepared.Returned (BitPrivateInitializedSlot.raw_eq pos k)) rows)).read
  calc
    _ = BitPrivateCapture.forward (fun x => BitPrivateDirectOutput.endOfRun after x.1 x.2)
        (BitPrivatePaidPublic.capture D a rh grh pos tape) := by
      unfold continued
      apply congrArg (fun next => BitPrivateCapture.forward next (BitPrivatePaidPublic.capture D a rh grh pos tape))
      funext x
      rw [finish_value D out rh grh a known _ (BitDenseSeededWatchdog.auxForm_eq D F same) ok]
      exact (public_cast (BitPrivateInitializedSlot.raw_eq pos k) ref x.1 x.2).symm
    _ = BitPrivateDenseEpoch.run D a rh grh pos after tape :=
      BitPrivatePaidPublic.capture_output D a rh grh pos after tape
    _ = _ := congrFun (BitPrivateDenseEpoch.run_eq D out a known rh grh pos big after (fun _ => rfl) C d) tape

end BitXUncut

set_option linter.hashCommand false in
#print axioms BitXUncut.continued_eq
