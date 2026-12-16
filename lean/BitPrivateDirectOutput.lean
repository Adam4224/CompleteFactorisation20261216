module

public import BitPrivateDirectDriver

@[expose] public section

/-! Continue from the actual initialized private slot through the shared
draw, chronological rows and the native public continuation. -/
namespace BitPrivateDirectOutput

open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open KalaiClassLaw KalaiCompositeRow PrivateCanonicalProduct PrivateChronological
open MainPrivateScreenScan MainPrivateStoppedDriver
open ReachedVerifiedFactorOutput (Factor OutputPlan terminal)
open BitPrivateDirectDriver (Screen Deliver use)
open RoughReachedSetupData (ProbeNumbers)
open NativeMixedLedger (FieldSlot)
open FifthIncomingNormalization (M)
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

def execute {N : ℕ} [NeZero N] (draw : Cursor (Option (Reduced N))) (screen : Screen N) (caps : Caps)
    (fuel : ℕ) (deliver : ℕ → Deliver N) : Cursor (Option (Factor N)) := fun bits =>
  let drawResult := draw bits
  match drawResult.1 with
  | none => (none,drawResult.2)
  | some t =>
    let I := PairCode.ofAccepted t
    match guard N I.a with
    | some d => deliver I.a (.factor d []) drawResult.2
    | none => BitPrivateDirectDriver.body draw screen caps I fuel 0 zeroCounts (deliver I.a) drawResult.2

theorem execute_eq {N raw pub : ℕ} [NeZero N] (draw : Cursor (Option (Reduced N)))
    (screen : Screen N) (ref : ReachedPrivatePlan.Screen N)
    (screenEq : ∀ b used a, screen b used a = (ref b used a).read)
    (caps : Caps) (afterRows : NativePhysicalPrepared.Returned raw → Reader (ReachedPublicCursor.Public N pub))
    (deliver : ℕ → Deliver N) (finishEq : ∀ i out, deliver i out =
      use (ReachedVerifiedFactorOutput.finish afterRows i out).read pureValue) :
    execute draw screen caps raw deliver = ReachedVerifiedFactorOutput.execute draw ref caps afterRows := by
  funext bits
  unfold execute ReachedVerifiedFactorOutput.execute ReachedVerifiedFactorOutput.plan
  rcases got : draw bits with ⟨result,rest⟩
  cases result with
  | none => simp only [OutputPlan.run, chain, got, Option.elim, pureValue]
  | some row =>
    simp only [OutputPlan.run, chain, got, Option.elim]
    cases guard N (PairCode.ofAccepted row).a with
    | none =>
      exact congrFun (BitPrivateDirectDriver.body_eq draw screen ref screenEq caps (PairCode.ofAccepted row)
        raw 0 zeroCounts (deliver (PairCode.ofAccepted row).a) _ (finishEq _)) rest
    | some d =>
      change deliver (PairCode.ofAccepted row).a (.factor d []) rest =
        OutputPlan.run none draw (terminal raw
          (ReachedVerifiedFactorOutput.finish afterRows (PairCode.ofAccepted row).a (.factor d []))) rest
      rw [finishEq, terminal, ←BitPrivateDirectDriver.use_read]
      rfl

def endOfRun {N raw pub : ℕ} [NeZero N]
    (after : NativePhysicalPrepared.Returned raw → SmallFactorStreamedTrials.Input (ReachedPublicCursor.Public N pub))
    (shared : ℕ) (out : ReachedPublicCursor.Private N) : Cursor (Option (Factor N)) :=
  ReachedPublicCursor.finish shared out (fun rows bits =>
    match after rows bits with
    | none => (.failed,[])
    | some res => res)

theorem end_of_run {N raw pub : ℕ} [NeZero N]
    (after : NativePhysicalPrepared.Returned raw → Reader (ReachedPublicCursor.Public N pub))
    (shared : ℕ) (out : ReachedPublicCursor.Private N) :
    endOfRun (fun r => (after r).read) shared out =
      use (ReachedVerifiedFactorOutput.finish after shared out).read pureValue := by
  funext bits
  cases out with
  | factor d used => rfl
  | exhausted used => rfl
  | returned rawObs kept result scalars =>
    cases result with
    | factor d => rfl
    | exhaustion r => rfl
    | invalidNorm => rfl
    | rows =>
      cases found : LiteralReachedArchive.readSlots (raw:=raw) kept with
      | none => simp only [endOfRun, ReachedPublicCursor.finish, ReachedVerifiedFactorOutput.finish, found,
          use, Reader.read, pureValue]
      | some rows =>
        cases publicReply : (after rows).read bits with
        | none => simp only [endOfRun, ReachedPublicCursor.finish, ReachedVerifiedFactorOutput.finish, found,
            publicReply, Reader.execute_bind, use]
        | some reply =>
          rcases reply with ⟨out, rest⟩
          cases out <;> simp only [endOfRun, ReachedPublicCursor.finish, ReachedVerifiedFactorOutput.finish,
            found, publicReply, Reader.execute_bind, use, Reader.read, pureValue]

end BitPrivateDirectOutput

set_option linter.hashCommand false in
#print axioms BitPrivateDirectOutput.execute_eq
