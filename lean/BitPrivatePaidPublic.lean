module

public import BitPrivateDenseEpoch
public import BitPrivateCapture
public import BitPrivatePaidScreen
public import BitPublicWatchdog

@[expose] public section

/-! The actual chronological private capture is consumed once by the paid
public terminal on its own unread tape and already initialized probe table. -/
namespace BitPrivatePaidPublic

open FairStoppedSuffix FairCursorLaw
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open LateOpenedProbePayoff (Data)
open FifthIncomingNormalization (M)
open ReachedVerifiedFactorOutput (Factor)
open BitPublicFinalCursor (Receipt)

set_option maxHeartbeats 2100000
set_option maxRecDepth 11000

variable {k N n m : ℕ} [NeZero N] (D : Data k N n m) (table : FieldSlot N.size → ProbeNumbers)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N)

def capture : Cursor (Option (BitPrivateCapture.Captured N)) :=
  let fuel := BitPrivateInitializedSlot.raw k N
  let draw := KalaiBinaryClassCursor.accepted rh grh N (BitPrivateCachedOutput.drawLimits N fuel)
  let caps := BitPrivateInitializedSlot.caps k N (BitPrivateInitializedSlot.columns k N n m table)
  let screen : BitPrivateDirectDriver.Screen N := fun _ =>
    BitPrivatePaidScreen.mount D table rh grh pos
  BitPrivateCapture.run draw screen caps fuel

theorem capture_output (after : BitPrivateDenseEpoch.Public k N) (tape : List Bool) :
    BitPrivateCapture.forward (fun x => BitPrivateDirectOutput.endOfRun after x.1 x.2)
      (capture D table rh grh pos tape) = BitPrivateDenseEpoch.run D table rh grh pos after tape := by
  simp only [capture,BitPrivatePaidScreen.mount_eq]
  exact BitPrivateCapture.execute_forward _ _ _ _ _ tape

variable (probes : D.Probes)
  (known : ∀ i, table i = RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N))

def receive (left : ℕ) (deliver : ℕ → ReachedPublicCursor.Private N → List Bool → Option (Receipt N))
    (tape : List Bool) : Option (Receipt N) :=
  match capture D table rh grh pos tape with
  | (none,tail) => some ⟨none,tail,left,0⟩
  | (some (shared,out), tail) => deliver shared out tail

noncomputable def receipt (A left : ℕ) (tape : List Bool) : Option (Receipt N) :=
  receive D table rh grh pos left (fun shared => BitPublicWatchdog.finish D probes rh grh table known A shared left) tape

noncomputable def run (A left : ℕ) (tape : List Bool) : Option (Factor N) × List Bool :=
  ((receipt D table rh grh pos probes known A left tape).map Receipt.value).getD (none,[])

def fits (A left : ℕ) (tape : List Bool) : Prop :=
  match capture D table rh grh pos tape with
  | (none,_) => True
  | (some (_,state),tail) => BitPublicWatchdog.fits D probes rh grh table known A left state tail

private theorem public_cast {raw reference p : ℕ} (eq : raw=reference)
    (after : NativePhysicalPrepared.Returned reference → FairStoppedSuffix.Reader (ReachedPublicCursor.Public N p))
    (shared : ℕ) (out : ReachedPublicCursor.Private N) :
    BitPrivateDirectOutput.endOfRun (fun rows => (after (cast (congrArg NativePhysicalPrepared.Returned eq) rows)).read)
      shared out = BitPrivateDirectDriver.use (ReachedVerifiedFactorOutput.finish after shared out).read pureValue := by
  cases eq
  exact BitPrivateDirectOutput.end_of_run after shared out

include known in
theorem receive_eq (left C d : ℕ) (big : 16≤M N) (tape : List Bool)
    (deliver : ℕ → ReachedPublicCursor.Private N → List Bool → Option (Receipt N))
    (agrees : ∀ shared out tail, capture D table rh grh pos tape = (some (shared,out),tail) →
      (deliver shared out tail).map Receipt.value =
        (ReachedVerifiedFactorOutput.finish (ReachedEveryProbeTable.publicReader D probes rh grh) shared out).read tail) :
    ((receive D table rh grh pos left deliver tape).map Receipt.value).getD (none,[]) =
      ReachedEveryProbeTable.run D probes rh grh C d tape := by
  let ref := ReachedEveryProbeTable.publicReader D probes rh grh
  let after : BitPrivateDenseEpoch.Public k N := fun rows =>
    (ref (cast (congrArg NativePhysicalPrepared.Returned (BitPrivateInitializedSlot.raw_eq pos k)) rows)).read
  calc
    _ = BitPrivateCapture.forward (fun x => BitPrivateDirectOutput.endOfRun after x.1 x.2)
        (capture D table rh grh pos tape) := by
      unfold receive
      cases available : capture D table rh grh pos tape with
      | mk got rest =>
        cases got with
        | none => rfl
        | some reached =>
          obtain ⟨shared,out⟩ := reached
          have h := agrees shared out rest available
          simp only [BitPrivateCapture.forward]
          rw [public_cast (BitPrivateInitializedSlot.raw_eq pos k) ref shared out, h]
          unfold BitPrivateDirectDriver.use
          cases (ReachedVerifiedFactorOutput.finish ref shared out).read rest <;> rfl
    _ = BitPrivateDenseEpoch.run D table rh grh pos after tape := capture_output D table rh grh pos after tape
    _ = _ := congrFun (BitPrivateDenseEpoch.run_eq D probes table known rh grh pos big after (fun _ => rfl) C d) tape

theorem run_eq (A left C d : ℕ) (big : 16≤M N) (tape : List Bool)
    (paid : fits D table rh grh pos probes known A left tape) :
    run D table rh grh pos probes known A left tape = ReachedEveryProbeTable.run D probes rh grh C d tape := by
  unfold run receipt
  apply receive_eq D table rh grh pos probes known left C d big tape
  intro shared out tail reached
  exact BitPublicWatchdog.finish_value D probes rh grh table known A shared left out tail
    (by simpa only [fits,reached] using paid)

end BitPrivatePaidPublic

set_option linter.hashCommand false in
#print axioms BitPrivatePaidPublic.run_eq
