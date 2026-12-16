module

public import BitTapePrivateSourceData
public import BitTapeScreenReportKeep
public import BitAuxiliarySourceCursor

@[expose] public section

/-! Three stopped quotas with an externally supplied trial.
Only the two charge bits and the trial's outcome cross this boundary. -/
noncomputable section
namespace BitTape.Frame
open BitXCode (T num)
open SmallFactorStreamedTrials (Input transform thenRead)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open FifthRecursiveSourceTransaction (Result)
open Private.Source (eventTree outTree)
open TreeIO (state width)
open BitYSource.Frame (run expense)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

variable {N : ℕ}
def input (ctx : T) (raw alg cand : ℕ) :=
  T.pair ctx (.pair (num raw) (.pair (num alg) (num cand)))

def TrialExec (once : Input (Result N Unit)) (ctx : T) (B : Draw.Block Pair.Port)
    (R A C : ℕ) : Prop :=
  ∀ {bits t : List Bool} {z : Result N Unit}, once bits=some (z,t) →
    ∃ u, bits=u++t ∧ B.Exec (state ctx true) (state (eventTree z) false) u
      (R+expense A C (some (z,t)))

def price (d W R A C raw alg cand : ℕ) :=
  (raw+1)*(W+2)^d + raw*R + alg*A + cand*C

def Spec (program : Draw.Block Pair.Port → Draw.Block Pair.Port) (d : ℕ) : Prop :=
  ∀ {N : ℕ} {once : Input (Result N Unit)} {ctx : T} {B : Draw.Block Pair.Port}
    {R A C : ℕ} {W raw alg cand : ℕ} {bits t : List Bool} {z : Outcome N Word},
    TrialExec once ctx B R A C → width ctx≤W → raw.size≤W → alg.size≤W → cand.size≤W →
    run once raw alg cand bits=some (z,t) → ∃ u, bits=u++t ∧
      (program B).Exec (state (input ctx raw alg cand) true) (state (outTree z) false) u
        (price d W R A C raw alg cand)

theorem drives (once : Input (Result N Unit)) (raw alg cand : ℕ) :
    BitAuxiliarySourceCursor.drive once raw alg cand=BitPrivateFrameInput.drive once raw alg cand := by
  induction raw generalizing alg cand with
  | zero => rfl
  | succ raw ih =>
    cases alg with
    | zero => rfl
    | succ alg =>
      cases cand with
      | zero => rfl
      | succ cand =>
        rw [BitAuxiliarySourceCursor.drive,BitPrivateFrameInput.drive]
        apply congrArg (thenRead once)
        funext z
        simp only [BitAuxiliarySourceCursor.numericCharge_value,BitPrivateFrameInput.charge_eq,ih]

theorem public_agrees (once : Input (Result N Unit)) (raw alg cand : ℕ) :
    transform (BitAuxiliarySourceCursor.drive once raw alg cand) Prod.snd =
      run once raw alg cand := by
  rw [drives];rfl

end BitTape.Frame
#print axioms BitTape.Frame.public_agrees
