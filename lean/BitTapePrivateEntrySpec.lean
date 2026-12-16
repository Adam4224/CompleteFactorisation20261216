module

public import BitTapePrivateSourceData
public import BitTapeProbeCacheFlag
public import BitTapePreHitMainStage
public import BitYSourceLaunch
public import BitYSparseLog

@[expose] public section

/-! Private source acceptance contract. A call takes the short packet
and the requested prime and returns one serialized outcome on the same
physical stack. The caller retains the multiplicity. -/
noncomputable section
namespace BitTape.Private.Entry
open BitXCode (T num)
open BitTape.Probe.Cache (packet Prepared Load)
open TreeIO (state width)
open BitReachedDescentCharge (perLaunchBudget)
open BitYBackend (Rate)
open Source (outTree)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open Filter
set_option maxRecDepth 35000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 90000

def Served (P : Draw.Block Pair.Port) (ctx : T) (N W : ℕ)
    (src : ℕ→SmallFactorStreamedTrials.Input (Outcome N Word)) : Prop :=
  ∀ (p : ℕ), p.Prime → p≤N → ∀ {bits t : List Bool} {o},
    src p bits=some (o,t) → ∃ a, bits=a++t ∧ width (outTree o)≤W ∧
      P.Exec (state (.pair ctx (num p)) true) (state (outTree o) false) a (perLaunchBudget N)

def Spec (P : Draw.Block Pair.Port) (k : ℕ) (W : ℕ→ℕ) : Prop :=
  Rate (X:=fun _=>Unit) 0 (fun N _=>W N) ∧
  ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false → BitInput.admissible N →
    16≤FifthIncomingNormalization.M N → ∀ [NeZero N] (l : Load k N) (x : l.D.Probes) (u : List Bool),
      u.length ≤ BitTape.Opening.limit k N → Prepared l x u →
      Served P (packet l x u) N (W N) (BitYSparse.privateTrial l.D l.rh l.grh l.table)

end BitTape.Private.Entry
#print axioms BitTape.Private.Entry.Spec
