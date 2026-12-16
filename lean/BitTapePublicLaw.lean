module

public import BitTapePublicFetch
public import BitTapePublicBound
public import BitTapePublicDispatch

@[expose] public section

/-! Expose one public source with the same program for every input,
field and schedule. Output width is independent of the number of retries. -/
noncomputable section
namespace BitTape.Public
open BitXCode (T num integer residue RL more RN leCode)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitYSource.Rank (Request)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open TreeIO (state width)
open BitAuxiliaryNumberSchedule (Frame Schedule mount)
open BitYPublic (RFrame RSchedule)
open BitYPublic.Mounted (interval interval_ok intervalCost quota_ok quotas quotaCost)
open BitPrivateBudgetedRank (Strip)
open AuxiliaryExecutedFrame (Mode)
open ReachedAuxiliarySource (inPrimeInterval)
open FifthPrintedStoppedSource (rawFromInverse)
open RoutedSourceTransaction (algebraicCap candidateCap)
open Trial.Auxiliary (inside context)
open Private.Source (Dispatched dispatchTree Boundary childRequest)
open Genus (width_num)
open Filter
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 74000
variable {N k W M d q K : ℕ} {S : Schedule} {R : Frame} {m : Mode} {rows : List Frame}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {bits t : List Bool} {ctx : T}

open Probe.Cache (Load packet objectCode cost allowance data)
open BitTape.Opening (limit)
open BitPublicAttempt (mainIndex auxiliaryIndex)
open BitYProbeCount (access)
open BitPublicPivotCursor (draws auxSlot)
open BitYSetup (Installed σ)
open BitTape.Public.Field (payload)
open BitDenseSeededWatchdog (exactForm)

open LateAuxiliarySchedule (charge base)
open BitAuxiliaryNumberSchedule (mount_value)
open BitYPivot (inverse_rate base_report child_report high high_le le_high)
open BitAuxiliaryPaidReport (reportAllowance)
open LateInternalGatePrices (genus)
open BitYPublic.Plan (mountCost mount_rate)
open BitYSparse (auxBits)
open BitYPivot (len)
variable {X : ℕ→Type}

open Private.Source (outTree)
def Priced (P : Draw.Block Pair.Port) (k N W K : ℕ) : Prop :=
  ∀ (f : Field N), f.S=plan k N → f.Bound (bound k N) →
    (∀ m rows, Call coefficient (f.resume m rows) f.code (Field.span (bound k N))) →
    ∀ (p : ℕ), p.size≤bound k N →
    ∀ {bits t : List Bool} {o : Outcome N Word}, f.top p bits=some (o,t) →
      ∃ a, bits=a++t ∧ width (outTree o)≤W ∧
        P.Exec (state (f.root p) true) (state (outTree o) false) a K

def Sources (P : Draw.Block Pair.Port) (k : ℕ) : Prop :=
  ∃ W K : ℕ → ℕ, Rate (X:=fun _=>Unit) 0 (fun N _=>W N) ∧
    Rate (X:=fun _=>Unit) (charge k) (fun N _=>K N) ∧
    ∀ᶠ N : ℕ in atTop, Priced P k N (W N) (K N)

theorem open_rate (late : 15≤k) : Rate (X:=X) 0 (fun N _=>Resident.openCost k N) := by
  have c := Rate.c (X:=X)
  have b := Rate.bits (X:=X)
  have acc := Probe.Cache.access_rate b
  have ph := ((c 6).left (Probe.Cache.allowance_rate late)).add (Probe.Cache.price late)
  have q := ((ph.add ((c 2).left acc)).add ((c 30).left b)).add (c 1300)
  have dep : Rate (X:=X) 0 (fun N _=>(plan k N).tail.length) :=
    (c ((k+1)^2)).mono (Eventually.of_forall fun N _=>(Nat.le_succ _).trans (BitAuxiliaryQuotation.depth k N))
  exact (((((mount_rate k).add q).add ((c 53).left b)).add
    (quota_rate late)).add ((c 40).left dep)).add (c 400)

noncomputable def window (k N W : ℕ) := W + Field.span (bound k N) + Resident.openCost k N + bound k N + 100
theorem window_rate {w : Cost X} (late : 15≤k) (h : Rate 0 w) :
    Rate 0 (fun N x=>window k N (w N x)) := by
  have b := bound_rate (X:=X) late
  exact ((((h.add (span_rate b)).add (open_rate late)).add b).add (.c 100))

theorem entry_room (k N : ℕ) : formTime k N + 10 ≤ Field.span (bound k N) := by
  unfold Field.span bound
  omega

theorem scale_cost {w : Cost X} {a : ℕ → ℕ} (h : Rate 0 w) (sm : Small id a) :
    Rate 0 (fun N x=>a (w N x)) :=
  (((h.add (.c 2)).pow sm.choose)).mono
    (Eventually.of_forall fun N x=>sm.choose_spec (w N x))

theorem fee_rate (p : T) {w : Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x=>TreeIO.fee p (w N x)) :=
  (h.add (.c 2)).pow (TreeIO.each p).choose

theorem susp_rate (p q : T) {w : Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x=>Suspend.price p q (w N x)) :=
  scale_cost (a:=Suspend.price p q) h (Suspend.small p q Small.scale)

end BitTape.Public
#print axioms BitTape.Public.window_rate
#print axioms BitTape.Public.susp_rate
