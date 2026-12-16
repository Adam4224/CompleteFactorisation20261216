module

public import BitTapePublicArrival
public import BitYFlagLaunchRate

@[expose] public section

/-! A common rate-zero bound for public dispatch. Charge prime tests
by bit length, even at the first interval. -/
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

open BitYPublic.Mounted (primeCost)
open BitYFlagLaunch (scaled)

def budget (W : ℕ) := Field.span W + 76*W + primeCost W +
  (3*W+2)^scaled.choose + W*(76*W+150)+2000

theorem budget_rate {w : Cost X} (h : Rate 0 w) : Rate 0 (fun N x=>budget (w N x)) := by
  let c := Rate.c (X:=X)
  have p : Rate 0 (fun N x=>primeCost (w N x)) := (c _).left ((h.add (c 1)).pow 8)
  exact (((((span_rate h).add ((c 76).left h)).add p).add
    ((((c 3).left h).add (c 2)).pow scaled.choose)).add
    (h.left (((c 76).left h).add (c 150)))).add (c 2000)

theorem interval_bound {a b : ℕ} (lo : a.size≤W) (hi : b.size≤W) :
    intervalCost a b ≤ 76*W+primeCost W+80 := by
  have p : primeCost b.size≤primeCost W := by unfold primeCost;gcongr
  unfold intervalCost
  omega

theorem slope_bound {p a b : ℕ} (hp : p.size≤W) (ha : a.size≤W) (hb : b.size≤W) :
    BitYFlagLaunch.price p a b ≤ (3*W+2)^scaled.choose := by
  let s : Strip := ⟨p,0,0,a,b,0⟩
  have f : BitYPublic.Floor.Strip.size s ≤ 3*W := by
    simp only [s,BitYPublic.Floor.Strip.size,Nat.size_zero]
    omega
  have e : BitYFlagLaunch.price p a b ≤ BitYFlagLaunch.allowance s := by
    simp only [BitYFlagLaunch.allowance,s];omega
  exact e.trans ((scaled.choose_spec s).trans (Nat.pow_le_pow_left (Nat.add_le_add_right f _) _))

namespace Field
variable {f : Field N} (g : f.Bound W)
include g

theorem root_bound {p : ℕ} (hp : p.size≤W) : f.rootCost p ≤ budget W := by
  have t := interval_bound g.base (g.levels _ List.mem_cons_self).2.1
  have s := slope_bound hp g.Q g.r
  unfold rootCost budget
  omega

theorem next_bound (hq : q.size≤W) (hr : f.Later rows) : f.nextCost rows q ≤ budget W := by
  have t := interval_bound g.base (g.levels _ List.mem_cons_self).2.2
  have l := hr.length_le.trans g.depth
  have m : rows.length*(76*q.size+150) ≤ W*(76*W+150) := by gcongr
  unfold nextCost comparisons budget
  omega

end Field
theorem child_bits (s : q.size≤3*N.size+1) : q.size≤bound k N := by unfold bound; omega
theorem span_budget (W : ℕ) : Field.span W ≤ budget W := by unfold budget;omega

end BitTape.Public
#print axioms BitTape.Public.budget_rate
#print axioms BitTape.Public.Field.root_bound
