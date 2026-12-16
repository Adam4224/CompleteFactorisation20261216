module

public import BitTapePublicTariff
public import BitTapePrivateSourceWork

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

open Private.Source (Work Ticket Price output bill bill_mono boundary_fail)
open Trial.Auxiliary (runner space trial)
open ScreenReport (All)
variable {P J : Draw.Block Pair.Port} {e h : ℕ}

def depth (k : ℕ) := (k+1)^2
def unit (d k N : ℕ) := (N.size+Field.span (bound k N)+2)^Trial.Auxiliary.exponent coefficient d
def loadFee (d k N : ℕ) := Trial.Auxiliary.work (Trial.Auxiliary.exponent coefficient d)
  N (Field.span (bound k N))
def rawCost (d k N : ℕ) := loadFee d k N + unit d k N * genus (plan k N).base
def algCost (d k N : ℕ) := unit d k N * reports k N
def desk (d k N : ℕ) := space (Trial.Auxiliary.exponent coefficient d) N (Field.span (bound k N))
def area (d k N : ℕ) := budget (bound k N) + Private.Source.output N (desk d k N) (depth k) + N.size + 1
def fixed (e d k N : ℕ) := (area d k N+depth k+2)^e
def fare (e d k N : ℕ) : ℕ → ℕ
  | 0 => fixed e d k N
  | h+1 => bill (fixed e d k N) (rawCost d k N) (algCost d k N) (fare e d k N h)
    (raw k N) (alg k N) (candidateCap N) (N.size+1)

theorem fixed_le (e d k N h : ℕ) : fixed e d k N≤ fare e d k N h := by
  cases h with
  | zero => exact le_rfl
  | succ h => rw [fare];exact Nat.le_add_right _ _

theorem area_bound (d k N : ℕ) : Field.span (bound k N) ≤ area d k N := by
  have t := span_budget (bound k N)
  unfold area; omega

theorem enough (d k N : ℕ) : budget (bound k N) ≤ area d k N := by unfold area;omega

theorem unit_rate (late : 15≤ k) (d : ℕ) : Rate (X:=X) 0 (fun N _=>unit d k N) :=
  ((Rate.bits.add (span_rate (bound_rate late))).add (.c 2)).pow _

theorem area_rate (late : 15≤ k) (d : ℕ) : Rate (X:=X) 0 (fun N _=>area d k N) := by
  have b := bound_rate (X:=X) late
  have o : Rate (X:=X) 0 (fun N _=>desk d k N) :=
    ((unit_rate late d).add (span_rate b)).add (.c 200)
  have w := (o.add (.c 10)).left ((Rate.bits.add (Rate.c 4)).pow (depth k))
  exact (((budget_rate b).add w).add Rate.bits).add (.c 1)

theorem load_rate (late : 15≤ k) (d : ℕ) : Rate (X:=X) 0 (fun N _=>loadFee d k N) := by
  have b := span_rate (bound_rate (X:=X) late)
  have w : Rate (X:=X) 0 (fun N _=>desk d k N) :=
    ((unit_rate late d).add b).add (.c 200)
  exact (((fee_rate _ (((Rate.c 2).left b).add (.c 20))).add (susp_rate _ _ w)).add
    (susp_rate _ _ w)).add (.c 5)

theorem fixed_rate (late : 15≤ k) (e d : ℕ) : Rate (X:=X) 0 (fun N _=>fixed e d k N) :=
  (((area_rate late d).add (.c (depth k))).add (.c 2)).pow e

theorem fare_rate (late : 15≤ k) (e d h : ℕ) :
    Rate (X:=X) (charge k) (fun N _=>fare e d k N h) := by
  have r := raw_rate (X:=X) late
  have t := fixed_rate (X:=X) late e d
  have f := t.widen r.sign
  have a : Rate (X:=X) 0 (fun N _=>rawCost d k N) :=
    (load_rate late d).add ((unit_rate late d).left (base_rate late))
  have b : Rate (X:=X) 0 (fun N _=>algCost d k N) :=
    (unit_rate late d).left (reports_rate late)
  induction h with
  | zero => exact f
  | succ h ih =>
    have z := ((Rate.c 2).left t).widen r.sign
    have c := cand_rate.left (((Rate.bits.add (.c 1)).add (.c 1)).left (ih.add z))
    have q := (r.add ((Rate.c 1).widen r.sign)).right t
    exact f.add (((q.add (r.right a)).add ((alg_rate late).right b)).add c)

end BitTape.Public
#print axioms BitTape.Public.fare_rate
#print axioms BitTape.Public.area_rate
