module

public import BitTapePublicLaw

@[expose] public section

/-! Obtain a uniform length bound from actual retained histories.
All estimates are charged at the pre-existing demand exponent. -/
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

open IntegerInputScales (H)
open BitPublicPivotDebit (needed)
open BitYBackend (Rate)
open Real (exp exp_pos)
variable {c : ℝ} {w : Cost X}

theorem envelope (h : Rate c w) :
    ∃ b : ℕ → ℕ, Rate (X:=fun _=>Unit) c (fun N _=>b N) ∧
      ∀ᶠ N : ℕ in atTop, ∀ x : X N, w N x ≤ b N := by
  classical
  let bounded (N : ℕ) := ∃ m : ℕ, ∀ x : X N, w N x ≤ m
  let b (N : ℕ) := if hb : bounded N then Nat.find hb else 0
  refine ⟨b,⟨h.sign,fun η pos => ?_⟩,?_⟩
  · filter_upwards [h.bound η pos] with N le
    intro _
    let t := exp ((c+η)*H N)
    have cap : ∀ x : X N, w N x ≤ ⌊t⌋₊ := fun x => Nat.le_floor (le x)
    have ok : bounded N := ⟨_,cap⟩
    simp only [b,dif_pos ok]
    exact (Nat.cast_le.mpr (Nat.find_min' ok cap)).trans (Nat.floor_le (exp_pos _).le)
  · filter_upwards [h.bound 1 one_pos] with N le
    have ok : bounded N := ⟨⌊exp ((c+1)*H N)⌋₊,fun x => Nat.le_floor (le x)⟩
    simp only [b,dif_pos ok]
    exact Nat.find_spec ok

variable [NeZero N] {l : Load k N} {x : l.D.Probes}

def asked (p : (l.stage x bits).Panel) := needed (k:=k) (N:=N) (plan k N) p.log

def visit (p : (l.stage x bits).Panel) : BitYPivot.Request k N where
  nz := inferInstance
  n := mainIndex N
  m := auxiliaryIndex k N
  dn := l.dn
  dm := l.dm
  D := l.D
  out := x
  rh := l.rh
  grh := l.grh
  a := l.table
  known := l.sound
  form := BitDenseSeededWatchdog.auxForm l.D l.forms
  same := BitDenseSeededWatchdog.auxForm_eq l.D l.forms
    (exactForm l.S l.T l.large l.jp l.env l.pool l.widths l.p l.ok)
  log := p.log
  seen := ⟨l.pos,bits,p.start,p.obs,p.kept,p.scalars,p.middle,p.hit,p.slots⟩

theorem demand_size (p : (l.stage x bits).Panel)
    (h : ∀ v∈p.log, BitYSparse.volume v.2≤len N) {q : ℕ} (mem : q∈asked p) :
    q.size≤len N :=
  (BitYSparse.demand_label (k:=k) (N:=N) p.log _ h mem).2

omit [NeZero N] in
theorem lengths (late : 15≤k) :
    ∃ y : ℕ → ℕ, Rate (X:=fun _=>Unit) (base k) (fun N _=>y N) ∧
      ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] {l : Load k N} {x : l.D.Probes} {bits : List Bool}
        (p : (l.stage x bits).Panel), (asked p).length ≤ y N ∧ ∀ q∈asked p, q.size≤len N := by
  obtain ⟨y,rate,cap⟩ := envelope (BitYPivot.Request.request_rate late)
  refine ⟨y,rate,?_⟩
  filter_upwards [cap,BitYPivot.Request.captured late] with N count short
  intro nz l x bits p
  exact ⟨count (visit p),fun _ hp=>demand_size p (short (visit p)).2 hp⟩

end BitTape.Public
#print axioms BitTape.Public.lengths
