module

public import BitTapePublicSlots
public import BitTapePublicArrival

@[expose] public section

/-! Reduction of the public block to the single-source machine and
the stream traversal. Only the reached demand and its suffix are used. -/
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

open BitTape.Packing
open BitPublicPivotCursor (fields queue memo)
open ReachedAuxiliaryPivot (Returned)
open BitPublicPivotDebit (needed pivot)
open BitAuxiliaryPaidDrive (cursor)
open BitPublicPaidPivot (queue_value fields_value)
variable {P : Draw.Block Pair.Port}

def Rolls (block : Draw.Block Pair.Port → Draw.Block Queue.Port)
    (price : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {N : ℕ} {P : Draw.Block Pair.Port} {ctx : T} {M K n : ℕ} {bits tail : List Bool}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {S : BitAuxiliaryNumberSchedule.Schedule}
  {xs : List LateAuxiliaryOrderedPivot.Draw}
  {setup : Fin xs.length→Outcome N (FieldIncidences.Form (n+2))}
  {bad : Fin xs.length→ℤ} {ps : List ℕ} {o : Returned N xs.length},
    width ctx≤M → (∀ p∈ps,width (num p)≤M) →
    (∀ p∈ps,∀ w v rest,fields rh grh N S xs setup bad p w=some (v,rest) →
      ∃ a,w=a++rest ∧ Queue.Paid P ctx M K p v a) →
    (queue rh grh N S xs setup bad ps bits=some (o,tail)) →
    ∃ a,bits=a++tail ∧
      (block P).Exec (Queue.initial ctx ps) (Queue.output ctx o) a (price M K ps.length) ∧
      (∀ ws,o=.row ws → ∀ r∈ws,width (pivotTree r) ≤ M)

variable [NeZero N] {l : Load k N} {x : l.D.Probes}

theorem reached (p : (l.stage x bits).Panel) :
    p.piv=queue l.rh l.grh N (plan k N) (draws l.D)
      (fun i=>.row (BitDenseSeededWatchdog.auxForm l.D l.forms i))
      (fun i=>(l.table (auxSlot l.D i)).bad) (asked p) p.middle := by
  let form := BitDenseSeededWatchdog.auxForm l.D l.forms
  let bad := fun i=>(l.table (auxSlot l.D i)).bad
  let atP := BitPublicPaidPivot.fields l.rh l.grh 0 0 N (plan k N) (draws l.D) (memo form) bad
  change cursor (BitPublicPaidPivot.queue 0 atP (asked p)) p.middle=_
  have eq : ∀ a, cursor (atP a)=fields l.rh l.grh N (plan k N) (draws l.D)
      (fun i=>.row (form i)) bad a := by
    intro a
    unfold atP
    rw [BitPublicPivotCursor.memo_value]
    exact fields_value _ _ _ _ _ _ _ _ _ _
  exact congrFun (queue_value _ _ 0 _ _ _ _ _ _ eq _) _

omit [NeZero N] in
theorem transfer (late : 15≤k) (h : Sources P k)
    {block : Draw.Block Pair.Port → Draw.Block Queue.Port} {price : ℕ → ℕ → ℕ → ℕ}
    (exec : Rolls block price) (mono : ∀ M K, Monotone (price M K))
    (rate : ∀ {X : ℕ→Type} {a b : ℝ} {m k n : Cost X},
      Rate 0 m → Rate b k → Rate a n → Rate (a+b) (fun N x=>price (m N x) (k N x) (n N x))) :
    Paid (block (Sweep.block P)) k := by
  obtain ⟨W,K,rw,rk,run⟩ := h
  obtain ⟨y,ry,counts⟩ := lengths late
  let w := fun N=>window k N (W N)
  let M := fun N=>Sweep.room (w N)
  let L := fun N=>Sweep.price (w N) (K N) N.size
  have a := window_rate late rw
  have b := Sweep.room_rate a
  refine ⟨M,fun N=>price (M N) (L N) (y N),b,rate b (Sweep.price_rate a rk) ry,?_⟩
  filter_upwards [run,counts,Resident.valid late,Resident.bounded late,Probe.fields_small late]
    with N r count valid boundAll geo
  intro _ _ _ nz l x u bits short prep p o t hit
  obtain ⟨res⟩ := prepared prep
  have key := Supply.ctx_size l x geo short
  have le : width (packet l x u)≤M N := by
    unfold M Sweep.room w window bound;omega
  obtain ⟨size,lab⟩ := count p
  have numle : ∀ q∈asked p,width (num q)≤M N := by
    intro q h
    have := lab q h
    have := width_num q
    unfold M Sweep.room w window bound;omega
  rw [reached] at hit
  obtain ⟨a,eq,ex,sz⟩ := exec (P:=Sweep.block P) (K:=L N) le numle
    (fun q mem _ _ _ got=>Sweep.sweep res (valid l) (boundAll res short) r (lab q mem) key got) hit
  exact ⟨a,eq,ex.mono (mono _ _ size),sz⟩

end BitTape.Public
#print axioms BitTape.Public.transfer
