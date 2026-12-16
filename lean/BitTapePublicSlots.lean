module

public import BitTapePublicWalk
public import BitTapePublicLaw

@[expose] public section

/-! Sweep the available auxiliary slots in numerical order, stopping
on the first nonfailure. The returned pivot already carries its label. -/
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

namespace Sweep
open BitTape.Packing.Queue (Answer replyTree)
open Private.Source (outTree)
open BitYPre (size_apply succ_apply)
open BitXCode (sizeCode succCode predCode)
open BitPublicPivotCursor (scanCursor)
open ReachedAuxiliaryPivot (tag)
variable {i p s j a n : ℕ} {P : Draw.Block Pair.Port} {o : Outcome N Word}
    {z : Answer N s}

open Probe.Cache (Load packet)
open BitPublicPivotCursor (draws auxSlot fields)
open BitTape.Packing.Queue (Paid)
open LateAuxiliarySchedule (charge)
open BitYPivot (len)
variable {X : ℕ→Type}

noncomputable def price (M K s : ℕ) :=
  TreeIO.fee startCode (room M*4)+1+fee M K s
theorem room_rate {w : Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x=>room (w N x)) := ((Rate.c 100).left h).add (.c 500)
theorem price_rate {w y : Cost X} {c : ℝ} (h : Rate 0 w) (g : Rate c y) :
    Rate c (fun N x=>price (w N x) (y N x) N.size) := by
  have L := room_rate h
  have d := (fee_rate startCode (L.left (Rate.c 4))).add (.c 1)
  have p := (susp_rate askCode commit L).widen g.sign
  have v := (p.add g).add ((Rate.c 3).widen g.sign)
  exact (d.widen g.sign).add ((Rate.bits.add (.c 1)).left v)

variable [NeZero N] {l : Load k N} {x : l.D.Probes} {u : List Bool}
    (r : Resident l x u) (all : ∀ i, Resident.Geometry l i)
    (boundAll : ∀ i h,(r.field i h).Bound (bound k N)) (exec : Priced P k N W K)
    (hp : p.size≤len N)
def tries (l : Load k N) (p : ℕ) :=
  fields l.rh l.grh N (plan k N) (draws l.D)
    (fun i=>.row (BitDenseSeededWatchdog.auxForm l.D l.forms i)) (fun i=>(l.table (auxSlot l.D i)).bad) p

include boundAll exec hp in
theorem one (i : Fin (draws l.D).length) (g : Resident.Geometry l i) :
    One P (packet l x u) p (window k N W) K i
      (transform ((r.field i g).top p) (tag i)) := by
  intro bits t v hit
  let f := r.field i g
  have B := boundAll i g
  have key : ∀ m rows, Call coefficient (f.resume m rows) f.code (Field.span (bound k N)) :=
    fun m rows=>(r.ready_call i g m rows).mono (entry_room k N)
  have high : p.size≤bound k N := hp.trans (by unfold bound;omega)
  unfold transform thenRead at hit
  rcases e : (r.field i g).top p bits with _|⟨o,y⟩ <;> rw [e] at hit
  · contradiction
  cases hit
  obtain ⟨a,eq,h,ev⟩ := exec f rfl B key p high e
  refine ⟨o,a,f.root p,rfl,eq,(Field.root_width B high).trans ?_,h.trans ?_,?_,ev⟩
  · unfold window;omega
  · unfold window;omega
  · intro n;exact (ask r i g n p).mono (by unfold window;omega)

omit [NeZero N] in
theorem launch_price (fit : Fit ctx p N.size M) :
    width (.pair ctx (num p))+width (job ctx p 0 N.size)+(38*N.size+50) ≤room M*4 := by
  have a := job_width fit (show 0+N.size ≤ N.size by omega)
  have x := fit.key
  have y := fit.prime
  have z := fit.count
  rw [TreeIO.pair_width];unfold room at *;omega

include r all boundAll exec hp in
theorem sweep (short : width (packet l x u)≤Supply.size k N)
    {o : Answer N (draws l.D).length} (hit : tries l p bits=some (o,t)) :
    ∃ a, bits=a++t ∧ Packing.Queue.Paid (block P) (packet l x u) (room (window k N W))
      (price (window k N W) K N.size) p o a := by
  let M := window k N W
  let s := (draws l.D).length
  have size : s=N.size := List.length_ofFn
  have fit : Fit (packet l x u) p s M := by
    have w := width_num p
    unfold M window
    constructor <;> unfold Field.span bound <;> omega
  let f := fun i : Fin s=>transform ((r.field i (all i)).top p) (tag i)
  have h : scanCursor s f bits=some (o,t) := hit
  have first : ∀ j : Fin s, One P (packet l x u) p M K ⟨0+j.val,by omega⟩ (f j) := by
    intro j
    have e : (⟨0+j.val,by omega⟩ : Fin s)=j := Fin.ext (Nat.zero_add _)
    rw [e]
    intro b t v h;exact one r boundAll exec hp j (all j) h
  obtain ⟨a,eq,sz,ev⟩ := walk fit f 0 (by omega) first h
  have fit' := fit
  rw [size] at fit'
  have call := TreeIO.one (started l x u p)
  have st := call.mono ((Nat.le_add_right _ 2).trans (((TreeIO.each _).choose_spec _ _ _ _).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (launch_price fit') 2) _)))
  change ((step P).again .second).Exec (state (job (packet l x u) p 0 s) true)
    (state (replyTree p o) false) a (fee M K s) at ev
  have turn : ((step P).again .second).Exec (state (job (packet l x u) p 0 N.size) true)
      (state (replyTree p o) false) a (fee M K N.size) := by
    rw [←size];exact ev
  exact ⟨a,eq,fit.prime.trans (by unfold room;omega),sz,st.draw.seq turn⟩

end Sweep
end BitTape.Public
#print axioms BitTape.Public.Sweep.sweep
#print axioms BitTape.Public.Sweep.price_rate
