module

public import BitTapePublicSite
public import BitTapePublicHeader
public import BitYPreCutoff
public import BitYPublicPlanRate
public import BitYSparseFields

@[expose] public section

/-! Regenerate the requested coefficient closure only during a local
tree computation. The stored key is the packet and a numerical slot. -/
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
variable [NeZero N] {l : Load k N} {x : l.D.Probes} {u : List Bool}

structure Resident (l : Load k N) (x : l.D.Probes) (u : List Bool) where
  y : T
  g : T
  built : Installed l.p l.ok.size y (cost k N) (250*(N.size+1)^2)
  obj : Probe.Cache.Object l g
  ready : Call objectCode (packet l x u) (Probe.Cache.context l x y g) (allowance k N (limit k N))

theorem prepared (p : Probe.Cache.Prepared l x u) : Nonempty (Resident l x u) := by
  obtain ⟨y,g,_,ins,obj,ok,_⟩ := p
  exact ⟨⟨y,g,ins,obj,ok⟩⟩

def key (l : Load k N) (x : l.D.Probes) (u : List Bool) (i : Fin (draws l.D).length) :=
  T.pair (packet l x u) (num i.val)

def getForm : T :=
  let r := T.app (.literal objectCode) (.fst .arg)
  .app (.mk (.literal BitYSetup.form) r.snd.fst) (.mk (.snd .arg) (.literal .nil))
def formCode := T.pair getForm .nil
def formTime (k N : ℕ) := allowance k N (limit k N)+cost k N+25

def coefficient : T :=
  let ctx := T.snd .arg
  let core := ctx.fst
  T.pair (.app (.literal formCode) core.fst.fst) .nil

theorem coefficient_call {key v : T} {K : ℕ}
    (h : Call formCode key v K) (m : Mode) (data c : T) (rs : List Frame) :
    Call coefficient (context m (.pair (.pair (.pair key data) c) (levels rs))) v (K+10) := by
  apply Call.body
  exact (h.run Within.literal Within.arg.right.left.left.left).mono (by omega)

def coeffPrice (N : ℕ) := 250*(N.size+1)^2

namespace Resident
variable (r : Resident l x u) (i : Fin (draws l.D).length)

def F := BitDenseSeededWatchdog.auxForm l.D l.forms i
def j := LateOpenedAuxiliaryRows.index l.D.aux i
def Q := ((draws l.D).get i).1
def offset := ((draws l.D).get i).2.1
def bad := (l.table (auxSlot l.D i)).bad

include r in
theorem installed : ∃ v, Call formCode (key l x u i) v (formTime k N) ∧
    ∀ a : Fin (auxiliaryIndex k N+2+1), Call v (num a.val) (integer (F i a)) (coeffPrice N) := by
  obtain ⟨_,v,_,_,_,cf,_,_,cl⟩ := r.built (auxSlot l.D i)
  refine ⟨v,?_,cl⟩
  let e := TreeIO.frame getForm (key l x u i) .nil
  have a : Within .arg e (key l x u i) 2 := Within.arg
  have s := r.ready.run Within.literal a.left
  exact Call.body ((cf.run (Within.mk Within.literal s.right.left) (a.right.mk Within.literal)).mono
    (by unfold formTime;omega))

def form := Classical.choose (r.installed i)
theorem readForm : Call formCode (key l x u i) (r.form i) (formTime k N) :=
  (Classical.choose_spec (r.installed i)).1
theorem coeff (a : Fin (auxiliaryIndex k N+2+1)) :
    Call (r.form i) (num a.val) (integer (F i a)) (coeffPrice N) :=
  (Classical.choose_spec (r.installed i)).2 a

def Geometry (l : Load k N) (i : Fin (draws l.D).length) :=
  2*(auxiliaryIndex k N+2)≤N.size ∧ ∀ a,(F i a).natAbs≤N

omit [NeZero N] in
theorem valid (late : 15≤k) : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (l : Load k N) i, Geometry l i := by
  filter_upwards [BitYSparse.geometry_data late] with N h
  intro nz l i
  obtain ⟨a,b⟩ := h _ _ l.dn l.dm l.D (auxSlot l.D i)
  have eq : F i=(l.D.P (auxSlot l.D i)).form :=
    exactForm l.S l.T l.large l.jp l.env l.pool l.widths l.p l.ok (auxSlot l.D i)
  refine ⟨a,?_⟩
  rw [eq];exact b

def field (ok : Geometry l i) : Field N :=
  ⟨l.rh,l.grh,BitAuxiliaryNumberSchedule.mount k N,Q i,offset i,auxiliaryIndex k N+2,
    F i,bad i,key l x u i,r.form i,N.size,coeffPrice N,r.coeff i,fun a=>Nat.size_le_size (ok.2 a)⟩

theorem ready_call (ok : Geometry l i) (m : Mode) (rows : List Frame) :
    Call coefficient ((r.field i ok).resume m rows) (r.field i ok).code (formTime k N+10) :=
  coefficient_call (r.readForm i) m _ _ _

end Resident
end BitTape.Public
#print axioms BitTape.Public.Resident.ready_call
#print axioms BitTape.Public.Resident.valid
