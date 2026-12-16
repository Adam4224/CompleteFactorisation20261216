module

public import BitTapePublicLevel
public import BitTapeAuxFinish
public import BitAuxiliaryMountedSource

@[expose] public section

/-! A serialized public field is represented by a short key and the
numeric data used by all descendants. A coefficient query recreates
the transient closure from the key. -/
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

open BitAuxiliaryMountedSource (frameNumbers withNumbers internal sourceWith)
open Trial.Auxiliary (trial once Fits public_run)
open BitYSource.Frame (run)

structure Field (N : ℕ) where
  rh : RiemannHypothesis
  grh : CharacterAbel.GRH
  S : Schedule
  Q : ℕ
  r : ℕ
  d : ℕ
  F : FieldIncidences.Form d
  bad : ℤ
  key : T
  code : T
  size : ℕ
  cost : ℕ
  coeff : ∀ j, Call code (num j.val) (integer (F j)) cost
  lim : ∀ j, (F j).natAbs.size ≤ size

namespace Field
variable (f : Field N)

def payload := T.pair f.key (.pair (num N) (.pair (num f.d)
  (.pair (num f.Q) (.pair (num f.r) (integer f.bad)))))
def constants (S : Schedule) (N : ℕ) := T.pair (num S.height) (.pair (num S.base)
  (.pair (num S.first.child) (.pair (num (N.size+1)) (quotas N S.inverse))))
def core := T.pair f.payload (constants f.S N)
def data (rows : List Frame) := T.pair f.core (levels rows)
def resume (m : Mode) (rows : List Frame) := context m (f.data rows)

def root (p : ℕ) := T.pair (.pair .nil (f.data (f.S.first::f.S.tail))) (.pair (num p) .nil)
def child (m : Mode) (rows : List Frame) (q : ℕ) (s : ZMod q) := childRequest (f.resume m rows) q s

def below (rows : List Frame) :=
  withNumbers f.S (internal f.rh f.grh N f.S f.Q f.r f.F f.bad rows)
def top (p : ℕ) := sourceWith f.rh f.grh N f.S f.Q f.r p f.F f.bad
def step (R : Frame) (m : Mode) (rows : List Frame) :=
  transform (frameNumbers f.rh f.grh N f.S R m f.Q f.r f.F f.bad (f.below rows)) Prod.snd

def strip (R : Frame) (m : Mode) : Strip :=
  ⟨m.prime,f.S.height,R.width,f.Q,f.r,(LateAuxiliaryFloorRank.residue f.Q f.r m).val⟩
def job (R : Frame) (m : Mode) (rows : List Frame) : Request N :=
  ⟨f.strip R m,f.d,f.F,f.code,f.size,f.cost,f.coeff,f.lim,
    ⟨m.prime,f.S.base,R.child,f.S.base,N.size+1,false,true,f.bad,f.below rows,.nil⟩⟩

def frame (R : Frame) (m : Mode) (rows : List Frame) : Dispatched N :=
  .frame (f.resume m rows) (f.job R m rows)
    (rawFromInverse f.S.inverse N) (algebraicCap N f.S.inverse) (candidateCap N)

theorem fits (R : Frame) (m : Mode) (rows : List Frame)
    (big : 16≤f.S.height*R.width) : Fits (f.job R m rows) m :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,PhysicalStripRank.stripFits big⟩

theorem step_eq (R : Frame) (m : Mode) (rows : List Frame) :
    f.step R m rows=run (trial (f.job R m rows) m f.rh f.grh)
      (rawFromInverse f.S.inverse N) (algebraicCap N f.S.inverse) (candidateCap N) := by
  rw [trial,public_run]
  rfl

def branch (m : Mode) : List Frame→Input (Outcome N Word)
  | []=>ret .failed
  | R::rs=>f.step R m rs

theorem lower (rows : List Frame) (q : ℕ) (s : ZMod q) :
    f.below rows q s=if inPrimeInterval f.S.base f.S.first.child q then
      f.branch (.internal q s) (lookup q rows) else ret .failed := by
  unfold below withNumbers
  split
  · induction rows with
    | nil => rfl
    | cons R rows ih =>
      rw [internal,lookup]
      by_cases h : q≤R.parent
      · rw [if_pos h,if_pos h]
        by_cases e : q≤R.child
        · rw [if_pos e,if_pos e]
          exact ih
        · rw [if_neg e,if_neg e]
          rfl
      · rw [if_neg h,if_neg h];rfl
  · rfl

theorem upper (p : ℕ) :
    f.top p=if inPrimeInterval f.S.base f.S.first.parent p then
      f.step f.S.first (.source p) f.S.tail else ret .failed := rfl

def issue (m : Mode) : List Frame→Dispatched N
  | []=>.failed
  | R::rs=>f.frame R m rs

def initial (p : ℕ) := if inPrimeInterval f.S.base f.S.first.parent p then
  f.frame f.S.first (.source p) f.S.tail else .failed
def next (rows : List Frame) (q : ℕ) (s : ZMod q) :=
  if inPrimeInterval f.S.base f.S.first.child q then
    f.issue (.internal q s) (lookup q rows) else .failed

end Field
end BitTape.Public
#print axioms BitTape.Public.Field.step_eq
#print axioms BitTape.Public.Field.lower
