module

public import BitTapePublicEmit

@[expose] public section

/-! Interval rejection needs no sampling. The selector runs on a
suffix of the finite mounted schedule, with all raw quotas in binary. -/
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
namespace Field
variable (f : Field N)

noncomputable def applyRows (c rows localFlag p slope : T) :=
  T.app (.literal emit) (.mk c (.mk rows (.mk localFlag (.mk p slope))))

noncomputable def dispatchBody : T :=
  let tag := T.fst (.fst .arg)
  let d := T.snd (.fst .arg)
  let c := d.fst
  let rows := d.snd
  let p := T.fst (.snd .arg)
  let s := T.snd (.snd .arg)
  let b := c.snd.snd.fst
  let top := rows.fst.snd.fst
  let hi := c.snd.snd.snd.fst
  let Q := c.fst.snd.snd.snd.fst
  let r := c.fst.snd.snd.snd.snd.fst
  let rest := T.app (.mk (.literal search) p) rows
  T.branch tag
    (.branch (interval b top p) (.literal .nil)
      (applyRows c rows (.literal (.bit false)) p (getSlope Q r p)))
    (.branch (interval b hi p) (.literal .nil)
      (applyRows c rest (.literal (.bit true)) p s))

noncomputable def dispatch := T.pair dispatchBody .nil
noncomputable def rootCost (p : ℕ) := intervalCost f.S.base f.S.first.parent + BitYFlagLaunch.price p f.Q f.r+1300
noncomputable def nextCost (rows : List Frame) (q : ℕ) :=
  intervalCost f.S.base f.S.first.child + comparisons q rows.length+900

theorem root_call (p : ℕ) : Call dispatch (f.root p) (dispatchTree (f.initial p)) (f.rootCost p) := by
  apply Call.body
  have a : Within .arg (TreeIO.frame dispatchBody (f.root p) .nil) (f.root p) 2 := Within.arg
  have d := a.left.right
  have c := d.left
  have y := c.left
  have u := c.right
  have z : Within (.snd (.snd (.fst .arg))) (TreeIO.frame dispatchBody (f.root p) .nil)
      (.pair (level f.S.first) (levels f.S.tail)) 5 := d.right
  have n := a.right.left
  have check := interval_ok u.right.left z.left.right.left n
  unfold initial
  cases h : inPrimeInterval f.S.base f.S.first.parent p <;> rw [h] at check
  · exact (a.left.left.no (check.no Within.literal)).mono (by unfold rootCost;omega)
  · have hp := (ReachedAuxiliarySource.interval_iff f.rh f.grh _ _ _).mp h
    have sl := f.root_slope hp.1.pos y.right.right.right.left y.right.right.right.right.left n
    have res := (f.emit_ok (.source p) (f.S.first::f.S.tail)).run Within.literal
      (c.mk (z.mk (Within.mk Within.literal (n.mk sl))))
    exact (a.left.left.no (check.yes res)).mono (by unfold rootCost;omega)

theorem child_call (m : Mode) (rows : List Frame) (q : ℕ) (s : ZMod q) :
    Call dispatch (f.child m rows q s) (dispatchTree (f.next rows q s)) (f.nextCost rows q) := by
  apply Call.body
  have a : Within .arg (TreeIO.frame dispatchBody (f.child m rows q s) .nil)
      (f.child m rows q s) 2 := Within.arg
  have d := a.left.right
  have c := d.left
  have u := c.right
  have n := a.right.left
  have check := interval_ok u.right.left u.right.right.left n
  unfold next
  cases h : inPrimeInterval f.S.base f.S.first.child q <;> rw [h] at check
  · exact (a.left.left.yes (check.no Within.literal)).mono (by unfold nextCost;omega)
  · have hp := (ReachedAuxiliarySource.interval_iff f.rh f.grh _ _ _).mp h
    have rest := (search_run q rows).run (Within.mk Within.literal n) d.right
    have sl : Within (.snd (.snd .arg)) (TreeIO.frame dispatchBody (f.child m rows q s) .nil)
        (num s.val) 4 := by rw [←BitYPre.residue_pos hp.1.pos];exact a.right.right
    have res := (f.emit_ok (.internal q s) (lookup q rows)).run Within.literal
      (c.mk (rest.mk (Within.mk Within.literal (n.mk sl))))
    exact (a.left.left.yes (check.yes res)).mono (by unfold nextCost;omega)

end Field
end BitTape.Public
#print axioms BitTape.Public.Field.root_call
#print axioms BitTape.Public.Field.child_call
