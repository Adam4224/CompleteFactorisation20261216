module

public import BitTapePublicSite

@[expose] public section

/-! A common emission code for all requests, including a missing row.
The complete list of later rows remains in the continuation. -/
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

noncomputable def seed (m : Mode) (rows : List Frame) :=
  T.pair f.core (.pair (levels rows) (.pair (.bit (inside m)) (.pair (num m.prime)
    (num (LateAuxiliaryFloorRank.residue f.Q f.r m).val))))

noncomputable def emitBody : T :=
  let c := T.fst .arg
  let y := c.fst
  let u := c.snd
  let z := T.fst (.snd .arg)
  let a := T.snd (.snd .arg)
  let p := a.snd.fst
  let slope := a.snd.snd
  let v := z.fst.fst
  let child := z.fst.snd.snd
  let room := u.snd.snd.snd.fst
  let base := u.snd.fst
  let b := y.snd.snd.snd.snd.snd
  let qs := u.snd.snd.snd.snd
  let strip := T.mk p (.mk u.fst (.mk v (.mk y.snd.snd.snd.fst (.mk y.snd.snd.snd.snd.fst slope))))
  let pars := T.mk y.snd.fst (.mk p (.mk base (.mk child (.mk base (.mk room
    (.mk (.literal (.bit false)) (.mk (.literal (.bit true)) (.mk b (.literal .nil)))))))))
  let key := T.mk (.mk a.fst p) (.mk c z.snd)
  let req := T.mk key (.mk strip (.mk y.snd.snd.fst pars))
  .branch z (.literal .nil) (.mk req (.mk qs.fst (.mk qs.snd.fst (.mk qs.snd.snd room))))

noncomputable def emit := T.pair emitBody .nil

theorem emit_ok (m : Mode) (rows : List Frame) :
    Call emit (f.seed m rows) (dispatchTree (f.issue m rows)) 500 := by
  let e := TreeIO.frame emitBody (f.seed m rows) .nil
  have a : Within .arg e (f.seed m rows) 2 := Within.arg
  apply Call.body
  cases rows with
  | nil => exact (a.right.left.no Within.literal).mono (by omega)
  | cons R rs =>
    let c := a.left
    have y := c.left
    have u := c.right
    have z : Within (.fst (.snd .arg)) (TreeIO.frame emitBody (f.seed m (R::rs)) .nil)
        (.pair (level R) (levels rs)) 4 := a.right.left
    have b := a.right.right
    have p := b.right.left
    have room := u.right.right.right.left
    have base := u.right.left
    have bad := y.right.right.right.right.right
    have qs := u.right.right.right.right
    have st := p.mk (u.left.mk (z.left.left.mk (y.right.right.right.left.mk
      (y.right.right.right.right.left.mk b.right.right))))
    have key := (b.left.mk p).mk (c.mk z.right)
    have pars := y.right.left.mk (p.mk (base.mk (z.left.right.right.mk (base.mk (room.mk
      (Within.mk (Within.literal (y:=.bit false)) (Within.mk (Within.literal (y:=.bit true))
        (bad.mk (Within.literal (y:=.nil))))))))))
    have req := key.mk (st.mk (y.right.right.left.mk pars))
    exact (z.yes (req.mk (qs.left.mk (qs.right.left.mk (qs.right.right.mk room))))).mono (by omega)

noncomputable def sourceMode (p : ℕ) := T.pair (.tag 0) (.pair (num p) .nil)
noncomputable def getSlope (Q r p : T) :=
  T.app (.app (.app YPrograms.code.LateAuxiliaryFloorRank.residue Q) r)
    (.mk (.literal (.tag 0)) (.mk p (.literal .nil)))

theorem root_slope {x y z ρ : T} {p i j k : ℕ} (hp : 0<p)
    (a : Within x ρ (num f.Q) i) (b : Within y ρ (num f.r) j) (c : Within z ρ (num p) k) :
    Within (getSlope x y z) ρ (num (LateAuxiliaryFloorRank.residue f.Q f.r (.source p)).val)
      (i+j+k+BitYFlagLaunch.price p f.Q f.r+504) := by
  have mo : BitYPublic.Mounted.RMode (.source p) (sourceMode p) := ⟨rfl,rfl,trivial⟩
  have val := BitYFlagLaunch.slope mo hp a b
    (Within.mk Within.literal (c.mk Within.literal))
  rw [BitYPre.residue_pos (show 0<(Mode.source p).prime from hp)] at val
  exact val.mono (by change _+BitYFlagLaunch.price p f.Q f.r+500 ≤ _;omega)

end Field
end BitTape.Public
#print axioms BitTape.Public.Field.emit_ok
#print axioms BitTape.Public.Field.root_slope
