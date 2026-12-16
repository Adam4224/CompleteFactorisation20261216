module

public import BitTapePublicFetch
public import BitTapePrivateSourceData
public import BitTapeSuspend

@[expose] public section

/-! A demand keeps the packet, label, number of remaining slots and
current index. It releases an unsuccessful field before the next one. -/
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

noncomputable def job (ctx : T) (p i n : ℕ) :=
  T.pair (.pair ctx (num p)) (.pair (num i) (num n))

noncomputable def startCode :=
  let len := T.app sizeCode (.snd (.snd (.fst (.fst .arg))))
  T.pair (.mk (.mk .arg (.mk (.literal (num 0)) len)) (.literal (.bit true))) .nil

noncomputable def askCode :=
  let n := T.snd (.snd .arg)
  let x := T.fst .arg
  let key := T.mk x.fst (.fst (.snd .arg))
  let data := T.app (.literal (.pair Resident.openBody .nil)) key
  let req := T.mk (.mk (.literal .nil) data) (.mk x.snd (.literal .nil))
  T.pair (.branch n (.literal (.pair .nil (.bit false))) (.mk req (.literal (.bit true)))) .nil

noncomputable def commit :=
  let v := T.fst .arg
  let d := T.snd .arg
  let key := d.fst
  let i := d.snd.fst
  let n := d.snd.snd
  let point := T.mk key.snd (.literal (num 1))
  let row := T.mk (.literal (.tag 1)) (.mk point (.mk i v.snd))
  let reply := T.mk (.branch v.fst.snd row v) (.literal (.bit false))
  let next := T.mk (.mk key (.mk (.app succCode i) (.app predCode n))) (.literal (.bit true))
  let fail := T.pair (.pair (.tag 0) .nil) (.bit false)
  T.pair (.branch n (.literal fail) (.branch v.fst next reply)) .nil

noncomputable def step (P : Draw.Block Pair.Port) := Suspend.step askCode commit P
noncomputable def block (P : Draw.Block Pair.Port) :=
  (TreeIO.body startCode).draw.seq ((step P).again .second)

theorem skip (ctx : T) (p i : ℕ) :
    Call askCode (job ctx p i 0) (.pair .nil (.bit false)) 20 := by
  apply Call.body
  exact (Within.arg.right.right.no Within.literal).mono (by omega)

theorem done (ctx : T) (p i : ℕ) :
    Call commit (.pair .nil (job ctx p i 0)) (.pair (replyTree (N:=N) (s:=s) p .failed) (.bit false)) 20 := by
  apply Call.body
  exact (Within.arg.right.right.right.no Within.literal).mono (by omega)

noncomputable def tock (i n : ℕ) := 15*i.size+15*(n+1).size+100

theorem missed (ctx : T) (p i n : ℕ) :
    Call commit (.pair (outTree (N:=N) .failed) (job ctx p i (n+1)))
      (.pair (job ctx p (i+1) n) (.bit true)) (tock i n) := by
  apply Call.body
  have a : Within .arg (TreeIO.frame commit.left (.pair (outTree (N:=N) .failed)
      (job ctx p i (n+1))) .nil) (.pair (outTree (N:=N) .failed) (job ctx p i (n+1))) 2 := .arg
  have t := a.right.right.right
  have u := succ_apply a.right.right.left
  have v := BitYProbeCount.pred t
  exact (t.positive (Nat.succ_pos n) (a.left.left.no
    ((a.right.left.mk (u.mk v)).mk Within.literal))).mono (by unfold tock;omega)

theorem found (ctx : T) (p n : ℕ) (i : Fin s) (out : Outcome N Word) (h : out≠.failed) :
    Call commit (.pair (outTree out) (job ctx p i.val (n+1)))
      (.pair (replyTree p (tag i out)) (.bit false)) 100 := by
  apply Call.body
  have a : Within .arg (TreeIO.frame commit.left (.pair (outTree out)
      (job ctx p i.val (n+1))) .nil) (.pair (outTree out) (job ctx p i.val (n+1))) 2 := .arg
  cases out with
  | failed => contradiction
  | factor d hd =>
    exact (a.right.right.right.positive (Nat.succ_pos n)
      (a.left.left.yes ((a.left.left.right.yes a.left).mk Within.literal))).mono (by omega)
  | row w =>
    exact (a.right.right.right.positive (Nat.succ_pos n)
      (a.left.left.yes ((a.left.left.right.no (Within.mk Within.literal
        ((a.right.left.right.mk Within.literal).mk (a.right.right.left.mk a.left.right)))).mk
        Within.literal))).mono (by omega)

open Probe.Cache (packet Load)
variable [NeZero N] {l : Load k N} {x : l.D.Probes} {u : List Bool}

theorem started (l : Load k N) (x : l.D.Probes) (u : List Bool) (p : ℕ) :
    Call startCode (.pair (packet l x u) (num p))
      (.pair (job (packet l x u) p 0 N.size) (.bit true)) (38*N.size+50) := by
  apply Call.body
  have a : Within .arg (TreeIO.frame startCode.left (.pair (packet l x u) (num p)) .nil)
      (.pair (packet l x u) (num p)) 2 := .arg
  exact ((a.mk (Within.mk Within.literal (size_apply a.left.left.right.right))).mk
    Within.literal).mono (by omega)

theorem ask (r : Resident l x u) (i : Fin (BitPublicPivotCursor.draws l.D).length)
    (ok : Resident.Geometry l i) (n p : ℕ) :
    Call askCode (job (packet l x u) p i.val (n+1))
      (.pair ((r.field i ok).root p) (.bit true)) (Resident.openCost k N+70) := by
  apply Call.body
  let w := job (packet l x u) p i.val (n+1)
  have a : Within .arg (TreeIO.frame askCode.left w .nil) w 2 := .arg
  have d := (r.open_ok i ok).run Within.literal (a.left.left.mk a.right.left)
  exact (a.right.right.positive (Nat.succ_pos n)
    (((Within.mk Within.literal d).mk (a.left.right.mk Within.literal)).mk Within.literal)).mono (by omega)

end Sweep
end BitTape.Public
#print axioms BitTape.Public.Sweep.missed
#print axioms BitTape.Public.Sweep.ask
