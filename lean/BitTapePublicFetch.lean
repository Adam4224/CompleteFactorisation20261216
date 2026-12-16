module

public import BitTapePublicResident

@[expose] public section

/-! Translate one indexed field into the numeric trials' short input.
Only the first two coordinates of the seed draw are projected. -/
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

namespace Resident
variable (r : Resident l x u) (i : Fin (draws l.D).length)
open BitXCode (sizeCode succCode)
open BitYPre (size_apply succ_apply)
open BitYPublic.Plan (mountCost mount_run)
open BitTape.Public.Field (constants)

noncomputable def packetBody : T :=
  let v := T.app (.literal objectCode) (.fst .arg)
  let e := v.snd.fst
  let tape := T.app v.fst.snd.snd.snd.snd.snd.snd.snd.fst (.snd .arg)
  let degree := T.app succCode (.app succCode e.snd.snd.fst)
  let bad := T.fst (.app (.mk (.literal BitYSetup.metadata) e) (.mk (.snd .arg) (.literal .nil)))
  .mk .arg (.mk e.fst (.mk degree (.mk tape.fst.fst (.mk tape.fst.snd bad))))

noncomputable def packetCode := T.pair packetBody .nil

noncomputable def packetTime (k N : ℕ) :=
  6*allowance k N (limit k N)+cost k N+2*access N.size+30*N.size+1300

theorem extract (ok : Geometry l i) :
    Call packetCode (key l x u i) (r.field i ok).payload (packetTime k N) := by
  let e := TreeIO.frame packetBody (key l x u i) .nil
  have a : Within .arg e (key l x u i) 2 := .arg
  have s := r.ready.run Within.literal a.left
  have y := s.right.left
  have deg := succ_apply (succ_apply y.right.right.left)
  obtain ⟨_,_,z,_,_,_,call,rel,_⟩ := r.built (auxSlot l.D i)
  have b := (call.run (Within.mk Within.literal y) (a.right.mk Within.literal)).fst
  rw [show z.left=integer (bad i) from rel.1] at b
  obtain ⟨t,h,⟨w,v,p,hw,hv⟩,_⟩ := r.obj.2.2.2 (j i)
  have seed := (h.run s.left.snd.snd.snd.snd.snd.snd.snd.fst a.right).fst
  rw [p] at seed
  have fst := seed.left
  have snd := seed.right
  have q : w=num (Q i) := by unfold Q;rw [LateOpenedAuxiliaryRows.draw_at];exact hw
  have o : v=num (offset i) := by unfold offset;rw [LateOpenedAuxiliaryRows.draw_at];exact hv
  rw [q] at fst
  rw [o] at snd
  have lo : auxiliaryIndex k N+2≤N.size := by have := ok.1;omega
  have x₁ : (auxiliaryIndex k N).size≤N.size := Nat.size_le.mpr
    (lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n:=N.size)))
  have x₂ : (auxiliaryIndex k N+1).size≤N.size := Nat.size_le.mpr
    (lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n:=N.size)))
  apply Call.body
  exact (a.mk (y.left.mk (deg.mk (fst.mk (snd.mk b))))).mono (by unfold packetTime;omega)

noncomputable def loadSchedule : T :=
  let s := T.arg
  let n := T.snd (.snd (.fst (.fst (.fst .outer))))
  let left := T.app succCode (.app sizeCode n)
  let quotas := T.app (.lam BitYPublic.Mounted.quotaBody) (.mk n s.snd.snd.fst)
  let first := s.snd.snd.snd.fst
  let tail := s.snd.snd.snd.snd.fst
  let c := T.mk s.fst (.mk s.snd.fst (.mk first.snd.snd.fst (.mk left quotas)))
  let rows := T.mk (trim first) (.app (.literal (.pair trimAll .nil)) tail)
  .mk (.mk (.app (.literal packetCode) (.fst .outer)) c) rows

noncomputable def openBody : T :=
  let h := T.fst (.fst .arg)
  .app (.lam loadSchedule) (.app (.app (BitYPublic.Plan.code BitYPublic.Plan.schedule)
    h.snd.fst) h.snd.snd)

noncomputable def openCost (k N : ℕ) :=
  let s := BitAuxiliaryNumberSchedule.mount k N
  mountCost k N + packetTime k N + 53*N.size + quotaCost N s.inverse + 40*s.tail.length + 400

theorem open_ok (ok : Geometry l i) :
    Call (.pair openBody .nil) (key l x u i) ((r.field i ok).data
      ((r.field i ok).S.first::(r.field i ok).S.tail)) (openCost k N) := by
  let e := TreeIO.frame openBody (key l x u i) .nil
  have a : Within .arg e (key l x u i) 2 := .arg
  obtain ⟨y,h,rel⟩ := mount_run a.left.left.right.left a.left.left.right.right
  let s := BitAuxiliaryNumberSchedule.mount k N
  let ρ := TreeIO.frame loadSchedule y e
  have b : Within .arg ρ y 2 := .arg
  have v : Within (.fst .outer) ρ (key l x u i) 4 := Within.outer.left
  have n := v.left.left.right.right
  have rm := succ_apply (size_apply n)
  have hi := b.fst
  have base := b.snd.fst
  have inv := b.snd.snd.fst
  rw [show y.left=num s.height from rel.1] at hi
  rw [show y.right.left=num s.base from rel.2.1] at base
  rw [show y.right.right.left=num s.inverse from rel.2.2.1] at inv
  have first := b.snd.snd.snd.fst
  have tail := b.snd.snd.snd.snd.fst
  have ch := first.snd.snd.fst
  rw [show y.right.right.right.left.right.right.left=num s.first.child from rel.2.2.2.1.2.2.1] at ch
  have cons := hi.mk (base.mk (ch.mk (rm.mk (quota_ok n inv))))
  have rows := (trim_one first rel.2.2.2.1).mk ((trim_all rel.2.2.2.2.1).run Within.literal tail)
  have head := (r.extract i ok).run Within.literal v
  have size : N.size.size≤N.size := Nat.size_le.mpr (Nat.lt_two_pow_self (n:=_))
  apply Call.body
  exact (Within.app .lam h ((head.mk cons).mk rows)).mono (by unfold openCost;dsimp only [s];omega)

end Resident
end BitTape.Public
#print axioms BitTape.Public.Resident.extract
#print axioms BitTape.Public.Resident.open_ok
