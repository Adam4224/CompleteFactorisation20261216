module

public import BitTapePublicSweep
public import BitTapePublicSpan

@[expose] public section

/-! Each failed field consumes exactly its own initial substring.
There is at most one source launch per visited field. -/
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

noncomputable def room (M : ℕ) := 100*M+500
noncomputable def tick (M K : ℕ) := Suspend.price askCode commit (room M)+K+3
noncomputable def fee (M K s : ℕ) := (s+1)*tick M K

structure Fit (ctx : T) (p s M : ℕ) : Prop where
  key : width ctx ≤ M
  prime : width (num p) ≤ M
  count : s ≤ M

noncomputable def One (P : Draw.Block Pair.Port) (ctx : T) (p M K : ℕ)
    (i : Fin s) (read : Input (Answer N s)) :=
  ∀ {bits t : List Bool} {v}, read bits=some (v,t) →
  ∃ (out : Outcome N Word) (a : List Bool) (req : T), v=tag i out ∧ bits=a++t ∧
    width req ≤ M ∧ width (outTree out) ≤ M ∧
    (∀ n, Call askCode (job ctx p i.val (n+1)) (.pair req (.bit true)) M) ∧
    P.Exec (state req true) (state (outTree out) false) a K

variable (fit : Fit ctx p s M)
include fit in
theorem job_width (h : i+n ≤ s) : width (job ctx p i n) ≤ room M := by
  have a := fit.key
  have b := fit.prime
  have c := fit.count
  have u := width_num i
  have v := width_num n
  have l := Field.size_self i
  have m := Field.size_self n
  simp only [job,TreeIO.pair_width,room]
  omega

include fit in
theorem answer_width {i : Fin s} (h : width (outTree o) ≤ M) :
    width (replyTree p (tag i o)) ≤ room M := by
  have a := fit.prime
  have c := fit.count
  have u := width_num i.val
  have v := Field.size_self i.val
  have g : width (num 1) ≤ 10 := by decide
  cases o <;>
    simp only [tag,replyTree,outTree,Packing.pivotTree,Private.Log.pointTree,BitYPrivate.pairTree,
      TreeIO.pair_width,room,T.tag,TreeIO.nil_width] at * <;> omega

include fit in
theorem walk (f : Fin n → Input (Answer N s)) (base : ℕ) (bound : base+n ≤ s)
    (ok : ∀ j : Fin n, One P ctx p M K ⟨base+j.val,by omega⟩ (f j))
    (hit : scanCursor n f bits=some (z,t)) :
    ∃ a,bits=a++t ∧ width (replyTree p z) ≤ room M ∧
      ((step P).again .second).Exec (state (job ctx p base n) true)
        (state (replyTree p z) false) a (fee M K n) := by
  induction n generalizing base bits with
  | zero =>
    change some (Outcome.failed,bits)=some (z,t) at hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    have v : width (replyTree (N:=N) (s:=s) p .failed)≤room M := by
      rw [show replyTree (N:=N) (s:=s) p .failed = .pair .nil .nil by rfl]
      simp [TreeIO.pair_width,TreeIO.nil_width,room]
    have a := Suspend.inactive P (skip ctx p base) (done (N:=N) (s:=s) ctx p base)
      (job_width fit bound) (by rw [TreeIO.nil_width];unfold room;omega) v
      (by unfold room;omega) (by unfold room;omega)
    exact ⟨[],rfl,v,(Suspend.once a).mono (by simp only [fee,tick,one_mul];omega)⟩
  | succ n ih =>
    rw [scanCursor,thenRead] at hit
    rcases eq : f 0 bits with _|⟨x,u⟩ <;> rw [eq] at hit
    · contradiction
    let i : Fin s := ⟨base,by omega⟩
    obtain ⟨o,a,req,rfl,e,sz,sp,enter,run⟩ := ok 0 eq
    have init := job_width fit bound
    have m : M≤room M := by unfold room;omega
    have ready := enter n
    have po := sp.trans m
    have pr := sz.trans m
    have le : tick M K ≤ fee M K (n+1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    by_cases fail : o=.failed
    · subst o
      let g := fun j : Fin n=>f j.succ
      have h : scanCursor n g u=some (z,t) := hit
      have rest : ∀ j : Fin n, One P ctx p M K ⟨base+1+j.val,by omega⟩ (g j) := by
        intro j
        have si : (⟨base+1+j.val,by omega⟩ : Fin s)=⟨base+j.succ.val,by omega⟩ :=
          Fin.ext (by simp;omega)
        rw [si];intro b t v h;exact ok j.succ h
      obtain ⟨b,eqb,v,next⟩ := ih g (base+1) (by omega) rest h
      have price : tock base n ≤ room M := by
        have := fit.count
        have x := Field.size_self base
        have y := Field.size_self (n+1)
        unfold tock room;omega
      have go := Suspend.active ready run (missed ctx p base n) init pr po
        (job_width fit (show base+1+n ≤ s by omega)) m price
      have st : (step P).Travel .second (state (job ctx p base (n+1)) true)
          (state (job ctx p (base+1) n) true) a (Suspend.price askCode commit (room M)+K+2) :=
        go.travel (by nofun)
      refine ⟨a++b,by rw [e,eqb,List.append_assoc],v,(Draw.Runs.trans st next).mono ?_⟩
      unfold fee;rw [Nat.succ_mul (n+1)];unfold tick;omega
    · have same : some (tag i o,u)=some (z,t) := by cases o <;> first | contradiction | exact hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
      have v := answer_width (i:=i) fit sp
      have go := Suspend.active ready run (found ctx p n i o fail) init pr po v m (by unfold room;omega)
      exact ⟨a,e,v,(Suspend.once go).mono (le_trans (b:=tick M K) (by unfold tick;omega) le)⟩

end Sweep
end BitTape.Public
#print axioms BitTape.Public.Sweep.walk
