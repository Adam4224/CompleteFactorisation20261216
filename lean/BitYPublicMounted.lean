module

public import BitYPublicEntry

@[expose] public section

/-! Replacement of the full source by the charged stack program.
Its only external code argument is the mounted single-trial procedure. -/
noncomputable section
namespace BitYPublic
open BitXCode BitYCost
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open BitAuxiliaryPaidDrive (Pay)
open SmallFactorStreamedTrials (Input)
open BitAuxiliaryNumberSchedule (Schedule Frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open BitYSetup.Field (OutcomeR)
open BitYPre (indexed add_apply)
open BitYProbeCount (frame lambdas input_eq)
open BitXCode (index)
open BitPublicPaidPivot (queue scan)
open PrivateFactorSearchLoop (consReturned)

namespace Mounted
open BitYPublic.Fields (RField)
open BitAuxiliaryPaidMounted (source next internal)
open BitAuxiliaryPaidTrial (trial)
open AuxiliaryExecutedFrame (Mode restore restoreHead)
open FifthPrintedStoppedSource (rawFromInverse)
open RoutedSourceTransaction (algebraicCap candidateCap)
open ReachedAuxiliarySource (inPrimeInterval)
open BitYArithmetic (primeCode primePrice prime_counted primePrice_bound)
open BitYPre (le_apply lt_apply)
variable {N tick fee Q r n p q i j k : ℕ} {a b c x y z ρ : T}
open FifthRecursiveSourceTransaction (Result)
open BitAuxiliaryPaidDrive (bill)
open Drive (RResult)
open Fields (SourceRule SourceCost)
variable {C : Context} {R : Frame} {m : Mode} {t u g run : T} {K own : ℕ} {on : Prop}
  {child : Child C.N}
variable {W depth : ℕ} {bits : List Bool} {rows : List Frame}

def body (run : T) : T :=
  .app (.lam (entry run))
    (.mk (.mk (index 10) ((.mk (index 9) ((.mk (index 8) ((.mk (index 7) ((.mk (index 6) ((.mk (index 5) ((.mk (index 3) ((.mk (index 2) ((.mk (index 1) (.literal .nil)))))))))))))))))) (.mk (index 4) .arg))

def code (run : T) := lambdas 13 (body run)

def origin (run : T) (C : Context) (p : ℕ) (bits : List Bool) (ρ : T) :=
  (frame (.bits bits) (lambdas 0 (body run))
    (frame (integer C.bad) (lambdas 1 (body run))
    (frame C.v (lambdas 2 (body run))
    (frame (num C.n) (lambdas 3 (body run))
    (frame (num p) (lambdas 4 (body run))
    (frame (num C.r) (lambdas 5 (body run))
    (frame (num C.Q) (lambdas 6 (body run))
    (frame C.t (lambdas 7 (body run))
    (frame (num C.N) (lambdas 8 (body run))
    (frame (num C.tick) (lambdas 9 (body run))
    (frame (num C.fee) (lambdas 10 (body run))
    (frame .nil (lambdas 11 (body run))
    (frame .nil (lambdas 12 (body run))
    ρ)))))))))))))

def sourceCost (N tick d W own depth : ℕ) :=
  entryCost N tick d W own depth + 240

theorem body_run (ok : Ready on run C own) (width : Width C.S W)
    (le : C.S.tail.length ≤ depth) (p : ℕ) (bits : List Bool) (ρ : T) :
    Meter on (body run) (origin run C p bits ρ) (atPrime C p bits)
      (entryCost C.N C.tick C.S.inverse W own depth + 200) := by
  let e := origin run C p bits ρ
  have ctx : Within (.mk (index 10) ((.mk (index 9) ((.mk (index 8) ((.mk (index 7) ((.mk (index 6) ((.mk (index 5) ((.mk (index 3) ((.mk (index 2) ((.mk (index 1) (.literal .nil)))))))))))))))))) e (packed C) _ :=
    ((indexed 10 rfl).mk ((indexed 9 rfl).mk ((indexed 8 rfl).mk ((indexed 7 rfl).mk ((indexed 6 rfl).mk ((indexed 5 rfl).mk ((indexed 3 rfl).mk ((indexed 2 rfl).mk ((indexed 1 rfl).mk Within.literal)))))))))
  obtain ⟨_,_,ev,r,d⟩ := entry_run ok width le p bits (.pair (entry run) e)
  refine ⟨_,_,Within.app .lam (ctx.mk ((indexed 4 rfl).mk Within.arg)) ev,r,fun o => ?_⟩
  have := d o
  omega

theorem counted (ok : Ready True run C own) (width : Width C.S W)
    (le : C.S.tail.length ≤ depth) (p : ℕ) :
    SourceCost True (code run) C.rh C.grh C.fee C.tick C.N C.S C.t C.Q C.r p C.F C.v C.bad
      (sourceCost C.N C.tick C.S.inverse W own depth)
      (sourceCost C.N C.tick C.S.inverse W own depth) := by
  intro bits ρ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  obtain ⟨z,j,ev,r,h⟩ := body_run ok width le p bits ρ
  refine ⟨_,_,(Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app .lam h0 .lam) h1 .lam) h2 .lam) h3 .lam) h4 .lam) h5 .lam) h6 .lam) h7 .lam) h8 .lam) h9 .lam) h10 .lam) h11 .lam) h12 ev),r,fun _ => ?_⟩
  have bd := h trivial
  unfold atPrime at bd
  unfold sourceCost
  omega

theorem realizes (ht : ∀ ρ, Realizes TrialRule trial run ρ)
    (ρ : T) : Realizes SourceRule source (code run) ρ := by
  apply Realizes.lam
  rintro rh _ rfl
  apply Realizes.lam
  rintro grh _ rfl
  apply Realizes.lam
  rintro fee _ rfl
  apply Realizes.lam
  rintro tick _ rfl
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  intro S t hs
  apply Realizes.lam
  rintro Q _ rfl
  apply Realizes.lam
  rintro r _ rfl
  apply Realizes.lam
  rintro p _ rfl
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  intro F v hf
  apply Realizes.lam
  rintro bad _ rfl
  apply Realizes.lam
  intro bits w hw
  obtain rfl := input_eq hw
  let C : Context := ⟨rh,grh,fee,tick,N,S,Q,r,n,F,bad,t,v,hs,hf⟩
  obtain ⟨W,width⟩ := width_exists S
  obtain ⟨_,_,ev,rv,_⟩ := body_run (ready_correct ht C) width le_rfl p bits ρ
  exact ⟨_,ev.value,rv⟩

end Mounted
end BitYPublic
#print axioms BitYPublic.Mounted.realizes
#print axioms BitYPublic.Mounted.counted
