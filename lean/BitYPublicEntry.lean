module

public import BitYPublicInternal

@[expose] public section

/-! Top-level source lookup with a short-circuit interval check. -/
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
def entry (run : T) : T :=
  let ctx := T.fst .arg
  let p := get 1 .arg
  let bits := skip 2 .arg
  let S := get 3 ctx
  let R := get 3 S
  let test := interval (get 1 S) (get 1 R) p
  let m := T.mk (.literal (.tag 0)) (.mk p (.literal .nil))
  .branch test (reject (get 1 ctx) bits)
    (launch run ctx R m (.lam (loop run)) (get 4 S) bits)

def entryCost (N tick d W own depth : ℕ) :=
  tick+76*W+primeCost W+launchCost N tick d W own (treeCost N tick d W own depth)+300
def atPrime (C : Context) (p : ℕ) :=
  source C.rh C.grh C.fee C.tick C.N C.S C.Q C.r p C.F C.bad

theorem entry_run (ok : Ready on run C own) (width : Width C.S W)
    (le : C.S.tail.length ≤ depth) (p : ℕ) (bits : List Bool) (ρ : T) :
    Meter on (entry run) (.pair (.pair (packed C) (.pair (num p) (.bits bits))) ρ)
      (atPrime C p bits) (entryCost C.N C.tick C.S.inverse W own depth) := by
  let e := T.pair (.pair (packed C) (.pair (num p) (.bits bits))) ρ
  have a : Within .arg e (.pair (packed C) (.pair (num p) (.bits bits))) 2 := .arg
  have s := a.left.right.right.right.left
  have r := s.snd.snd.snd.fst
  have lo := s.snd.fst
  have hi := r.snd.fst
  rw [show C.t.right.left=num C.S.base from C.sched.2.1] at lo
  rw [show C.t.right.right.right.left.right.left=num C.S.first.parent from
    C.sched.2.2.2.1.2.1] at hi
  have cond := interval_ok lo hi a.right.left
  have u := width.base
  have v := width.parent _ List.mem_cons_self
  have pp : primeCost C.S.first.parent.size ≤ primeCost W := by
    unfold primeCost
    gcongr
  unfold atPrime source
  split
  next yes =>
    rw [yes] at cond
    have rel := (ReachedAuxiliarySource.interval_iff C.rh C.grh _ _ _).mp yes
    have mode : RMode (.source p) (.pair (.tag 0) (.pair (num p) .nil)) := ⟨rfl,rfl,trivial⟩
    have rec' := loop_calls ok width (fun _ h => List.mem_cons_of_mem _ h)
      C.sched.2.2.2.2.1 le e
    have step := launch_run ok width List.mem_cons_self C.sched.2.2.2.1 (m:=.source p)
      rel.1.pos rel.2.2 mode rec' a.left r (Within.literal.mk (a.right.left.mk Within.literal))
      Within.lam s.snd.snd.snd.snd.fst a.right.right
    have eq := frame_eq (C:=C) (R:=C.S.first) (m:=.source p) (child:=guarded C C.S.tail)
    rw [←eq] at step
    refine (step.yes cond).mono ?_
    unfold entryCost intervalCost
    omega
  next no =>
    rw [Bool.eq_false_iff.mpr no] at cond
    refine ((reject_run a.left.right.left a.right.right).no cond).mono ?_
    unfold entryCost intervalCost
    omega

theorem width_exists (S : Schedule) : ∃ W, Width S W := by
  have aux : ∀ xs : List Frame, ∃ w : ℕ, ∀ r ∈ xs, r.parent.size ≤ w ∧ r.child.size ≤ w := by
    intro xs
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons x xs ih =>
      obtain ⟨w,h⟩ := ih
      refine ⟨w+x.parent.size+x.child.size,fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl|h'
      · omega
      · have := h r h'
        omega
  obtain ⟨w,h⟩ := aux (S.first::S.tail)
  exact ⟨S.base.size+w,Nat.le_add_right _ _,fun r h' => (h r h').1.trans
    (Nat.le_add_left _ _),fun r h' => (h r h').2.trans (Nat.le_add_left _ _)⟩

end Mounted
end BitYPublic
#print axioms BitYPublic.Mounted.entry_run
