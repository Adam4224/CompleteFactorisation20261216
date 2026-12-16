module

public import BitYPublicQuota

@[expose] public section

/-! The sole row alteration on return from the trial driver is the
reinstatement of a prime in the head atom. -/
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
open Drive (RCalls ROut Out Response)
abbrev RMode : Rel Mode := Mode.rec (motive:=fun _ => T → Prop)
  (fun p => more (variantTag 0) (more (RN p) (fun _ => True)))
  (fun q s => more (variantTag 1) (more (RN q) (more (RZ q s) (fun _ => True))))

def update (m w : T) : T :=
  let prime := T.mk (.fst (.snd m)) (.literal (num 1))
  let atom := T.fst w
  let rat := T.fst (.snd (.snd atom))
  let alg := T.fst (.snd (.snd (.snd atom)))
  let mods := T.branch (.fst m) (.mk (.mk prime rat) (.mk alg (.literal .nil)))
    (.mk rat (.mk (.mk prime alg) (.literal .nil)))
  .branch w (.literal .nil)
    (.mk (.mk (.fst atom) (.mk (.fst (.snd atom)) mods)) (.snd w))

variable {m : Mode}
theorem update_ok {w : Word} (hm : RMode m x) (hw : RWord w y) (h : Within a ρ x i)
    (u : Within b ρ y j) :
    ∃ z, Within (update a b) ρ z (2*i+6*j+45) ∧ RWord (restoreHead m w) z := by
  cases w with
  | nil =>
    change y=.nil at hw
    subst y
    exact ⟨_,(u.no .literal).mono (by omega),rfl⟩
  | cons r w =>
    obtain ⟨s,f,rfl,hr,hf⟩ := hw
    obtain ⟨hp,hq,hl,ha,_⟩ := hr
    have t := h.fst
    have prime := h.snd.fst.mk (Within.literal (y:=num 1))
    have rat := u.left.snd.snd.fst
    have alg := u.left.snd.snd.snd.fst
    cases m with
    | source p =>
      rw [show x.left=.tag 0 from hm.1] at t
      refine ⟨_,(u.yes ((u.left.fst.mk (u.left.snd.fst.mk
        (t.no ((prime.mk rat).mk (alg.mk Within.literal))))).mk u.right)).mono (by omega),
        _,_,rfl,⟨hp,hq,?_,ha,trivial⟩,hf⟩
      exact ⟨_,_,rfl,⟨_,_,rfl,hm.2.1,rfl⟩,hl⟩
    | internal q s =>
      rw [show x.left=.tag 1 from hm.1] at t
      refine ⟨_,(u.yes ((u.left.fst.mk (u.left.snd.fst.mk
        (t.yes (rat.mk ((prime.mk alg).mk Within.literal))))).mk u.right)).mono (by omega),
        _,_,rfl,⟨hp,hq,hl,?_,trivial⟩,hf⟩
      exact ⟨_,_,rfl,⟨_,_,rfl,hm.2.1,rfl⟩,ha⟩

def forget (b : T) := T.branch b (.literal .nil)
  (accept (.snd (.fst (.fst b))) (tail b))

theorem forget_ok {o : Response N} (h : RRead (ROut N) o x) (a' : Within a ρ x i) :
    ∃ z, Within (forget a) ρ z (3*i+9) ∧
      RReply N RWord (o.map (fun (y,t) => (y.2,t))) z := by
  rcases o with _|⟨y,t⟩
  · change x=.nil at h
    subst x
    exact ⟨_,(a'.no .literal).mono (by omega),rfl⟩
  obtain ⟨_,rfl,_,_,rfl,⟨_,_,rfl,_,ho⟩,ht⟩ := h
  exact ⟨_,(a'.yes (accept_run a'.left.left.right (tail_run a'))).mono (by omega),
    _,rfl,_,_,rfl,ho,ht⟩

def after (tick : ℕ) (m : Mode) (z : Bill (Out N)) : OutcomeBill N Word :=
  (tick+(tick+z.1), mapReply (restoreHead m) (z.2.map (fun (y,t) => (y.2,t))))
def close (m t b : T) := T.mk (add t (add t (.fst b)))
  (mapTree (forget (.snd b)) (update m (value (forget (.snd b)))))

theorem close_ok {o : Bill (Out N)} (hm : RMode m x) (ho : RBill (ROut N) o y)
    (h : Within a ρ x i) (t : Within b ρ (num tick) j) (u : Within c ρ y k) :
    ∃ z, Within (close a b c) ρ z
      (2*i+2*j+34*k+30*tick.size+64*o.1.size+64*(tick+o.1).size+300) ∧
      ROutcome N RWord (after tick m o) z := by
  obtain ⟨_,_,rfl,rfl,hz⟩ := ho
  obtain ⟨v,hv,rv⟩ := forget_ok hz u.right
  obtain ⟨w,hw,rw⟩ := map_run (S:=RWord) (j:=2*i+6*(3*(k+1)+9+4)+45)
    (c:=update a (value (forget (.snd c)))) (restoreHead m)
    rv hv (fun _ _ h' e => update_ok hm h' h e)
  have sum := BitYPre.add_apply t (BitYPre.add_apply t u.left)
  exact ⟨_,(sum.mk hw).mono (by omega),_,_,rfl,rfl,rw⟩

end Mounted
end BitYPublic
#print axioms BitYPublic.Mounted.close_ok
