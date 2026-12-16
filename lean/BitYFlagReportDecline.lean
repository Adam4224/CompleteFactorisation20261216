module

public import BitYFlagReportGCD
import all BitPublicPivotCursor

@[expose] public section

/-! After a rational report, declining the factor list returns a failed
trial on exactly the same suffix. Only the numerical acceptance test
receipt remains in this branch. -/
namespace BitYFlagLaunch
open BitXCode BitYCost BitYPublic
open BitYPublic.Mounted (Child ChildCalls Context once one input TrialRule Ready RMode)
open BitAuxiliaryNumberSchedule (Schedule Frame mount)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (trial count)
open AuxiliaryExecutedFrame (Mode)
open BitYBackend (Rate Cost)
open BitYPre (mod_mul_body mod_inv_counted residue_pos residue_cast_counted
  residueInvCost residueBasicCost succ_apply)
open BitYSparseCode (idx push)
open BitXCode (index)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 34000
noncomputable section
variable {n p q r i j k : ℕ} {A B P ρ : T}

open BitYFlagTrial (width once_width ReachedVisits)
open FifthIncoming (fieldPrimes offsets)
open BitYFlagPublic (Visit)
open BitYFlagPhysical (auxPrice)
open BitPublicPivotCursor (draws auxSlot)
open private actualSupport from BitPublicPivotCursor
variable {C : Context} {R : Frame} {m : Mode} {child : Child C.N} {u g : T}
  {W K L H N : ℕ}

open BitYPublic.Transaction (RReport Request Bound onReport recover)
open FifthPrintedGateWiring (Report)
open BitPrivatePointInput (acceptTest)
open BitYPre (add_apply)

theorem decline (p : Request) (v : ℕ×ℕ) (ρ : T) (bits tail : List Bool) (a : Report)
    (hit : (p.initial v bits).2=some (a,tail)) {t : T} (r : RReport a t)
    (fail : acceptTest p.y (p.rat v) a.factors = false)
    (test : ∀ {A B D env : T} {i j k : ℕ}, Within A env (num p.y) i →
      Within B env (num (p.rat v)) j → Within D env t.left k →
      Within (.app (.app (.app YPrograms.code.BitPrivatePointInput.acceptTest A) B) D)
        env .nil (i+j+k+L)) :
    Bound onReport (push t onReport (p.context ρ v)) tail (p.remaining v a tail)
      (L+15*p.fee.size+1400) := by
  have h := no_gcd hit
  have e := r.2.1
  rw [h] at e
  change t.right.left=.nil at e
  let env := push t onReport (p.context ρ v)
  have c := within_eval% (T.app onReport (.literal (.bits tail))) at env using
    [empty_lookup,test,add_apply]
  let reject : T := .pair (.pair .nil (.pair .nil (.pair .nil (.pair .nil .nil))))
    (.pair .nil (.pair (.pair (.tag 0) .nil) .nil))
  have c' : Within (.app onReport (.literal (.bits tail))) env
      (.pair (num (p.fee+0)) (.pair (.pair reject (.bits tail)) .nil))
      (L+15*p.fee.size+1400) := c.mono (by
        simp only [Nat.size_zero]
        omega)
  obtain ⟨_,_,_,w,q,l⟩ := recover c'
  have eq : p.remaining v a tail =
      (p.fee+0,some (BitAuxiliaryTrialCursor.failed p.N,tail)) := by
    unfold Request.remaining BitAuxiliaryPaidPoint.afterRat BitPrivatePointInput.reportedFactor
    rw [h]
    simp only [fail,Bool.false_eq_true,ite_false]
    rfl
  rw [eq]
  exact ⟨_,_,_,_,w,q,⟨_,rfl,_,_,rfl,⟨⟨rfl,rfl,rfl,rfl,trivial⟩,rfl,⟨rfl,trivial⟩,trivial⟩,
    bool_bits tail⟩,l⟩

end
end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.decline
