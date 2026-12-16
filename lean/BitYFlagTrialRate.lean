module

public import BitYFlagTrial
import all BitPublicPivotCursor

@[expose] public section

/-! A single operational obligation per scheduled frame and actual field.
The trial debit and all support conditions are discharged here. -/
namespace BitYFlagTrial
open BitXCode BitYCost BitYPublic
open BitYPublic.Mounted (Child ChildCalls Context once one input TrialRule Ready RMode)
open BitYFlagPublic (Visit)
open BitAuxiliaryNumberSchedule (Schedule Frame mount)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (trial trial_bound)
open BitAuxiliaryQuotation (cover quote)
open BitPublicPivotCursor (draws auxSlot)
open private actualSupport from BitPublicPivotCursor
open BitYPivot (top top_rate levels le_high)
open FifthIncoming (fieldPrimes offsets)
open AuxiliaryExecutedFrame (Mode)
open BitYBackend (Rate Cost)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 26000
noncomputable section
variable {k N K own : ℕ} {run g : T} {X : ℕ→Type}

open BitYFlagPhysical (auxPrice chargeFor)
open LateAuxiliarySchedule (base charge)

def Required (run : T) (v : Visit k N) (F : T) (own : ℕ) :=
  letI := v.nz
  let xs := draws v.D
  let M := auxPrice N v.n v.m
  ∀ t (ht : RSchedule (mount k N) t) (i : Fin xs.length) a j,
    Call F (num i.val) a j → j≤M → ∀ ha : Fields.RField (v.m+2) (v.forms i) a,
    (∀ l : Fin (v.m+2+1), Call a (num l.val) (integer (v.forms i l)) M) →
    Visits run ⟨v.rh,v.grh,0,0,N,mount k N,(xs.get i).1,(xs.get i).2.1,
      v.m+2,v.forms i,(v.a (auxSlot v.D i)).bad,t,a,ht,ha⟩ own

theorem trials (htrial : ∀ ρ, Realizes TrialRule trial run ρ) (v : Visit k N) {F : T}
    (h : Required run v F own) :
    let _ := v.nz
    Go.Trials run k N v.m v.rh v.grh (draws v.D) v.forms F
      (fun i=>(v.a (auxSlot v.D i)).bad) (auxPrice N v.n v.m) (own+top k N 0) := by
  intro inst t ht i a j c le ha p
  have support : ((draws v.D).get i).1∈fieldPrimes (mount k N).height ∧
      ((draws v.D).get i).2.1∈offsets (mount k N).height := by
    rw [BitAuxiliaryNumberSchedule.mount_value (NeZero.pos N)]
    exact actualSupport v.D i
  have e := h t ht i a j c le ha p
  exact complete (k:=k) htrial _ (by rfl) support.1 support.2 e

theorem rate (late : 15≤k) (v : ∀ N,X N→Visit k N) {o : Cost X} (h : Rate 0 o) :
    Rate (base k+charge k) (fun N x=>chargeFor (v N x) (o N x+top k N 0)) :=
  BitYFlagPhysical.rate late v (h.add (top_rate late (Rate.c 0)))

end
end BitYFlagTrial
set_option linter.hashCommand false in
#print axioms BitYFlagTrial.trials
