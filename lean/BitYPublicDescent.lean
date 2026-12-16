module

public import BitYPublicChildSlope
public import BitYPublicChildrenCall

@[expose] public section

/-! Calling the installed descent body from a successful algebraic
gate. No child result is recomputed, and the debit-width term uses
the reached numeric charge of the descent itself. -/
noncomputable section
namespace BitYPublic.Children
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (push idx)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open BitYSetup.Field (OutcomeR)
open BitAuxiliaryPaidDrive (Pay ret)
open BitAuxiliaryPaidReport (children)
open BitYDelayed (smaller delay)
open BitYFlagLaunch (first second)
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 4600000
variable {a b c d e f g x y z t u ρ η : T} {i j k n m q N K L : ℕ} {bits rest : List Bool}

open Transaction (Request RReport)
open FifthPrintedGateWiring (Report)
open Floor.Rank (encode)
open BitPrivateChildrenInput (childList)

theorem descend_run (p : Request) (v : ℕ × ℕ) (e : T) {s : Report} {y : T}
    (hs : RReport s y) (good : BitYSparse.GoodReport (3*p.N.size+1) s)
    {K : ℕ} (child : Mounted.ChildCalls True p.child p.g K)
    {L : ℕ} (prep : Ready p v s y L) (bits : List Bool) :
    let work := BitAuxiliaryPaidReport.descend p.y (p.N.size+1) p.bad p.child v s
    ∃ g i j z, Call (p.lazyChild v e) y g i ∧
      Call g (.bits bits) (.pair (num (work bits).1) z) j ∧
      RRead (OutcomeR p.N (RL RWord)) (work bits).2 z ∧
      i+j ≤ price p.N (work bits).1.size L + (p.N.size+1)*K := by
  let u := scope p v y e
  have a : Within (.app (.lam (.fst (index 0))) (index 0)) u y.left 7 :=
    Within.app .lam (idx 0 y (env:=u) rfl) Within.arg.fst
  obtain ⟨z,hz,rz⟩ := prep.2 (idx 5 _ (env:=u) rfl) (idx 3 _ (env:=u) rfl) a
  have callback : Within (.lam partialCall) u (.pair partialCall u) 1 := .lam
  obtain ⟨g,i,j,y,hg,hj,r,le⟩ := counted (call:=fun q=>p.child q (FifthSourceIncidence.pointSlope q v))
    (visit p v e good child prep) rz (idx 6 _ (env:=u) rfl) callback
    (idx 4 (num (p.N.size+1)) (env:=u) rfl) hz bits
  refine ⟨g,i,j,y,Call.body hg,hj,r,?_⟩
  unfold price
  unfold clock at le
  unfold BitAuxiliaryPaidReport.descend
  omega

end BitYPublic.Children
#print axioms BitYPublic.Children.descend_run
