module

public import BitAuxiliaryPaidDrive

@[expose] public section

/-! Astra 6.2. Only a reached verified auxiliary candidate opens the
positional child work. The stopped numerical point keeps its exact law. -/
namespace BitAuxiliaryPaidPoint

open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open FifthPrintedGateWiring (Report reject)
open FifthRecursiveSourceTransaction (Result)
open FifthRecursiveSourceExecution (sourceCommit)
open BitPrivatePointInput (rawTest acceptTest reportedFactor)
open BitAuxiliaryPaidDrive (Pay ret bind map cursor map_value bind_value billedCandidate)
open BitAuxiliarySourceCursor (numericCharge numericCharge_value)

set_option maxHeartbeats 8500000
set_option maxRecDepth 24000

def extra {X : Type} (fee : ℕ) (next : Pay X) : Pay X := fun w=>
  let out := next w
  (fee+out.1,out.2)

theorem extra_value {X : Type} (fee : ℕ) (next : Pay X) : cursor (extra fee next)=cursor next := rfl

def afterAlg (fee N p Y b : ℕ) (v : ℕ×ℕ) (rat alg : Report)
    (children : Report→Pay (Outcome N (List Word))) : Pay (Result N Unit) :=
  extra fee <| match reportedFactor N alg with
  | some d => ret ⟨⟨some d.val,true,false,false⟩,(),.factor d.val d.property⟩
  | none =>
    if acceptTest Y b alg.factors then
      map (children alg) fun child=>
        let answer := sourceCommit N p v rat alg child
        ⟨⟨none,true,true,!answer.failedFlag⟩,(),answer⟩
    else ret ⟨⟨none,true,false,false⟩,(),.failed⟩

def afterRat (fee N p y Y a b : ℕ) (v : ℕ×ℕ) (rat : Report)
    (algebraic : Pay Report) (children : Report→Pay (Outcome N (List Word))) : Pay (Result N Unit) :=
  extra fee <| match reportedFactor N rat with
  | some d => ret ⟨⟨some d.val,false,false,false⟩,(),.factor d.val d.property⟩
  | none =>
    if acceptTest y a rat.factors then bind algebraic fun alg=>afterAlg fee N p Y b v rat alg children
    else ret ⟨reject,(),.failed⟩

def point (fee N p y Y a b : ℕ) (v : ℕ×ℕ) (rat alg : Pay Report)
    (children : Report→Pay (Outcome N (List Word))) : Pay (Result N Unit) :=
  extra fee <| if rawTest v then bind rat fun report=>afterRat fee N p y Y a b v report alg children
  else ret ⟨reject,(),.failed⟩

theorem afterAlg_value (fee N p Y b : ℕ) (v : ℕ×ℕ) (rat alg : Report)
    (children : Report→Pay (Outcome N (List Word))) :
    cursor (afterAlg fee N p Y b v rat alg children)=
      BitPrivatePointInput.afterAlg N p Y b v rat alg (fun r=>cursor (children r)) := by
  unfold afterAlg BitPrivatePointInput.afterAlg
  cases reportedFactor N alg with
  | some d => rfl
  | none =>
    by_cases h : acceptTest Y b alg.factors=true
    · simp only [if_pos h,extra_value]
      exact map_value _ _
    · simp only [if_neg h]
      rfl

theorem afterRat_value (fee N p y Y a b : ℕ) (v : ℕ×ℕ) (rat : Report)
    (algebraic : Pay Report) (children : Report→Pay (Outcome N (List Word))) :
    cursor (afterRat fee N p y Y a b v rat algebraic children)=
      BitPrivatePointInput.afterRat N p y Y a b v rat (cursor algebraic) (fun r=>cursor (children r)) := by
  unfold afterRat BitPrivatePointInput.afterRat
  cases reportedFactor N rat with
  | some d => rfl
  | none =>
    by_cases h : acceptTest y a rat.factors=true
    · simp only [if_pos h]
      change cursor (bind algebraic (fun alg=>afterAlg fee N p Y b v rat alg children))=_
      rw [bind_value]
      simp only [afterAlg_value]
    · simp only [if_neg h]
      rfl

theorem point_value (fee N p y Y a b : ℕ) (v : ℕ×ℕ) (rat alg : Pay Report)
    (children : Report→Pay (Outcome N (List Word))) :
    cursor (point fee N p y Y a b v rat alg children)=
      BitPrivatePointInput.run N p y Y a b v (cursor rat) (cursor alg) (fun r=>cursor (children r)) := by
  unfold point BitPrivatePointInput.run
  by_cases h : rawTest v=true
  · simp only [if_pos h]
    change cursor (bind rat (fun r=>afterRat fee N p y Y a b v r alg children))=_
    rw [bind_value]
    simp only [afterRat_value]
  · simp only [if_neg h]
    rfl

theorem afterAlg_paid (fee N p Y b K : ℕ) (v : ℕ×ℕ) (rat alg : Report)
    (children : Report→Pay (Outcome N (List Word))) (input : List Bool)
    (childCap : ∀r bits,(children r bits).1≤K) :
    let ran := afterAlg fee N p Y b v rat alg children input
    ran.1≤fee+billedCandidate ran.2*K := by
  unfold afterAlg
  cases reportedFactor N alg with
  | some d => exact Nat.le_add_right _ _
  | none =>
    by_cases h : acceptTest Y b alg.factors=true
    · simp only [if_pos h]
      have c := childCap alg input
      change fee+(children alg input).1≤fee+billedCandidate
        ((children alg input).2.map fun (child,tail)=>
          (⟨⟨none,true,true,!(sourceCommit N p v rat alg child).failedFlag⟩,(),
            sourceCommit N p v rat alg child⟩,tail))*K
      cases (children alg input).2 with
      | none =>
        change fee+(children alg input).1≤fee+1*K
        simpa only [one_mul] using Nat.add_le_add_left c fee
      | some found =>
        obtain ⟨_,_⟩ := found
        change fee+(children alg input).1≤fee+1*K
        simpa only [one_mul] using Nat.add_le_add_left c fee
    · simp only [if_neg h]
      exact Nat.le_add_right _ _

theorem afterRat_paid (fee N p y Y a b R K : ℕ) (v : ℕ×ℕ) (rat : Report)
    (algebraic : Pay Report) (children : Report→Pay (Outcome N (List Word))) (input : List Bool)
    (reportCap : ∀bits,(algebraic bits).1≤R) (childCap : ∀r bits,(children r bits).1≤K) :
    let ran := afterRat fee N p y Y a b v rat algebraic children input
    ran.1≤2*fee+R+billedCandidate ran.2*K := by
  unfold afterRat
  cases reportedFactor N rat with
  | some d =>
    change fee≤_
    exact (show fee≤2*fee+R by omega).trans (Nat.le_add_right _ _)
  | none =>
    by_cases h : acceptTest y a rat.factors=true
    · simp only [if_pos h,extra,BitAuxiliaryPaidDrive.bind]
      have lead := reportCap input
      cases (algebraic input).2 with
      | none =>
        change fee+(algebraic input).1≤2*fee+R+1*K
        exact (show fee+(algebraic input).1≤2*fee+R by omega).trans (Nat.le_add_right _ _)
      | some pair =>
        obtain ⟨alg,tail⟩ := pair
        let next := afterAlg fee N p Y b v rat alg children tail
        have ran : next.1≤fee+billedCandidate next.2*K := afterAlg_paid fee N p Y b K v rat alg children tail childCap
        change fee+((algebraic input).1+next.1)≤2*fee+R+billedCandidate next.2*K
        omega
    · simp only [if_neg h]
      change fee≤_
      exact (show fee≤2*fee+R by omega).trans (Nat.le_add_right _ _)

theorem point_paid (fee N p y Y a b L R K : ℕ) (v : ℕ×ℕ) (rat alg : Pay Report)
    (children : Report→Pay (Outcome N (List Word))) (input : List Bool)
    (left : ∀bits,(rat bits).1≤L) (right : ∀bits,(alg bits).1≤R)
    (childCap : ∀r bits,(children r bits).1≤K) :
    let ran := point fee N p y Y a b v rat alg children input
    ran.1≤3*fee+L+R+billedCandidate ran.2*K := by
  unfold point
  by_cases h : rawTest v=true
  · simp only [if_pos h,extra,BitAuxiliaryPaidDrive.bind]
    have lead := left input
    cases (rat input).2 with
    | none =>
      change fee+(rat input).1≤3*fee+L+R+1*K
      exact (show fee+(rat input).1≤3*fee+L+R by omega).trans (Nat.le_add_right _ _)
    | some pair =>
      obtain ⟨report,tail⟩ := pair
      let next := afterRat fee N p y Y a b v report alg children tail
      have ran : next.1≤2*fee+R+billedCandidate next.2*K :=
        afterRat_paid fee N p y Y a b R K v report alg children tail right childCap
      change fee+((rat input).1+next.1)≤3*fee+L+R+billedCandidate next.2*K
      omega
  · simp only [if_neg h]
    change fee≤_
    exact (show fee≤3*fee+L+R by omega).trans (Nat.le_add_right _ _)

end BitAuxiliaryPaidPoint

set_option linter.hashCommand false in
#print axioms BitAuxiliaryPaidPoint.point_value
set_option linter.hashCommand false in
#print axioms BitAuxiliaryPaidPoint.point_paid
