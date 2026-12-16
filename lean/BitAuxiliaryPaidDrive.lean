module

public import BitAuxiliarySourceCursor

@[expose] public section

/-! Astra 6.2. The reached auxiliary counters pay each local trial
and each candidate launch, including the final short read. -/
namespace BitAuxiliaryPaidDrive

open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open FifthRecursiveSourceTransaction (Result)
open AuxiliaryExecutedCounters (Calls charge)
open BitAuxiliarySourceCursor (numericCharge numericCharge_value drive)
open ReachedFloorCounterDraft (zeroCalls)
open SmallFactorStreamedTrials (Input)

set_option maxHeartbeats 8300000
set_option maxRecDepth 22000

abbrev Pay (X : Type) := List Bool→ℕ×Option (X×List Bool)

def ret {X : Type} (z : X) : Pay X := fun w=>(0,some (z,w))

def bind {X Y : Type} (f : Pay X) (g : X→Pay Y) : Pay Y := fun w=>
  let first := f w
  match first.2 with
  | none => (first.1,none)
  | some (x,tail) =>
    let after := g x tail
    (first.1+after.1,after.2)

def map {X Y : Type} (f : Pay X) (g : X→Y) : Pay Y := fun w=>
  let first := f w
  (first.1,first.2.map fun (z,tail)=>(g z,tail))

def cursor {X : Type} (x : Pay X) : Input X := fun w=>(x w).2

theorem map_value {X Y : Type} (f : Pay X) (g : X→Y) :
    cursor (map f g)=SmallFactorStreamedTrials.transform (cursor f) g := by
  funext w
  unfold cursor map SmallFactorStreamedTrials.transform SmallFactorStreamedTrials.thenRead
  dsimp only
  cases (f w).2 with
  | none => rfl
  | some z => cases z; rfl

theorem bind_value {X Y : Type} (f : Pay X) (g : X→Pay Y) :
    cursor (bind f g)=SmallFactorStreamedTrials.thenRead (cursor f) (fun x=>cursor (g x)) := by
  funext w
  unfold cursor bind SmallFactorStreamedTrials.thenRead
  dsimp only
  cases (f w).2 with
  | none => rfl
  | some z => cases z; rfl

def bill {N : ℕ} (tick : ℕ) (once : Pay (Result N Unit)) :
    ℕ→ℕ→ℕ→Pay (Calls×Outcome N Word)
  | 0,_,_ => ret (zeroCalls,.failed)
  | _+1,0,_ => ret (zeroCalls,.failed)
  | _+1,_+1,0 => ret (zeroCalls,.failed)
  | raw+1,alg+1,cand+1 => fun bits=>
    let x := once bits
    match x.2 with
    | none => (x.1+tick,none)
    | some (z,tail) =>
      let c := numericCharge z
      if z.outcome.failedFlag then
        let r := bill tick once raw (alg+1-c.algebraic) (cand+1-c.candidates) tail
        (x.1+tick+r.1,r.2.map fun (y,remaining)=>((c.add y.1,y.2),remaining))
      else (x.1+tick,some ((c,z.outcome),tail))

theorem bill_value {N : ℕ} (tick : ℕ) (once : Pay (Result N Unit)) (raw alg cand : ℕ) :
    cursor (bill tick once raw alg cand)=drive (cursor once) raw alg cand := by
  induction raw generalizing alg cand with
  | zero => rfl
  | succ raw ih =>
    cases alg with
    | zero => rfl
    | succ alg =>
      cases cand with
      | zero => rfl
      | succ cand =>
        funext bits
        simp only [cursor,bill,drive,SmallFactorStreamedTrials.thenRead,SmallFactorStreamedTrials.transform]
        cases got : (once bits).2 with
        | none => rfl
        | some p =>
          obtain ⟨z,tail⟩ := p
          by_cases flag : z.outcome.failedFlag=true
          · simp only [got,if_pos flag]
            have next := congrFun (ih (alg+1-(numericCharge z).algebraic)
              (cand+1-(numericCharge z).candidates)) tail
            change (bill tick once raw (alg+1-(numericCharge z).algebraic)
              (cand+1-(numericCharge z).candidates) tail).2=_ at next
            rw [next]
            unfold SmallFactorStreamedTrials.thenRead
            cases drive (cursor once) raw (alg+1-(numericCharge z).algebraic)
              (cand+1-(numericCharge z).candidates) tail with
            | none => rfl
            | some pair => obtain ⟨⟨c,out⟩,rest⟩ := pair; rfl
          · simp only [got,if_neg flag]
            rfl

def billedCandidate {N : ℕ} : Option (Result N Unit×List Bool)→ℕ
  | none => 1
  | some (z,_) => (numericCharge z).candidates

theorem candidate_at_most {N : ℕ} (x : Option (Result N Unit×List Bool)) :
    billedCandidate x≤1 := by
  classical
  cases x with
  | none => exact Nat.le_refl _
  | some p =>
    obtain ⟨z,t⟩ := p
    simp only [billedCandidate,numericCharge_value,charge]
    cases (decide (∃d,z.attempt.globalDivisor=some d ∧ 1<d ∧ d<N ∧ d∣N) || z.attempt.verified) <;> decide

theorem bill_ceiling {N : ℕ} (tick own kid : ℕ) (once : Pay (Result N Unit))
    (trial : ∀bits,(once bits).1≤own+billedCandidate (once bits).2*kid)
    (raw alg cand : ℕ) (bits : List Bool) :
    (bill tick once raw alg cand bits).1≤raw*(own+tick)+cand*kid := by
  induction raw generalizing alg cand bits with
  | zero => exact Nat.zero_le _
  | succ raw ih =>
    cases alg with
    | zero => exact Nat.zero_le _
    | succ alg =>
      cases cand with
      | zero => exact Nat.zero_le _
      | succ cand =>
        have cap := trial bits
        have one := candidate_at_most (once bits).2
        simp only [bill,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
        cases done : (once bits).2 with
        | none =>
          have pay : (once bits).1≤own+kid := by simpa only [done,billedCandidate,one_mul] using cap
          calc
            (once bits).1+tick ≤ (own+tick)+kid := by omega
            _ ≤ raw*(own+tick)+(own+tick)+(cand*kid+kid) := by
              exact Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _)
        | some p =>
          obtain ⟨z,tail⟩ := p
          let c := (numericCharge z).candidates
          have hc : c≤1 := by simpa only [done,billedCandidate] using one
          have pay : (once bits).1≤own+c*kid := by simpa only [done,billedCandidate] using cap
          by_cases failed : z.outcome.failedFlag=true
          · simp only [if_pos failed]
            have next := ih (alg+1-(numericCharge z).algebraic) (cand+1-c) tail
            have back : (cand+1-c)*kid+c*kid=(cand+1)*kid := by
              rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
            rw [Nat.add_mul,one_mul] at back
            change (once bits).1+tick+
              (bill tick once raw (alg+1-(numericCharge z).algebraic) (cand+1-c) tail).1≤_
            omega
          · simp only [if_neg failed]
            have wanted := Nat.mul_le_mul_right kid (show c≤cand+1 by omega)
            rw [Nat.add_mul,one_mul] at wanted
            change (once bits).1+tick≤raw*(own+tick)+(own+tick)+(cand*kid+kid)
            calc
              (once bits).1+tick ≤ (own+tick)+c*kid := by omega
              _ ≤ raw*(own+tick)+(own+tick)+(cand*kid+kid) := by
                exact Nat.add_le_add (Nat.le_add_left _ _) wanted

end BitAuxiliaryPaidDrive

set_option linter.hashCommand false in
#print axioms BitAuxiliaryPaidDrive.bill_value
set_option linter.hashCommand false in
#print axioms BitAuxiliaryPaidDrive.bill_ceiling
