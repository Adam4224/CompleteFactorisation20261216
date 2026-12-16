module

public import AuxiliaryExecutedCounters
public import AuxiliaryExecutedSchedule

@[expose] public section

/-! Astra 6.2. Deterministic total work for the literal auxiliary
recursion, including rejected fields and every explored failed branch. -/
noncomputable section
namespace AuxiliaryExecutionWork
open Finset
open AuxiliaryExecutedFrame AuxiliaryExecutedTree AuxiliaryExecutedCounters
open AuxiliaryPrintedProfile hiding charge
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome ordered Tape)
open FifthRecursiveSourceTransaction (Result)
open FifthOwnRawSearch (ranks)
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
universe u

/-- Count the work of exactly the reached children, stopping on a
failed child or a proper divisor of the global input. -/
def reachedWork {N : ℕ} {C : Type u} (go : ℕ→C→Outcome N Word) (work : ℕ→C→ℕ) :
    (m : ℕ)→List ℕ→Tape C m→ℕ
  | _,[],_ => 0
  | 0,_::_,_ => 0
  | m+1,q::qs,(c,cs) => work q c+match go q c with
    | .row _ => reachedWork go work m qs cs
    | .failed | .factor _ _ => 0

theorem reachedWorkBound {N : ℕ} {C : Type u} (go : ℕ→C→Outcome N Word) (work : ℕ→C→ℕ)
    (bound : ℕ) (limited : ∀q c,work q c≤bound) :
    ∀m qs (bits : Tape C m),reachedWork go work m qs bits≤m*bound := by
  intro m
  induction m with
  | zero => intro qs bits; cases qs <;> simp [reachedWork]
  | succ m ih =>
    intro qs bits
    cases qs with
    | nil => exact Nat.zero_le _
    | cons q qs =>
      rcases bits with ⟨head,tail⟩
      have first := limited q head
      have later := ih qs tail
      cases ret : go q head <;> simp only [reachedWork,ret,Nat.add_zero,Nat.succ_mul]
      · exact first.trans (Nat.le_add_left _ _)
      · simpa only [Nat.add_comm (work q head)] using Nat.add_le_add later first
      · exact first.trans (Nat.le_add_left _ _)

/-- The additional work charged to a trial, on precisely the same
validated child-report and bit coordinates as the executed continuation. -/
def trialWork {n : ℕ} {C : Type} (N : ℕ) (R : Row) (m : Mode) (Q r : ℕ)
    (D : Finset (ℕ×ℕ)) (F : FieldIncidences.Form n) (bad : ℤ)
    (go : (q : ℕ)→ZMod q→C→Outcome N Word) (work : (q : ℕ)→ZMod q→C→ℕ)
    (h : Unit) (bits : RoutedSourceTransaction.RankBlock D
      (AuxiliaryExecutedGatePrice.Coins N (baseCap N)) (AuxiliaryExecutedGatePrice.Coins N (childCap R N))
      (Tape C (N.size+1))) : ℕ :=
  let S := code N R m Q r D F bad go
  if (RoutedSourceTransaction.trial S h bits).attempt.verified then
    (ranks D bits.1).elim 0 fun v=>
      let alg := S.algebraic h v bits.2.1 bits.2.2.1
      reachedWork (fun q c=>(dispatchChild go v () q c).2)
        (fun q c=>work q (FifthSourceIncidence.pointSlope q v) c)
        (N.size+1) (ordered (baseCap N) bad alg.factors) bits.2.2.2
  else 0

theorem trialWorkBound {n : ℕ} {C : Type} (N : ℕ) (R : Row) (m : Mode) (Q r : ℕ)
    (D : Finset (ℕ×ℕ)) (F : FieldIncidences.Form n) (bad : ℤ)
    (go : (q : ℕ)→ZMod q→C→Outcome N Word) (work : (q : ℕ)→ZMod q→C→ℕ)
    (bound : ℕ) (limited : ∀q s c,work q s c≤bound)
    (h : Unit) (bits : RoutedSourceTransaction.RankBlock D
      (AuxiliaryExecutedGatePrice.Coins N (baseCap N)) (AuxiliaryExecutedGatePrice.Coins N (childCap R N))
      (Tape C (N.size+1))) :
    trialWork N R m Q r D F bad go work h bits≤(N.size+1)*bound*
      (charge (RoutedSourceTransaction.trial (code N R m Q r D F bad go) h bits)).candidates := by
  let S := code N R m Q r D F bad go
  let o := RoutedSourceTransaction.trial S h bits
  change trialWork N R m Q r D F bad go work h bits≤(N.size+1)*bound*(charge o).candidates
  by_cases yes : o.attempt.verified=true
  · have chargeOne : (charge o).candidates=1 := by
      simp only [charge,yes,Bool.or_true]
      rfl
    rw [chargeOne,Nat.mul_one]
    unfold trialWork
    simp only [show RoutedSourceTransaction.trial (code N R m Q r D F bad go) h bits=o from rfl,
      yes,if_true]
    cases ranks D bits.1 with
    | none => exact Nat.zero_le _
    | some v =>
      apply reachedWorkBound
      intro q c
      exact limited q _ c
  · have zero : trialWork N R m Q r D F bad go work h bits=0 := by
      unfold trialWork
      simp only [show RoutedSourceTransaction.trial (code N R m Q r D F bad go) h bits=o from rfl,
        if_neg yes]
    rw [zero]
    exact Nat.zero_le _

/-- Add a local continuation charge on exactly the tape prefix accepted
by the original three-counter control flow. -/
def sumReached {N : ℕ} {H U : Type u} (step : H→U→Result N H) (work : H→U→ℕ) :
    List U→ℕ→ℕ→H→ℕ
  | [],_,_,_ | _::_,0,_,_ | _::_,_+1,0,_ => 0
  | u::us,a+1,c+1,h =>
    let o := step h u
    let paid := charge o
    work h u+if o.outcome.failedFlag then
      sumReached step work us (a+1-paid.algebraic) (c+1-paid.candidates) o.next
    else 0

theorem sumReachedBound {N : ℕ} {H U : Type u} (step : H→U→Result N H) (work : H→U→ℕ)
    (bound : ℕ) (limited : ∀h u,work h u≤bound*(charge (step h u)).candidates) :
    ∀us a c h,sumReached step work us a c h≤bound*(counted step us a c h).1.candidates := by
  intro us
  induction us with
  | nil => intro _ _ _; simp only [sumReached,counted,Nat.mul_zero,Nat.le_refl]
  | cons u us ih =>
    intro a c h
    cases a with
    | zero => simp only [sumReached,counted,Nat.mul_zero,Nat.le_refl]
    | succ a =>
      cases c with
      | zero => simp only [sumReached,counted,Nat.mul_zero,Nat.le_refl]
      | succ c =>
        cases eq : (step h u).outcome.failedFlag
        · simpa only [sumReached,counted,eq,Bool.false_eq_true,if_false,Nat.add_zero] using limited h u
        · simp only [sumReached,counted,eq,if_true,Calls.add,Nat.mul_add]
          exact Nat.add_le_add (limited h u) (ih _ _ _)

def frameWork {n : ℕ} {C : Type} (g : Calls→ℕ) (N : ℕ) (R : Row) (m : Mode) (Q r : ℕ)
    (D : Finset (ℕ×ℕ)) (F : FieldIncidences.Form n) (bad : ℤ)
    (go : (q : ℕ)→ZMod q→C→Outcome N Word) (work : (q : ℕ)→ZMod q→C→ℕ)
    (bits : FrameTape N R D C) : ℕ :=
  let inverse := AuxiliaryStoppedQuota.inverse N
  let blocks := MainInternalFreshTape.toList (FifthPrintedStoppedSource.rawFromInverse (tapeInverse N) N) bits
  let step := RoutedSourceTransaction.trial (code N R m Q r D F bad go)
  g (metered N R m Q r D F bad go bits).1+
    sumReached step (trialWork N R m Q r D F bad go work) blocks
      (RoutedSourceTransaction.algebraicCap N inverse) (RoutedSourceTransaction.candidateCap N) ()

def branches (N : ℕ) : ℕ := (N.size+1)*RoutedSourceTransaction.candidateCap N

structure LocalBudget (N one : ℕ) (g : Calls→ℕ) : Prop where
  price : ∀used : Calls,used.raw≤FifthPrintedStoppedSource.rawFromInverse (AuxiliaryStoppedQuota.inverse N) N →
    used.algebraic≤RoutedSourceTransaction.algebraicCap N (AuxiliaryStoppedQuota.inverse N) →
    used.candidates≤RoutedSourceTransaction.candidateCap N → g used≤one

theorem frameWorkBound {n : ℕ} {C : Type} {g : Calls→ℕ} {N one : ℕ}
    (limit : LocalBudget N one g) (R : Row) (m : Mode) (Q r : ℕ)
    (D : Finset (ℕ×ℕ)) (F : FieldIncidences.Form n) (bad : ℤ)
    (go : (q : ℕ)→ZMod q→C→Outcome N Word) (work : (q : ℕ)→ZMod q→C→ℕ)
    (bound : ℕ) (limited : ∀q s c,work q s c≤bound)
    (bits : FrameTape N R D C) :
    frameWork g N R m Q r D F bad go work bits≤one+branches N*bound := by
  obtain ⟨_,raw,alg,cand,_⟩ := AuxiliaryExecutedCounters.printed N R m Q r D F bad go bits
  have own := limit.price _ raw alg cand
  let inverse := AuxiliaryStoppedQuota.inverse N
  let blocks := MainInternalFreshTape.toList (FifthPrintedStoppedSource.rawFromInverse (tapeInverse N) N) bits
  let step := RoutedSourceTransaction.trial (code N R m Q r D F bad go)
  have via := sumReachedBound step (trialWork N R m Q r D F bad go work) ((N.size+1)*bound)
    (trialWorkBound N R m Q r D F bad go work bound limited) blocks
    (RoutedSourceTransaction.algebraicCap N inverse) (RoutedSourceTransaction.candidateCap N) ()
  have cost : ((N.size+1)*bound)*(metered N R m Q r D F bad go bits).1.candidates≤
      branches N*bound := by
    unfold branches
    calc
      _ ≤ ((N.size+1)*bound)*RoutedSourceTransaction.candidateCap N := Nat.mul_le_mul_left _ cand
      _ = _ := by ac_rfl
  exact Nat.add_le_add own (via.trans cost)

end AuxiliaryExecutionWork
#print axioms AuxiliaryExecutionWork.reachedWorkBound
#print axioms AuxiliaryExecutionWork.sumReachedBound
#print axioms AuxiliaryExecutionWork.frameWorkBound
