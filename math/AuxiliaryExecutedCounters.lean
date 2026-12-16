module

public import AuxiliaryExecutedFrame

@[expose] public section

/-! Astra 6.2. An exact clock for the executed auxiliary transaction.
It charges the terminal trial too, including a proper-factor return.
Child slots bound actual calls even if an earlier child aborts the loop. -/
noncomputable section
namespace AuxiliaryExecutedCounters
universe u
open FifthRecursiveSourceTransaction (Result)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open AuxiliaryPrintedProfile
open AuxiliaryExecutedFrame
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

structure Calls where
  raw : ℕ
  algebraic : ℕ
  candidates : ℕ

def Calls.add (a b : Calls) : Calls :=
  ⟨a.raw+b.raw,a.algebraic+b.algebraic,a.candidates+b.candidates⟩

def charge {N : ℕ} {H : Type*} (a : Result N H) : Calls :=
  let factor := decide (∃d,a.attempt.globalDivisor=some d ∧ 1<d ∧ d<N ∧ d∣N)
  ⟨1,CommonField.flag (factor || a.attempt.invoked),CommonField.flag (factor || a.attempt.verified)⟩

private theorem flagBound (b : Bool) : CommonField.flag b≤1 := by cases b <;> decide

def counted {N : ℕ} {H U : Type u} (step : H→U→Result N H) :
    List U→ℕ→ℕ→H→Calls×(H×Outcome N Word)
  | [],_,_,h => (⟨0,0,0⟩,h,.failed)
  | _::_,0,_,h => (⟨0,0,0⟩,h,.failed)
  | _::_,_+1,0,h => (⟨0,0,0⟩,h,.failed)
  | bits::tail,a+1,c+1,h =>
    let result := step h bits
    let own := charge result
    if result.outcome.failedFlag then
      let later := counted step tail (a+1-own.algebraic) (c+1-own.candidates) result.next
      (own.add later.1,later.2)
    else (own,result.next,result.outcome)

theorem output {N : ℕ} {H U : Type u} (step : H→U→Result N H) :
    ∀blocks a c h,(counted step blocks a c h).2=FifthRecursiveSourceTransaction.search step blocks a c h := by
  intro blocks
  induction blocks with
  | nil => intro a c h; rfl
  | cons bits tail ih =>
    intro a c h
    cases a with
    | zero => rfl
    | succ a =>
      cases c with
      | zero => rfl
      | succ c =>
        cases d : (step h bits).outcome.failedFlag <;>
          simp only [counted,FifthRecursiveSourceTransaction.search,charge,d,if_true,if_false,
            Bool.false_eq_true,ih]

theorem within {N : ℕ} {H U : Type u} (step : H→U→Result N H) :
    ∀blocks a c (state : H),
      let spent := (counted step blocks a c state).1
      spent.raw≤blocks.length ∧ spent.algebraic≤a ∧ spent.candidates≤c := by
  intro blocks
  induction blocks with
  | nil => intro a c _; simp only [counted,Nat.zero_le,List.length_nil,and_self]
  | cons bits tail ih =>
    intro a c h
    cases a with
    | zero => simp only [counted,Nat.zero_le,and_self]
    | succ a =>
      cases c with
      | zero => simp only [counted,Nat.zero_le,and_self]
      | succ c =>
        let res := step h bits
        let own := charge res
        have alg : own.algebraic≤1 := flagBound _
        have cand : own.candidates≤1 := flagBound _
        have one : own.raw=1 := rfl
        cases d : res.outcome.failedFlag
        · change (counted step (bits::tail) (a+1) (c+1) h).1.raw≤_ ∧ _ ∧ _
          simp only [counted,←show res=step h bits from rfl,d,Bool.false_eq_true,if_false]
          change own.raw≤_ ∧ own.algebraic≤_ ∧ own.candidates≤_
          exact ⟨one ▸ Nat.succ_le_succ (Nat.zero_le _),alg.trans (Nat.succ_le_succ (Nat.zero_le _)),
            cand.trans (Nat.succ_le_succ (Nat.zero_le _))⟩
        · have next := ih (a+1-own.algebraic) (c+1-own.candidates) res.next
          change (counted step (bits::tail) (a+1) (c+1) h).1.raw≤_ ∧ _ ∧ _
          simp only [counted,←show res=step h bits from rfl,d,if_true,List.length_cons]
          change own.raw+_≤_ ∧ own.algebraic+_≤_ ∧ own.candidates+_≤_
          dsimp only [own] at next alg cand
          rw [one]
          dsimp only [own]
          exact ⟨by omega,by omega,by omega⟩



def metered {n : ℕ} {C : Type} (N : ℕ) (R : Row) (m : Mode) (Q r : ℕ)
    (D : Finset (ℕ×ℕ)) (F : FieldIncidences.Form n) (bad : ℤ)
    (go : (q : ℕ)→ZMod q→C→Outcome N Word) (bits : FrameTape N R D C) :
    Calls×Outcome N Word :=
  let inverse := AuxiliaryStoppedQuota.inverse N
  let blocks := MainInternalFreshTape.toList (FifthPrintedStoppedSource.rawFromInverse (tapeInverse N) N) bits
  let observed := counted (RoutedSourceTransaction.trial (code N R m Q r D F bad go)) blocks
    (RoutedSourceTransaction.algebraicCap N inverse) (RoutedSourceTransaction.candidateCap N) ()
  (observed.1,restore m observed.2.2)

theorem printed {n : ℕ} {C : Type} (N : ℕ) (R : Row) (m : Mode) (Q r : ℕ)
    (D : Finset (ℕ×ℕ)) (F : FieldIncidences.Form n) (bad : ℤ)
    (go : (q : ℕ)→ZMod q→C→Outcome N Word) (bits : FrameTape N R D C) :
    let used := metered N R m Q r D F bad go bits
    used.2=AuxiliaryExecutedFrame.run N R m Q r D F bad go bits ∧
      used.1.raw≤FifthPrintedStoppedSource.rawFromInverse (AuxiliaryStoppedQuota.inverse N) N ∧
      used.1.algebraic≤RoutedSourceTransaction.algebraicCap N (AuxiliaryStoppedQuota.inverse N) ∧
      used.1.candidates≤RoutedSourceTransaction.candidateCap N ∧
      (N.size+1)*used.1.candidates≤(N.size+1)*RoutedSourceTransaction.candidateCap N := by
  let inverse := AuxiliaryStoppedQuota.inverse N
  let rawLimit := FifthPrintedStoppedSource.rawFromInverse (tapeInverse N) N
  let algLimit := RoutedSourceTransaction.algebraicCap N inverse
  let candLimit := RoutedSourceTransaction.candidateCap N
  let blocks := MainInternalFreshTape.toList rawLimit bits
  let step := RoutedSourceTransaction.trial (code N R m Q r D F bad go)
  have len : blocks.length=rawLimit := MainInternalFreshTape.toListLength rawLimit bits
  obtain ⟨raw,alg,cand⟩ := within step blocks algLimit candLimit ()
  have quota : rawLimit = FifthPrintedStoppedSource.rawFromInverse (AuxiliaryStoppedQuota.inverse N) N :=
    congrArg (fun b => FifthPrintedStoppedSource.rawFromInverse b N) (tapeInverse_eq N)
  rw [len,quota] at raw
  refine ⟨?_,raw,alg,cand,Nat.mul_le_mul_left _ cand⟩
  exact congrArg (fun v : Unit×Outcome N Word=>restore m v.2) (output step blocks algLimit candLimit ())

end AuxiliaryExecutedCounters
#print axioms AuxiliaryExecutedCounters.output
#print axioms AuxiliaryExecutedCounters.within
#print axioms AuxiliaryExecutedCounters.printed
