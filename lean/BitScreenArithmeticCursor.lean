module

public import ReachedFastGateDraft
public import SmallFactorStreamedTrials

@[expose] public section

/-! Astra 6.2. Read only the reached bits of the printed elliptic trial.
The proof compares the result and the exact unread suffix on every word. -/
namespace BitScreenArithmeticCursor
open FairStoppedSuffix FairStoppedSuffix.Reader SmallFactorStreamedTrials
open ReachedFastTrialDraft FastEllipticBits
set_option maxHeartbeats 500000
set_option maxRecDepth 3200

def scalarInput (a b : ℕ) : ℕ→Input (Option (Fin a))
  | 0 => ret none
  | s+1 => thenRead (digitInput b) fun d =>
      if h : d.val<a then ret (some ⟨d.val,h⟩) else scalarInput a b s

theorem scalar_agrees (a b s : ℕ) :
    (ReachedFastScalarDraft.draw a b s).read=scalarInput a b s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [ReachedFastScalarDraft.draw,read_bind,digit_agrees,scalarInput]
    apply congrArg (thenRead (digitInput b))
    funext d
    by_cases good : d.val<a
    · simp only [dif_pos good]; rfl
    · simpa only [dif_neg good] using ih

def afterTwoInput (a b s : ℕ) (A : Fin a) : Option (Fin a)→Input (Option (Triple a))
  | none => ret none
  | some v => transform (scalarInput a b s) (finish (some A) (some v))

def afterOneInput (a b s : ℕ) : Option (Fin a)→Input (Option (Triple a))
  | none => ret none
  | some A => thenRead (scalarInput a b s) (afterTwoInput a b s A)

def tripleInput (a b s : ℕ) : Input (Option (Triple a)) :=
  thenRead (scalarInput a b s) (afterOneInput a b s)

theorem triple_agrees (a b s : ℕ) : (tripleReader a b s).read=tripleInput a b s := by
  have two (A : Fin a) (x : Option (Fin a)) : (afterTwo a b s A x).read=afterTwoInput a b s A x := by
    cases x with
    | none => rfl
    | some v =>
      rw [afterTwo,read_bind,scalar_agrees,afterTwoInput]; rfl
  have one (x : Option (Fin a)) : (afterOne a b s x).read=afterOneInput a b s x := by
    cases x with
    | none => rfl
    | some A => simp only [afterOne,read_bind,scalar_agrees,afterOneInput,two]
  simp only [tripleReader,read_bind,scalar_agrees,tripleInput,one]

def trialInput (a : ℕ) [NeZero a] (test : ℕ→Bool) (y w s : ℕ) :
    Input (Option (SmallFactorBranch.Divisor a)) :=
  transform (tripleInput a a.size s) (trialResult test y w)

theorem trial_agrees (a : ℕ) [NeZero a] (test : ℕ→Bool) (y w s : ℕ) :
    (trialReader a test y w s).read=trialInput a test y w s := by
  rw [trialReader,read_bind,triple_agrees,trialInput]; rfl

def firstInput (p : Input (Option α)) : ℕ→Input (Option α)
  | 0 => ret none
  | h+1 => thenRead p fun
    | none => firstInput p h
    | some d => ret (some d)

theorem first_agrees {α : Type*} (r : Reader (Option α)) (h : ℕ) :
    (firstReader r h).read=firstInput r.read h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [firstReader,read_bind,firstInput]
    apply congrArg (thenRead r.read)
    funext d
    cases d with
    | none => exact ih
    | some d => rfl

/-- Tape shortage is an outer failure. A completed rejected trial supplies
its exact unused suffix to the next trial. A divisor leaves that suffix alone. -/
theorem first_outcome {α : Type*} (p : Input (Option α)) (h : ℕ) (bits : List Bool) :
    firstInput p (h+1) bits=match p bits with
      | none => none
      | some (none,rest) => firstInput p h rest
      | some (some d,rest) => some (some d,rest) := by
  cases hp : p bits with
  | none => simp only [firstInput,thenRead,hp]
  | some v => rcases v with ⟨d,rest⟩; cases d <;> simp only [firstInput,thenRead,ret,hp]

def scheduledInput (a : ℕ) [NeZero a] (test : ℕ→Bool) (B y L : ℕ) :
    Input (Option (SmallFactorBranch.Divisor a)) :=
  firstInput (trialInput a test y (FastEllipticSchedule.width y) (B^4))
    (FastEllipticSchedule.trials a y L)

theorem scheduled_agrees (a : ℕ) [NeZero a] (test : ℕ→Bool) (B y L : ℕ) :
    (firstReader (trialReader a test y (FastEllipticSchedule.width y) (B^4))
      (FastEllipticSchedule.trials a y L)).read=scheduledInput a test B y L := by
  rw [first_agrees,trial_agrees,scheduledInput]

def finishNode {a : ℕ} (gt : 1<a) :
    Option (SmallFactorBranch.Divisor a)→SmallFactorDispatcher.Outcome a
  | none => .exhausted gt
  | some d => .divide d

def nodeInput (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ→Bool) (B y L a : ℕ) (pos : 0<a) : Input (SmallFactorDispatcher.Outcome a) :=
  match SmallFactorLiteralPrepare.prepareWith NativeLiteralPrimeTest.test
      (NativeLiteralPrimeTest.correct rh grh) a 0 pos with
  | .one eq => ret (.one eq)
  | .prime hp => ret (.prime hp)
  | .divide d => ret (.divide d)
  | .compress q => ret (.compress q)
  | .curves gt _ =>
    letI : NeZero a := ⟨pos.ne'⟩
    transform (scheduledInput a test B y L) (finishNode gt)

theorem node_agrees (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ→Bool) (B y L a : ℕ) (pos : 0<a) :
    (ReachedFastGateDraft.node rh grh test B y L a pos).read=nodeInput rh grh test B y L a pos := by
  unfold ReachedFastGateDraft.node nodeInput
  cases SmallFactorLiteralPrepare.prepareWith NativeLiteralPrimeTest.test
      (NativeLiteralPrimeTest.correct rh grh) a 0 pos with
  | one eq => rfl
  | prime hp => rfl
  | divide d => rfl
  | compress q => rfl
  | curves gt comp =>
    simp only [read_bind,scheduled_agrees]; rfl

end BitScreenArithmeticCursor

set_option linter.hashCommand false in
#print axioms BitScreenArithmeticCursor.scalar_agrees
set_option linter.hashCommand false in
#print axioms BitScreenArithmeticCursor.triple_agrees
set_option linter.hashCommand false in
#print axioms BitScreenArithmeticCursor.trial_agrees
set_option linter.hashCommand false in
#print axioms BitScreenArithmeticCursor.first_outcome
set_option linter.hashCommand false in
#print axioms BitScreenArithmeticCursor.scheduled_agrees
set_option linter.hashCommand false in
#print axioms BitScreenArithmeticCursor.node_agrees
