module

public import SmallFactorDispatcher
public import NativeLiteralPrimeTest

@[expose] public section

/-! Astra 6.2. The genus-two dispatcher uses the verified Euler--Jacobi
scan on every reached cofactor, including a prime after a previous split. -/
namespace SmallFactorLiteralPrepare
open SmallFactorPreparation SmallFactorDispatcher SmallFactorBranch
open GuardedCantorRecognition GuardedCantorArithmetic

def prepareWith (test : ℕ→Bool) (correct : ∀a,test a=true ↔ a.Prime)
    (a z : ℕ) (pos : 0<a) : Step a :=
  if h : a=1 then .one h else
  match trialDivisor a z with
  | some d=>.divide d
  | none=>
    if hp : test a=true then .prime ((correct a).mp hp) else
    match power a with
    | some w=>.compress w
    | none=>.curves (by omega) (fun prime=>hp ((correct a).mpr prime))

theorem prepare_eq (test : ℕ→Bool) (correct : ∀a,test a=true ↔ a.Prime) (a z : ℕ) (pos : 0<a) :
    prepareWith test correct a z pos=prepare a z pos := by
  unfold prepareWith prepare
  by_cases h : a=1
  · simp only [dif_pos h]
  · simp only [dif_neg h]
    cases trialDivisor a z with
    | some d=>rfl
    | none=>
      by_cases prime : a.Prime
      · simp only [dif_pos prime,dif_pos ((correct a).mpr prime)]
      · simp only [dif_neg prime,dif_neg (fun h=>prime ((correct a).mp h))]
        cases power a <;> rfl

noncomputable def next (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a y L : ℕ)
    (pos : 0<a) (b : Blocks a y L) : Outcome a :=
  match prepareWith NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh) a (cutoff y) pos with
  | .one h=>.one h
  | .prime h=>.prime h
  | .divide d=>.divide d
  | .compress w=>.compress w
  | .curves h _=>
    letI : NeZero a:=⟨by omega⟩
    letI : Fact (1<a):=⟨h⟩
    match split a y L b with
    | some d=>.divide d
    | none=>.exhausted h

theorem next_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a y L : ℕ)
    (pos : 0<a) (b : Blocks a y L) : next rh grh a y L pos b=SmallFactorDispatcher.next a y L pos b := by
  unfold next SmallFactorDispatcher.next
  rw [prepare_eq]
  cases prepare a (cutoff y) pos <;> rfl

end SmallFactorLiteralPrepare
set_option linter.hashCommand false in
#print axioms SmallFactorLiteralPrepare.next_eq
