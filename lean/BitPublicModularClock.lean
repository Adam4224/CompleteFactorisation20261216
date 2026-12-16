module

public import BitPublicLiftClock
public import BitScreenArithmeticEuclid
public import LiteralPublicRationalEval

@[expose] public section

/-! Astra 6.2. Charge the modular operations performed by public
reconstruction, retaining the ordered numeric exits and signed exponents. -/
namespace BitPublicModularClock

open LiteralPublicOrder (Word)
open BitPublicOrderClock (Run width)
open BitPublicLiftClock (divideTicks)
open LiteralPublicFieldRoot
open MainInternalChildLoop (Outcome)
open FifthSignedSourceWord (RationalKey)
open LiteralPublicRational (Entry)

set_option maxHeartbeats 5800000
set_option maxRecDepth 17000

def unitTicks (A N : ℕ) : ℕ := 32*(A+1)*(N.size+1)^2

def inverseRun {N : ℕ} (A : ℕ) (r : ZMod N) : Run (ZMod N) :=
  let actual := BitScreenArithmetic.inverseMeter r
  (actual.1,actual.2*(64*(A+1)*(N.size+1)^4))

theorem inverse_value {N : ℕ} (A : ℕ) (pos : 0<N) (r : ZMod N) :
    (inverseRun A r).1=r⁻¹ := BitScreenArithmetic.inverse_value pos r

theorem inverse_bound {N : ℕ} (A : ℕ) (pos : 0<N) (r : ZMod N) :
    (inverseRun A r).2≤(2*N.size+3)*(64*(A+1)*(N.size+1)^4) :=
  Nat.mul_le_mul_right _ (BitScreenArithmetic.inverse_count pos r)

def natPowerRun {N : ℕ} (A : ℕ) (r : ZMod N) (e : ℕ) : Run (ZMod N) :=
  let actual := NativeModularPowerClock.meter r e
  (actual.1,(actual.2+e.size+1)*unitTicks A N)

theorem natPower_value {N : ℕ} (A : ℕ) (r : ZMod N) (e : ℕ) :
    (natPowerRun A r e).1=r^e :=
  (NativeModularPowerClock.value r e).trans (NativeEulerJacobi.binary_power r e)

theorem natPower_bound {N : ℕ} (A : ℕ) (r : ZMod N) (e : ℕ) :
    (natPowerRun A r e).2≤(3*e.size+1)*unitTicks A N := by
  apply Nat.mul_le_mul_right
  have count := NativeModularPowerClock.count r e
  omega

def powerRun {N : ℕ} (A : ℕ) (r : ZMod N) : ℤ→Run (ZMod N)
  | .ofNat e => natPowerRun A r e
  | .negSucc e =>
    let inv := inverseRun A r
    let out := natPowerRun A inv.1 (e+1)
    (out.1,inv.2+out.2)

theorem power_value {N : ℕ} (A : ℕ) (pos : 0<N) (r : ZMod N) (e : ℤ) :
    (powerRun A r e).1=LiteralPublicRationalEval.power r e := by
  cases e <;> simp only [powerRun,LiteralPublicRationalEval.power,natPower_value,inverse_value _ pos]

def guardRun {N : ℕ} {V : Type} (A : ℕ) (r : ZMod N)
    (onUnit : Unit→Run (Outcome N V)) : Run (Outcome N V) :=
  let g := NativePrimeInstructionClock.gcdMeter r.val N
  let paid := (g.2+3)*unitTicks A N
  if g.1=1 then
    let child := onUnit ()
    (child.1,paid+child.2)
  else if h : 1<g.1 ∧ g.1<N ∧ g.1∣N then (.factor g.1 h,paid)
  else (.failed,paid)

theorem guard_value {N : ℕ} {V : Type} (A : ℕ) (r : ZMod N)
    (onUnit : Unit→Run (Outcome N V)) :
    (guardRun A r onUnit).1=unitGuard r (fun _=>(onUnit ()).1) := by
  simp only [guardRun,unitGuard,NativePrimeInstructionClock.gcd_value]
  by_cases unit : r.val.gcd N=1
  · simp only [if_pos unit]
  · simp only [if_neg unit]
    split <;> rfl

def evaluateRun {N : ℕ} (A : ℕ) (m : ZMod N) : Word→Run (ZMod N)
  | [] => (0,A+1)
  | a::as =>
    let tail := evaluateRun A m as
    (a+m*tail.1,tail.2+divideTicks A a (N:ℤ)+unitTicks A N)

theorem evaluate_value {N : ℕ} (A : ℕ) (m : ZMod N) (p : Word) :
    (evaluateRun A m p).1=evaluate m p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [evaluateRun,evaluate,ih]

def answerRun {N : ℕ} (A : ℕ) (low p v : Word) (m : ZMod N) : Run (Outcome N (ZMod N)) :=
  let eq := evaluateRun A m (low++[1])
  let root := if eq.1=0 then
    let deriv := LiteralPublicSquare.derivativeWord low
    let delta := evaluateRun A m deriv
    let den := evaluateRun A m v
    let out := guardRun A delta.1 fun _ => guardRun A den.1 fun _ =>
      let actual := BitPublicLiftClock.recoverRun A low p
      match actual.1 with
      | none => (.failed,actual.2)
      | some a =>
        let z := evaluateRun A m a
        let di := inverseRun A delta.1
        let vi := inverseRun A den.1
        (.row (z.1*di.1*vi.1),actual.2+z.2+di.2+vi.2+2*unitTicks A N)
    (out.1,delta.2+den.2+out.2+
      32*(A+1)*(low.length+1)^2*((BitArchiveProductCost.mass low).size+1)*(low.length.size+1))
  else (.failed,0)
  (root.1,eq.2+root.2+(low.length+1)*(A+1)+unitTicks A N)

theorem answer_value {N : ℕ} (A : ℕ) (pos : 0<N) (low p v : Word) (m : ZMod N) :
    (answerRun A low p v m).1=answer low p v m := by
  simp only [answerRun,answer,evaluate_value,guard_value,BitPublicLiftClock.recover_value,inverse_value _ pos]
  by_cases h : evaluate m (low++[1])=0
  · simp only [if_pos h]
    apply congrArg (unitGuard _)
    funext _u
    apply congrArg (unitGuard _)
    funext _u
    cases LiteralPublicSquare.recoverPrepared low p with
    | none => rfl
    | some a => exact congrArg Outcome.row (by simp only [evaluate_value])
  · simp only [if_neg h]

def rationalFold {N : ℕ} (A : ℕ) (r : RationalKey→ZMod N) : List Entry→ZMod N→Run (Outcome N (ZMod N))
  | [],z => (.row z,A+1)
  | pair::rest,z =>
    let e := pair.2
    let guardBill := 32*(A+1)*(width e+1)^2
    let ans := if e%2=0 then
      if e=0 then rationalFold A r rest z
      else guardRun A (r pair.1) fun _ =>
        let value := powerRun A (r pair.1) (e/2)
        let child := rationalFold A r rest (z*value.1)
        (child.1,value.2+child.2+unitTicks A N)
    else (.failed,0)
    (ans.1,guardBill+ans.2)

theorem rationalFold_value {N : ℕ} (A : ℕ) (pos : 0<N) (r : RationalKey→ZMod N)
    (entries : List Entry) (z : ZMod N) :
    (rationalFold A r entries z).1=LiteralPublicRationalEval.fold r entries z := by
  induction entries generalizing z with
  | nil => rfl
  | cons pair rest ih =>
    by_cases h : pair.2%2=0
    · by_cases j : pair.2=0
      · simp only [rationalFold,LiteralPublicRationalEval.fold,if_pos h,if_pos j,ih]
      · simp only [rationalFold,LiteralPublicRationalEval.fold,if_pos h,if_neg j,
          guard_value,power_value _ pos,ih]
    · simp only [rationalFold,LiteralPublicRationalEval.fold,if_neg h]

end BitPublicModularClock

set_option linter.hashCommand false in
#print axioms BitPublicModularClock.answer_value
set_option linter.hashCommand false in
#print axioms BitPublicModularClock.rationalFold_value
