module

public import Batteries.Tactic.OpenPrivate
public import BitPublicRootPrice
public import BitPublicBackendClock
import all BitPublicRootPrice

@[expose] public section

/-! Astra 6.2. The literal field result pays for both successful and
failed modular checks, followed by its bounded integer root calculation. -/
namespace BitPublicFieldPrice

open MainInternalChildLoop (Outcome)
open LiteralPublicOrder (Word)
open BitArchiveProductCost (mass)
open BitPublicOrderClock (width Fits fit_mass)
open BitPublicLiftClock (divideTicks recoverRun)
open BitPublicLiftPrice (WordBound)
open BitPublicRootPrice (recover_bound recoverPrice recover_fit liftWidth derivativeWidth derivative_fit)
open BitPublicBranchPrice (branchWidth)
open BitPublicModularClock
open private one_append from BitPublicRootPrice

set_option maxHeartbeats 11000000
set_option maxRecDepth 26000

def evaluationPrice (A N d w : ℕ) : ℕ :=
  (A+1)+d*(16*(A+1)*(w+N.size+3)^2+unitTicks A N)

theorem evaluate_bound {N : ℕ} (A : ℕ) (m : ZMod N) (p : Word) (d w : ℕ)
    (hp : WordBound d w p) :
    (evaluateRun A m p).2≤evaluationPrice A N d w := by
  have bound (p : Word) (fit : Fits p (w+1)) :
      (evaluateRun A m p).2≤evaluationPrice A N p.length w := by
    induction p with
    | nil => simp only [evaluateRun,List.length_nil,evaluationPrice,zero_mul,add_zero,le_refl]
    | cons a p ih =>
      have word := fit a (List.mem_cons_self)
      have cover : width a+width (N:ℤ)+1≤w+N.size+3 := by
        change width a+(N.size+1)+1≤w+N.size+3
        omega
      have head : divideTicks A a (N:ℤ)≤16*(A+1)*(w+N.size+3)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cover _)
      have tail := ih (fun x h=>fit x (List.mem_cons_of_mem _ h))
      simp only [evaluateRun,List.length_cons,Nat.succ_eq_add_one,evaluationPrice,Nat.add_mul,one_mul]
      exact (Nat.add_le_add_right (Nat.add_le_add tail head) _).trans_eq (by unfold evaluationPrice; ring)
  exact (bound p (fit_mass p hp.bits)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp.len) _)

def guardPrice (A N : ℕ) : ℕ := (2*N.size+5)*unitTicks A N

theorem guard_bound {N : ℕ} [NeZero N] {V : Type} (A : ℕ) (r : ZMod N)
    (child : Unit → BitPublicOrderClock.Run (Outcome N V)) (C : ℕ) (runs : (child ()).2≤C) :
    (guardRun A r child).2≤guardPrice A N+C := by
  let g := NativePrimeInstructionClock.gcdMeter r.val N
  have len := Nat.size_le_size (ZMod.val_lt r).le
  have count := NativePrimeInstructionClock.gcd_count r.val N
  change g.2≤2*r.val.size+2 at count
  have price : (g.2+3)*unitTicks A N≤guardPrice A N :=
    Nat.mul_le_mul_right _ (by omega)
  unfold guardRun
  dsimp only
  split
  · exact Nat.add_le_add price runs
  · split <;> exact price.trans (Nat.le_add_right _ _)

def inversePrice (A N : ℕ) : ℕ := (2*N.size+3)*(64*(A+1)*(N.size+1)^4)

def derivativePrice (A : ℕ) (low : Word) : ℕ :=
  32*(A+1)*(low.length+1)^2*((mass low).size+1)*(low.length.size+1)

def finishingPrice (A N : ℕ) (low p : Word) : ℕ :=
  recoverPrice A low p+evaluationPrice A N low.length (branchWidth (liftWidth low p))+
    2*inversePrice A N+2*unitTicks A N

def answerPrice (A N : ℕ) (low p v : Word) : ℕ :=
  let d := low.length
  evaluationPrice A N (d+1) (mass low+1).size+
    (evaluationPrice A N d (derivativeWidth low)+evaluationPrice A N d (mass v).size+
      (2*guardPrice A N+finishingPrice A N low p)+derivativePrice A low)+
    (d+1)*(A+1)+unitTicks A N

theorem answer_bound {N : ℕ} [NeZero N] (A : ℕ) (low p v : Word) (m : ZMod N)
    (pos : 0<low.length) (pFit : p.length≤low.length) (vFit : v.length≤low.length) :
    (answerRun A low p v m).2≤answerPrice A N low p v := by
  let d := low.length
  let eq := evaluateRun A m (low++[1])
  have first := evaluate_bound A m (low++[1]) (d+1) (mass low+1).size
    ⟨by simp only [d,List.length_append,List.length_singleton,le_refl],by rw [one_append]⟩
  have gPos : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
  by_cases h : eq.1=0
  · let delta := evaluateRun A m (LiteralPublicSquare.derivativeWord low)
    let den := evaluateRun A m v
    let recovered := recoverRun A low p
    let next : Unit→BitPublicOrderClock.Run (Outcome N (ZMod N)) := fun _ =>
      match recovered.1 with
      | none => (.failed,recovered.2)
      | some a =>
        let z := evaluateRun A m a
        let di := inverseRun A delta.1
        let vi := inverseRun A den.1
        (.row (z.1*di.1*vi.1),recovered.2+z.2+di.2+vi.2+2*unitTicks A N)
    have localPrice : (next ()).2≤finishingPrice A N low p := by
      have lift := recover_bound A low p pos pFit
      change (match recovered.1 with | none => (.failed,recovered.2) | some a => _ :
        BitPublicOrderClock.Run (Outcome N (ZMod N))).2≤_
      cases got : recovered.1 with
      | none =>
        simp only [got,finishingPrice]
        exact lift.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
      | some a =>
        have aFit := recover_fit A low p a pos pFit got
        have eval := evaluate_bound A m a d (branchWidth (liftWidth low p)) aFit
        have iii := inverse_bound A gPos delta.1
        have jjj := inverse_bound A gPos den.1
        simp only [got,finishingPrice]
        exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add lift eval) iii) jjj) _).trans_eq
          (by unfold inversePrice; ring)
    have second := guard_bound A den.1 next (finishingPrice A N low p) localPrice
    have both := guard_bound A delta.1 (fun _=>guardRun A den.1 next)
      (guardPrice A N+finishingPrice A N low p) second
    have deltaCost := evaluate_bound A m (LiteralPublicSquare.derivativeWord low) d (derivativeWidth low) (derivative_fit low)
    have denCost := evaluate_bound A m v d (mass v).size ⟨vFit,le_rfl⟩
    have combined : (guardRun A delta.1 (fun _=>guardRun A den.1 next)).2≤
        2*guardPrice A N+finishingPrice A N low p := both.trans_eq (by ring)
    unfold answerRun
    simp only [show (evaluateRun A m (low++[1])).1=0 from h,if_pos]
    change eq.2+(delta.2+den.2+(guardRun A delta.1 (fun _=>guardRun A den.1 next)).2+
      derivativePrice A low)+(d+1)*(A+1)+unitTicks A N≤_
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add first (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add deltaCost denCost) combined) _)) _) _
  · unfold answerRun
    simp only [show ¬(evaluateRun A m (low++[1])).1=0 from h,if_neg,add_zero]
    exact Nat.add_le_add_right (Nat.add_le_add_right (first.trans (Nat.le_add_right _ _)) _) _

end BitPublicFieldPrice

set_option linter.hashCommand false in
#print axioms BitPublicFieldPrice.answer_bound
