module

public import BitTapeOrderAnswerTest
public import BitTapeOrderAnswerGuard

@[expose] public section

/-! Compute the derivative only on the successful root test.
The local derivative registers are cleared immediately. -/
namespace BitTape.Order.Answer
open LiteralPublicOrder (Word)
open LiteralPublicSquare (derivativeWord)
open BitPublicOrderClock BitPublicLiftClock BitPublicModularClock
open MainInternalChildLoop (Outcome)
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term bank Port)
open BitTape.Order.Lift (Slot Mem put call store tick lit literal tick_run cp cp_run mv mv_run erase)
open BitTape.Order.Height (nat)
open BitTape.Order.Evaluate (enc)
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {N : ℕ} [NeZero N]

open BitArchiveProductCost (mass)

def deriveLink : Link Slot Slot where
  toSlot i := match i.val with
    | 0 => some 2
    | 1 => some 9
    | _ => none
  fromSlot i := if i=2 then some 0 else if i=9 then some 1 else none
  forward := by intro i j h;fin_cases i <;> cases h <;> rfl
  backward := by intro i j h;split_ifs at h <;> cases h <;> subst i <;> rfl

def save (i : Slot) := decide (i.val<2)
def derive := deriveLink.subcall (Derivative.block.seq (Sweep.program save))

def allowance (A : ℕ) (l : Word) :=
  32*(A+1)*(l.length+1)^2*((mass l).size+1)*(l.length.size+1)

theorem derived (A : ℕ) (l : Word) (s : Mem) (e : s 2=word l := by rfl) (b : s 9=[] := by rfl) :
    derive.Exec s (put s 9 (word (derivativeWord l))) (30*allowance A l) := by
  let t := put (Derivative.source l) 1 (word (derivativeWord l))
  have init : ∀ i, save i=false → (Derivative.source l i).length≤0 := by
    intro i h;fin_cases i <;> first | exact absurd h (by decide) | exact le_rfl
  have done : Sweep.retain save (Derivative.output l) = t := by funext i;fin_cases i <;> rfl
  have a := (Derivative.exec l _ _ le_rfl le_rfl).sweep save init done
  apply Block.Exec.mono (deriveLink.subrun a ?_ ?_ ?_)
  · unfold allowance Derivative.unit
    ring_nf;omega
  · intro i;fin_cases i
    · exact e.symm
    · exact b.symm
    all_goals rfl
  · intro i;fin_cases i
    · exact e.symm
    all_goals rfl
  · intro i h
    have ne : i≠9 := by intro g;subst i;cases h
    simp [put,ne]

def prepare := (derive.seq (evaluate .derivative)).seq (evaluate .den)

def ready (l p v : Word) (m x y : ZMod N) :=
  put (put (put (tested l p v m 0) 9 (word (derivativeWord l))) 10 (enc x)) 11 (enc y)

theorem prepare_exec (A : ℕ) (l p v : Word) (m : ZMod N) :
    prepare.Exec (tested l p v m 0)
      (ready l p v m (evaluateRun A m (derivativeWord l)).1 (evaluateRun A m v).1)
      (30*allowance A l+1+200*(evaluateRun A m (derivativeWord l)).2+1+200*(evaluateRun A m v).2) := by
  let t := put (tested l p v m 0) 9 (word (derivativeWord l))
  let s := put t 10 (enc (evaluateRun A m (derivativeWord l)).1)
  exact ((derived A l (tested l p v m 0)).seq
    (eval_exec A m (derivativeWord l) .derivative t)).seq (eval_exec A m v .den s)

def both := guarded 10 12 (guarded 11 13 solve)

def nested (A : ℕ) (l p : Word) (m x y : ZMod N) : Run (Outcome N (ZMod N)) :=
  guardRun A x fun _=> guardRun A y fun _=>outcome A l p m x y

def extra (N : ℕ) := 12000*(N.size+1)^2+12+checkFee N+checkFee N

theorem both_exec (A : ℕ) (l p v : Word) (m x y : ZMod N) (big : 1<N)
    (pos : 0<l.length) (hp : p.length=l.length) :
    Done both (ready l p v m x y) (result (nested A l p m x y).1)
      (weight l.length*(nested A l p m x y).2+extra N) := by
  let s := ready l p v m x y
  let t := put s 12 (enc x⁻¹)
  have a := solve_exec A l p m x y pos hp (put t 13 (enc y⁻¹))
  rw [Nat.add_assoc _ (12000*(N.size+1)^2) 12] at a
  have b := guarded_exec A y big 11 13 t (outcome A l p m x y) a
  exact guarded_exec A x big 10 12 s (guardRun A y (fun _ => outcome A l p m x y)) b

end BitTape.Order.Answer
#print axioms BitTape.Order.Answer.both_exec
