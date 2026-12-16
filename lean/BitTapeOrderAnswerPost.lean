module

public import BitTapeOrderAnswerEval
public import BitTapeOrderRecover

@[expose] public section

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


def finish := ((evaluate .root).seq (post 16 12 17 18)).seq (post 18 13 19 5)

theorem low (i : Slot) (h : i.val<5) : i=0∨i=1∨i=2∨i=3∨i=4 := by fin_cases i <;> first | decide | exact absurd h (by decide)

theorem finish_exec (A : ℕ) (m x y : ZMod N) (a : Word) (s : Mem)
    (e : s 0=nat N := by rfl) (f : s 1=enc m := by rfl) (g : s 15=word a := by rfl)
    (u : s 12=enc x := by rfl) (v : s 13=enc y := by rfl)
    (b : s 5=[] := by rfl) (c : s 31=[] := by rfl)
    (d : s 16=[] := by rfl) (i : s 17=[] := by rfl) (j : s 18=[] := by rfl)
    (k : s 19=[] := by rfl) :
    Done finish s (enc ((evaluateRun A m a).1*x*y))
      (200*(evaluateRun A m a).2+12000*(N.size+1)^2+2) := by
  let z := (evaluateRun A m a).1
  let t := put s 16 (enc z)
  let w := put (put t 17 (nat (z.val*x.val))) 18 (enc (z*x))
  have h₁ := eval_exec A m a .root s e f g d
  have h₂ := mod_exec z x 16 12 17 18 t (by decide) (by decide) e rfl u i j
  have h₃ := mod_exec (z*x) y 18 13 19 5 w (by decide) (by decide) e rfl v k b
  refine ⟨_, ((h₁.seq h₂).seq h₃).mono (by omega),c,rfl,?_⟩
  intro i hi
  rcases low i hi with rfl|rfl|rfl|rfl|rfl <;> rfl

def solve := (call Recover.block 2 3 15).seq (branch (active 15) finish)

def outcome (A : ℕ) (l p : Word) (m x y : ZMod N) : Run (Outcome N (ZMod N)) :=
  let actual := recoverRun A l p
  match actual.1 with
  | none => (.failed,actual.2)
  | some a =>
    let z := evaluateRun A m a
    let di := inverseRun A x
    let vi := inverseRun A y
    (.row (z.1*di.1*vi.1),actual.2+z.2+di.2+vi.2+2*unitTicks A N)

def weight (d : ℕ) := 10010000+28*d

theorem solve_exec (A : ℕ) (l p : Word) (m x y : ZMod N) (pos : 0<l.length)
    (hp : p.length=l.length) (s : Mem)
    (e : s 0=nat N := by rfl) (f : s 1=enc m := by rfl)
    (l' : s 2=word l := by rfl) (p' : s 3=word p := by rfl)
    (u : s 12=enc x⁻¹ := by rfl) (v : s 13=enc y⁻¹ := by rfl)
    (g : s 15=[] := by rfl)
    (b : s 5=[] := by rfl) (c : s 31=[] := by rfl)
    (d : s 16=[] := by rfl) (i : s 17=[] := by rfl) (j : s 18=[] := by rfl)
    (k : s 19=[] := by rfl) :
    Done solve s (result (outcome A l p m x y).1)
      (weight l.length*(outcome A l p m x y).2+12000*(N.size+1)^2+12) := by
  have run := store (Recover.exec A l p pos hp) 2 3 15 s (by decide) l' p' g
  have ret (v : L) (i : Slot) (t : i.val<5) : put s 15 v i=s i := by
    rcases low i t with rfl|rfl|rfl|rfl|rfl <;> rfl
  cases eq : (recoverRun A l p).1 with
  | none =>
    rw [eq] at run
    simp only [outcome,eq,result]
    have h := Done.no (m:=put s 15 []) (active 15) rfl finish c b
    apply (Done.seq run h (ret _)).mono
    unfold Recover.price weight; omega
  | some a =>
    rw [eq] at run
    simp only [outcome,eq,result,inverse_value _ (NeZero.pos N)]
    have ne : word a ≠ [] := by
      rw [recover_value] at eq
      have size := (LiteralPublicSquare.prepared_sound l p a pos eq).1
      cases a with
      | nil => simp at size; omega
      | cons => exact Stream.word_ne _ _
    have hit : active 15 (peek (put s 15 (word a))) = true := by
      change (word a).head?.isSome=true
      cases h : word a <;> first | rfl | exact absurd h ne
    have h := Done.yes (active 15) hit
      (finish_exec A m x⁻¹ y⁻¹ a (put s 15 (word a)) e f rfl u v b c d i j k) c
    apply (Done.seq run h (ret _)).mono
    unfold Recover.price weight
    simp only [Nat.mul_add (10010000+28*l.length),Nat.add_mul 10010000]
    omega

end BitTape.Order.Answer
#print axioms BitTape.Order.Answer.solve_exec
