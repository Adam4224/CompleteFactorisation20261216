module

public import BitTapeOrderEvaluateRow

@[expose] public section

/-! High-to-low evaluation of an ordered word. The original list,
residue and modulus are all retained. -/
namespace BitTape.Order.Evaluate
open LiteralPublicOrder (Word)
open BitPublicOrderClock BitPublicLiftClock BitPublicModularClock
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term)
open BitTape.Order.Lift (Slot Mem put call store tick lit literal cp cp_run mv mv_run erase)
open BitTape.Order.Height (nat)
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {N : ℕ} [NeZero N]

def prepare := ((cp 2 8).seq (call (Stream.Shift.action (.turn false)) 8 4 31)).seq (lit 3 (term 0))

theorem prepare_exec (m : ZMod N) (p : Word) :
    prepare.Exec (start m p) (state m p p 0) (4*(word p).length+10) := by
  let s := put (start m p) 4 (word p).reverse
  have a := cp_run 2 8 (start m p) (word p)
  have g := Stream.Shift.turn_exec (word p) [] []
  rw [List.append_nil] at g
  have b := Lift.call_run g 8 4 31 (put (start m p) 8 (word p)) s (by decide)
    rfl rfl rfl rfl rfl rfl (by intro i u v _;simp [s,put,u,v])
  have c := literal 3 s (term 0)
  have e : put s 3 (term 0++[]) = state m p p 0 := by
    simp only [state,enc,ZMod.val_zero]
    funext i; fin_cases i <;> rfl
  rw [e] at c
  have zero : (term 0).length=1 := rfl
  exact ((a.seq b).seq c).mono (by omega)

theorem scan (A : ℕ) (m : ZMod N) (p r x : Word)
    {v : Mem} {n : ℕ}
    (h : (row.loop 4).Exec (state m p r (evaluateRun A m x).1) v n) :
    (row.loop 4).Exec (state m p (r++x) 0) v (182*(evaluateRun A m x).2+n) := by
  induction x generalizing r n with
  | nil =>
    rw [List.append_nil]
    exact h.mono (by omega)
  | cons a x ih =>
    have step := row_exec A m (evaluateRun A m x).1 p r a
    have test : state m p (r++[a]) (evaluateRun A m x).1 4 ≠ [] := by
      change (word (r++[a])).reverse ≠ []
      simp [record,term,Rect.Signed.tape]
    have more := ih (r++[a]) (step.iter test h)
    rw [List.append_assoc,List.singleton_append] at more
    have := basic (N:=N) A a
    simp only [evaluateRun]
    exact more.mono (by omega)

theorem cost (A : ℕ) (m : ZMod N) (p : Word) :
    (word p).length+1 ≤ (evaluateRun A m p).2 := by
  induction p with
  | nil => simp [evaluateRun]
  | cons x p ih =>
    simp only [evaluateRun,Stream.word_cons,List.length_append,Stream.record_length]
    have := basic (N:=N) A x
    omega

def block := prepare.seq (row.loop 4)

theorem exec (A : ℕ) (m : ZMod N) (p : Word) :
    block.Exec (start m p) (state m p [] (evaluateRun A m p).1) (200*(evaluateRun A m p).2) := by
  have h := scan A m p [] p (Block.exit _ rfl)
  have c := cost A m p
  exact ((prepare_exec m p).seq h).mono (by omega)

theorem paid (A : ℕ) (m : ZMod N) (p : Word) :
    block.Paid (start m p) (state m p [] (LiteralPublicFieldRoot.evaluate m p))
      (400*(evaluateRun A m p).2) := by
  rw [←evaluate_value A]
  simpa only [←Nat.mul_assoc] using (exec A m p).paid

end BitTape.Order.Evaluate
#print axioms BitTape.Order.Evaluate.paid
