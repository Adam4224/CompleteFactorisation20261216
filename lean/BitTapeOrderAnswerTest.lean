module

public import BitTapeOrderAnswerPost

@[expose] public section

/-! The monic check is the first operation, before the derivative or
the recovery search. Only the magnitude is used for its zero test. -/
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


def initial := ((((cp 2 6).seq (call (Stream.Shift.action (.turn false)) 6 7 31)).seq
    (lit 6 (record 1))).seq (call (Stream.Shift.action (.turn false)) 7 6 31))

def monic (l p v : Word) (m : ZMod N) :=
  put (input l p v m) 6 (word (l++[1]))

theorem initial_exec (l p v : Word) (m : ZMod N) :
    initial.Exec (input l p v m) (monic l p v m) (5*(word l).length+20) := by
  let s := input l p v m
  let t := put s 7 (word l).reverse
  have a := cp_run 2 6 s (word l)
  have g := Stream.Shift.turn_exec (word l) [] []
  rw [List.append_nil] at g
  have b := Lift.call_run g 6 7 31 (put s 6 (word l)) t (by decide)
    rfl rfl rfl rfl rfl rfl (by intro i u w _;simp [t,put,u,w])
  have c := literal 6 t (record 1)
  rw [List.append_nil] at c
  have h := Stream.Shift.turn_exec (word l).reverse (record 1) []
  have e : (word l).reverse.reverse++record 1=word (l++[1]) := by simp
  rw [e] at h
  have d := Lift.call_run h 7 6 31 (put t 6 (record 1)) (monic l p v m) (by decide)
    rfl rfl rfl rfl rfl rfl (by intro i u w _;simp [t,put,u,w,monic,s])
  have o : (record 1).length=3 := rfl
  apply (((a.seq b).seq c).seq d).mono
  rw [List.length_reverse];omega

def test := (initial.seq (evaluate .test)).seq (tick 7 .pop)

def tested (l p v : Word) (m z : ZMod N) :=
  put (monic l p v m) 7 (Rect.nat z.val)

theorem test_exec (A : ℕ) (l p v : Word) (m : ZMod N) :
    test.Exec (input l p v m) (tested l p v m (evaluateRun A m (l++[1])).1)
      (230*(evaluateRun A m (l++[1])).2) := by
  have a := initial_exec l p v m
  have b := eval_exec A m (l++[1]) .test (monic l p v m)
  let z := (evaluateRun A m (l++[1])).1
  have c := tick_run 7 (put (monic l p v m) 7 (enc z)) .pop (enc z)
  have h := Evaluate.cost A m (l++[1])
  rw [Stream.word_append,List.length_append] at h
  have eq : put (put (monic l p v m) 7 (enc z)) 7 (Cmd.pop.act (enc z))=tested l p v m z := by
    funext i
    by_cases h : i=7
    · subst i;rfl
    · simp [tested,put,h]
  rw [eq] at c
  exact ((a.seq b).seq c).mono (by omega)

def zero (v : View Slot Cell) := !(v 7).isSome

theorem test_false (l p v : Word) (m z : ZMod N) (nz : z≠0) :
    zero (peek (tested l p v m z))=false := by
  change (!(Rect.nat z.val).head?.isSome)=false
  cases e : Rect.nat z.val with
  | cons => rfl
  | nil =>
    have b : z.val≠0 := by
      intro eq
      exact nz (by rw [←ZMod.natCast_zmod_val z,eq,Nat.cast_zero])
    have h := Nat.lt_size.mpr (show 2^0≤z.val by omega)
    have q : (Rect.nat z.val).length=z.val.size := by simp [Rect.nat,bits]
    rw [←q,e] at h
    cases h

end BitTape.Order.Answer
#print axioms BitTape.Order.Answer.test_exec
