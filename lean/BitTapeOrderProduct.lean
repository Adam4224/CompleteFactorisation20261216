module

public import BitTapeOrderMultiply

@[expose] public section

/-! Product of a streamed list of monic-order factors. This fold uses
one accumulator and consumes one whole factor before reading the next.
No revisit of the accumulated factors is needed. -/
namespace BitTape.Order.Stream
open LiteralPublicOrder BitPublicOrderClock
open BitTape.Order.Add (term Port)


def words (xs : List Word) : L := xs.flatMap (fun q => word q ++ [.sep])

@[simp] theorem words_cons (q : Word) (xs : List Word) :
    words (q::xs) = word q ++ .sep :: words xs := by simp [words]

theorem no_sep (p : Word) : Cell.sep ∉ word p := by
  induction p with
  | nil => simp
  | cons x p ih => simp [ih,record,term_eq,bits]

namespace Fold
open BitTape.Order.Stream.Convolution (Bank tapes)

def peelRule : Rule Bank Cell Bool
  | false,v => match v .work with
    | some .sep => (true,fun i => match i with
      | .work => .pop
      | _ => .stay)
    | some c => (false,fun i => match i with
      | .work => .pop
      | .rev => .push c
      | _ => .stay)
    | none => (true,fun _ => .stay)
  | true,_ => (true,fun _ => .stay)

theorem stop : Stopped peelRule true := fun _ => rfl

def peel := (Sweep.identity Bank).call peelRule false true stop

theorem peel_run (p l q w r : L) (h : Cell.sep ∉ q) :
    Runs peelRule false (tapes p [] l [] (q++ .sep::w) r) true
      (tapes p [] l [] w (q.reverse++r)) (q.length+1) := by
  induction q generalizing r with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c q ih =>
    have step : Runs peelRule false (tapes p [] l [] ((c::q)++ .sep::w) r) false
        (tapes p [] l [] (q++ .sep::w) (c::r)) 1 := by
      cases c
      all_goals first | exact Runs.one rfl (fun i => by cases i <;> rfl) | simp at h
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (step.trans (ih _ (fun e => h (List.mem_cons_of_mem _ e)))).mono (by omega)

def flip : Link Add.Port Bank where
  toSlot
    | .x => some .rev
    | .y => some .q
    | .out => none
  fromSlot
    | .rev => some .x
    | .q => some .y
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def link : Link Bank Port where
  toSlot
    | .p => some .x
    | .q => none
    | .accum => some .out
    | .x => none
    | .work => some .y
    | .rev => none
  fromSlot
    | .x => some .p
    | .out => some .accum
    | .y => some .work
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def callMul : Link Add.Port Bank where
  toSlot
    | .x => some .p
    | .y => some .q
    | .out => some .accum
  fromSlot
    | .p => some .x
    | .q => some .y
    | .accum => some .out
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def body := ((peel.seq (flip.subcall (Shift.action (.turn false)))).seq
    (callMul.subcall Stream.multiply)).seq (Block.clear .q)

def start (l p : Word) (xs : List Word) := tapes (word p) [] (word l) [] (words xs) []

theorem body_exec (A : ℕ) (l p q : Word) (xs : List Word)
    (pos : 0<l.length) (hp : p ≠ []) (hq : q ≠ []) :
    body.Exec (start l p (q::xs)) (start l (multiplyRun A l p q).1 xs)
      (36*(multiplyRun A l p q).2+6) := by
  let m := start l p (q::xs)
  let s := tapes (word p) [] (word l) [] (words xs) (word q).reverse
  let t := tapes (word p) (word q) (word l) [] (words xs) []
  let v := tapes (word (multiplyRun A l p q).1) (word q) (word l) [] (words xs) []
  have a : peel.Exec m s ((word q).length+1) := by
    have h := peel_run (word p) (word l) (word q) (words xs) [] (no_sep _)
    rw [List.append_nil,←words_cons] at h
    exact (Sweep.identity Bank).invoke stop h (fun _ => rfl) (fun _ => rfl) (by intro i e; cases e)
  have g := Shift.turn_exec (word q).reverse [] []
  rw [List.append_nil,List.reverse_reverse,List.length_reverse] at g
  have b := flip.subrun (m:=s) (s:=t) g
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have c := callMul.subrun (m:=t) (s:=v) (multiply_run A l p q pos hp hq)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have d := Block.clear_exec (m:=v) (s:=start l (multiplyRun A l p q).1 xs) .q (a:=word q) rfl rfl
    (by intro i e; cases i <;> first | rfl | contradiction)
  have le := multiply_lengths A l p q pos hp hq
  exact (((a.seq b).seq c).seq d).mono (by omega)

theorem loop (A : ℕ) (l p : Word) (xs : List Word) (pos : 0<l.length)
    (hp : p ≠ []) (hall : ∀ q∈xs, q ≠ []) :
    (body.loop .work).Exec (start l p xs) (start l (productRun A l xs p).1 [])
      (36*(productRun A l xs p).2) := by
  induction xs generalizing p with
  | nil =>
    simp only [productRun]
    exact (Block.exit body rfl).mono (by omega)
  | cons q xs ih =>
    have n : (multiplyRun A l p q).1 ≠ [] := by
      intro e
      have h := congrArg List.length e
      rw [multiply_value,multiply_length l p q pos,List.length_nil] at h
      omega
    have f : start l p (q::xs) .work ≠ [] := by
      change words (q::xs) ≠ []
      simp
    have step := body_exec A l p q xs pos hp (hall _ List.mem_cons_self)
    have tail := ih _ n (fun q e => hall _ (List.mem_cons_of_mem _ e))
    simp only [productRun]
    exact (step.iter f tail).mono (by omega)

end Fold

def fold : Block Port := Fold.link.subcall (Fold.body.loop .work)

theorem product_exec (A : ℕ) (l p : Word) (xs : List Word) (pos : 0<l.length)
    (hp : p ≠ []) (hall : ∀ q∈xs, q ≠ []) :
    fold.Exec (Add.bank (word p) (words xs) (word l))
      (Add.bank (word (productRun A l xs p).1) [] (word l))
      (36*(productRun A l xs p).2) := by
  apply Fold.link.subrun (Fold.loop A l p xs pos hp hall)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i e; cases i <;> cases e

theorem product_paid (A : ℕ) (l p : Word) (xs : List Word) (pos : 0<l.length)
    (hp : p ≠ []) (hall : ∀ q∈xs, q ≠ []) :
    fold.Paid (Add.bank (word p) (words xs) (word l))
      (Add.bank (word (productRun A l xs p).1) [] (word l))
      (72*(productRun A l xs p).2) := by
  simpa only [← Nat.mul_assoc] using (product_exec A l p xs pos hp hall).paid

end BitTape.Order.Stream
#print axioms BitTape.Order.Stream.product_paid
