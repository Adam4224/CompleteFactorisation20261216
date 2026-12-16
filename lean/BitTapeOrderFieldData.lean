module

public import BitTapeOrderAnswerControl
public import BitTapeOrderProduct
public import BitPublicBackendClock

@[expose] public section

/-! Boundary for the field evaluator. The selected records have
already been expanded in their declared multiplicity order. -/
namespace BitTape.Order.Field
open LiteralPublicOrder (Word initial)
open LiteralPhysicalFieldData (atomWord copies)
open BitPublicOrderClock BitPublicBackendClock BitPublicModularClock
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom)
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term bank Port)
open BitTape.Order.Lift (Slot Mem put call call_run store tick lit literal tick_run cp cp_run mv mv_run erase)
open BitTape.Order.Height (nat)
open BitTape.Order.Evaluate (enc)
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {N : ℕ}

def points (xs : List Atom) : L := xs.flatMap fun x =>
  record (x.point.1:ℤ) ++ record (x.point.2:ℤ)

def input (l : Word) (a : ℤ) (m : ZMod N) (xs : List Atom) : Mem :=
  put (put (put (put (put (fun _ => []) 0 (nat N)) 1 (enc m))
    2 (word l)) 6 (term a)) 7 (points xs)

def output (l : Word) (a : ℤ) (m : ZMod N) (y : Outcome N (ZMod N)) :=
  put (input l a m []) 5 (Answer.result y)

def running (l : Word) (a : ℤ) (m : ZMod N) (xs : List Atom) (p v : Word) :=
  put (put (put (put (input l a m xs) 3 (word p)) 4 (word v))
    8 (word (initial l.length a))) 9 (term (-1))

@[simp] theorem points_cons (x : Atom) (xs : List Atom) :
    points (x::xs) = record (x.point.1:ℤ) ++ (record (x.point.2:ℤ) ++ points xs) := by
  simp [points]

end BitTape.Order.Field
#print axioms BitTape.Order.Field.points_cons
