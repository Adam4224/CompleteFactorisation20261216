module

public import BitTapePrePrologueCode

@[expose] public section

/-! The two deterministic evaluator calls have separate static banks.
Only the original input, optional divisor and two setup words are
visible to the preliminary caller. -/
noncomputable section
namespace BitTape.PrePrologue
open BitTape.Compact (bin)

inductive Port where
  | x | factor | packet | trials
  deriving DecidableEq

instance : Fintype Port where
  elems := {.x,.factor,.packet,.trials}
  complete i := by cases i <;> simp

def bank (x d p t : List Cell) : Store Port Cell
  | .x => x
  | .factor => d
  | .packet => p
  | .trials => t

def input (N : ℕ) := bank (bin N) [] [] []
def output (N : ℕ) := bank (bin N) (bin (divisor N)) (TreeIO.tape (payload N)) (bin (trials N))

def powerLink : Link Pair.Port Port where
  toSlot
    | .x => some .x
    | .first => some .factor
    | _ => none
  fromSlot
    | .x => some .x
    | .factor => some .first
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def scheduleLink : Link Pair.Port Port where
  toSlot
    | .x => some .x
    | .first => some .packet
    | .second => some .trials
    | _ => none
  fromSlot
    | .x => some .x
    | .packet => some .first
    | .trials => some .second
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def power := powerLink.subcall (Pair.block powerCode)
def schedule := scheduleLink.subcall (Pair.block scheduleCode)
def block := power.seq schedule

def powerPrice (N : ℕ) : ℕ :=
  Pair.cost N 0 (BitZGate.fuel powerCode N 0 (powerVisits N)) (divisor N) 0

def schedulePrice (N : ℕ) : ℕ :=
  Pair.cost N 0 (BitZGate.fuel scheduleCode N 0 (scheduleVisits N)) (TreeIO.token (payload N)) (trials N)

def price (N : ℕ) : ℕ := powerPrice N+1+schedulePrice N

theorem power_exec (N : ℕ) :
    power.Exec (input N) (bank (bin N) (bin (divisor N)) [] []) (powerPrice N) := by
  apply powerLink.subrun (Pair.exec (power_counted N))
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i h; cases i <;> first | rfl | cases h

theorem schedule_exec {N : ℕ} (pos : 0<N) (d : List Cell) :
    schedule.Exec (bank (bin N) d [] []) (bank (bin N) d (TreeIO.tape (payload N)) (bin (trials N)))
      (schedulePrice N) := by
  have h := Pair.exec (schedule_counted pos)
  apply scheduleLink.subrun h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> first | rfl | exact TreeIO.bin_token _
  · intro i h; cases i <;> first | rfl | cases h

theorem exec {N : ℕ} (big : 1<N) :
    block.Exec (input N) (output N) (price N) :=
  (power_exec N).seq (schedule_exec (Nat.zero_lt_of_lt big) _)

theorem paid {N : ℕ} (big : 1<N) : block.Paid (input N) (output N) (2*price N) :=
  (exec big).paid

end BitTape.PrePrologue
#print axioms BitTape.PrePrologue.paid
