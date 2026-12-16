module

public import BitTapeFieldSearchInit
public import BitTapeOrderControl

@[expose] public section

/-! Feed the selected polynomial and the two tally templates to the
solver. The binary row count and all temporary words are consumed. -/
noncomputable section
namespace BitTape.FieldSearch
open SparseSolverField (width width_pos)
open SparseFieldSeedSearch (picked)
open SparseBitField (seedWord)
open BitTape.Pair (Port setup)
open BitTape.Compact (bin)
open Arena (tally)
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 18000
variable {m : ℕ}

def counter : Link Port Port where
  toSlot
    | .x => some .first
    | .second => some .arg
    | _ => none
  fromSlot
    | .first => some .x
    | .arg => some .second
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def degree : Link Bool Port where
  toSlot
    | .false => some .second
    | .true => some .arg
  fromSlot
    | .second => some .false
    | .arg => some .true
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def rows : Link Bool Port where
  toSlot
    | .false => some .x
    | .true => some .second
  fromSlot
    | .x => some .false
    | .second => some .true
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def flag (_ : View Port Cell) : Port → Cmd Cell
  | .arg => .push (.bit true)
  | _ => .stay

def find := ((Pair.block init).seq (Order.Control.one flag)).seq (counter.subcall block)
def polynomial (m : ℕ) (pos : 0 < m) := FieldWord.literal (seedWord (picked (width m) (width_pos pos)))
def found (m : ℕ) (pos : 0 < m) := setup (bin m) [] (polynomial m pos) (bin (width m))

theorem find_exec (pos : 0 < m) :
    find.Exec (Pair.input m 0) (found m pos) (price m+1+1+1+cost (width m)) := by
  have a := Pair.exec (build m)
  let t := setup (bin m) (bin 1) (TreeIO.tape (first m)) (bin (width m))
  have f := Order.Control.exec flag (Pair.output m (TreeIO.token (first m)) (width m)) t
    (by intro i;cases i <;> first | rfl | exact TreeIO.bin_token _)
  have h := counter.subrun (m:=t) (s:=found m pos) (exec (width_pos pos))
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
    (by intro i e;cases i <;> first | rfl | cases e)
  exact (a.seq f).seq h

def templates := ((degree.subcall Expand.block).seq (Block.clear .second)).seq
  ((rows.subcall Expand.block).seq (Block.clear .x))
def output (m : ℕ) (pos : 0 < m) := setup [] (tally (width m)) (polynomial m pos) (tally m)

theorem templates_exec (pos : 0 < m) :
    templates.Exec (found m pos) (output m pos) (Compact.fee (width m)+1+Compact.fee m) := by
  let s := setup (bin m) (tally (width m)) (polynomial m pos)
  have a := degree.subrun (m:=found m pos) (s:=s (bin (width m))) (Expand.exec (Nat.lt_size_self (width m)))
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
    (by intro i h;cases i <;> first | rfl | cases h)
  have b := Block.clear_exec (m:=s (bin (width m))) (s:=s []) (a:=bin (width m)) .second rfl rfl
    (by intro i e;cases i <;> first | rfl | cases (e rfl))
  have c := rows.subrun (m:=s []) (s:=s (tally m)) (Expand.exec (Nat.lt_size_self m))
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
    (by intro i h;cases i <;> first | rfl | cases h)
  have d := Block.clear_exec (m:=s (tally m)) (s:=output m pos) (a:=bin m) .x rfl rfl
    (by intro i e;cases i <;> first | rfl | cases (e rfl))
  rw [Compact.bin_len] at b d
  exact (a.seq b).seq (c.seq d)

def program := find.seq templates
def ticks (m : ℕ) := price m+1+1+1+cost (width m)+1+(Compact.fee (width m)+1+Compact.fee m)

theorem run (pos : 0 < m) :
    program.Exec (Pair.input m 0) (output m pos) (ticks m) := (find_exec pos).seq (templates_exec pos)
end BitTape.FieldSearch
#print axioms BitTape.FieldSearch.run
