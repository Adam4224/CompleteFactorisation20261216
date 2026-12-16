module

public import BitTapeDegree
public import BitTapeFieldInverse
public import BitTapeFieldScale
public import BitTapeMove

@[expose] public section

namespace BitTape.PolyNorm
open SparseRecoveryCodec (Code PolyTape degree? natDegree scale inverseCode)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open BitTape.Field (literal poly word)
set_option autoImplicit false
set_option maxRecDepth 28000
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 5600000
variable {k : ℕ}

open SparseRecoveryEuclid (trim normalize)
open BitTape.Degree (peak tally)

abbrev L := List Cell

inductive Stack where
  | f | a | dst | lead | inv | size | trimmed
  deriving DecidableEq
instance : Fintype Stack :=
  ⟨{.f,.a,.dst,.lead,.inv,.size,.trimmed},by intro i; cases i <;> simp⟩

def bank (f a d x y n t : L) : Store Stack Cell
  | .f => f
  | .a => a
  | .dst => d
  | .lead => x
  | .inv => y
  | .size => n
  | .trimmed => t

def setup (f a d : L) := bank f a d [] [] [] []

def scanLink : Link Degree.Stack Stack where
  toSlot
    | .src => some .a
    | .size => some .size
    | .trimmed => some .trimmed
    | .lead => some .lead
    | _ => none
  fromSlot
    | .a => some (.src)
    | .size => some (.size)
    | .trimmed => some (.trimmed)
    | .lead => some (.lead)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def invLink : Link FieldInverse.Stack Stack where
  toSlot
    | some (some .literal) => some .f
    | some none => some .lead
    | some (some .dst) => some .inv
    | _ => none
  fromSlot
    | .f => some (some (some .literal))
    | .lead => some (some none)
    | .inv => some (some (some .dst))
    | _ => none
  forward := by
    rintro (_|(_|i)) j h
    · cases h
    · cases h; rfl
    · cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def scaleLink : Link FieldScale.Stack Stack where
  toSlot
    | .inl .literal => some .f
    | .inl .left => some .inv
    | .inr .src => some .a
    | .inr .dst => some .dst
    | _ => none
  fromSlot
    | .f => some (.inl .literal)
    | .inv => some (.inl .left)
    | .a => some (.inr .src)
    | .dst => some (.inr .dst)
    | _ => none
  forward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl


def scan := scanLink.call Degree.rule Degree.start Degree.done Degree.stopped
def invert := invLink.call FieldInverse.rule FieldInverse.start FieldInverse.done FieldInverse.stopped
def multiply := scaleLink.call FieldScale.rule FieldScale.start FieldScale.done FieldScale.stopped

def inspect := (scan.seq (Block.clear .size)).seq (Block.clear .trimmed)
def finish := ((invert.seq multiply).seq (Block.clear .lead)).seq (Block.clear .inv)
def program := inspect.seq (finish.loop .lead)

theorem scan_run (f : L) (a : PolyTape k) :
    scan.Exec (setup f (poly a) [])
      (bank f (poly a) [] (peak a) [] (tally (trim a).length) (poly (trim a)))
      (Degree.price k a.length) := by
  apply scanLink.invoke Degree.stopped (Degree.run a)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

theorem invert_run (s : Seed k) (pos : 0<k) (a : L) (x : Code k) :
    let f := seedWord s
    invert.Exec (bank (literal f) a [] (word x) [] [] [])
      (bank (literal f) a [] (word x) (word (inverseCode f x)) [] []) (FieldInverse.price k) := by
  intro f
  apply invLink.invoke FieldInverse.stopped (FieldInverse.run s pos x)
  · rintro (_|(_|i))
    · rfl
    · rfl
    · cases i <;> rfl
  · rintro (_|(_|i))
    · rfl
    · rfl
    · cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

theorem multiply_run (s : Seed k) (a : PolyTape k) (x : L) (y : Code k) :
    let f := seedWord s
    multiply.Exec (bank (literal f) (poly a) [] x (word y) [] [])
      (bank (literal f) (poly a) (poly (scale f y a)) x (word y) [] [])
      (FieldScale.price k a.length) := by
  intro f
  apply scaleLink.invoke FieldScale.stopped (FieldScale.run s y a)
  · rintro (i|i) <;> cases i <;> rfl
  · rintro (i|i) <;> cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

end BitTape.PolyNorm
#print axioms BitTape.PolyNorm.invert_run
