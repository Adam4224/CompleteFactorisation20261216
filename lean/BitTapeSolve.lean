module

public import BitTapeEuclid
public import BitTapePolyShape
public import BitTapeSweep
public import BitTapeAdvance

@[expose] public section

/-! The post-observation part of a sparse trial. The static tapes
survive both the successful and rejected branches. -/
namespace BitTape.Solve
open SparseRecoveryCodec (Code PolyTape)
open SparseRecoveryEuclid (trim recover)
open SparseSequentialEvaluation (shape)
open SparseSupportTranspose (Table)
open SparseBitField (seedWord)
open SparseSolverField (Seed)
open BitTape.Field (word poly literal)
open BitTape.Pass (vector weight zeroRows)
open BitSparseIndexed (replay)
set_option maxHeartbeats 5600000
set_option maxRecDepth 30000
set_option synthInstance.maxSize 100000
variable {m n k w : ℕ}

abbrev L := List Cell
inductive Stack where
  | fe | fz | fd | be | bz | bd | f | binaryZero | query | x | reads | p | tail | flag | status | ans
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.fe,.fz,.fd,.be,.bz,.bd,.f,.binaryZero,.query,.x,.reads,.p,.tail,.flag,.status,.ans},by intro i; cases i <;> simp⟩

structure Fixed where
  table : Advance.Prepared
  f : L
  binaryZero : L
  query : L

structure Data where
  x : L := []
  reads : L := []
  p : L := []
  tail : L := []
  flag : L := []
  status : L := []
  ans : L := []

def bank (r : Fixed) (v : Data) : Store Stack Cell
  | .fe => r.table.fe
  | .fz => r.table.fz
  | .fd => r.table.fd
  | .be => r.table.be
  | .bz => r.table.bz
  | .bd => r.table.bd
  | .f => r.f
  | .binaryZero => r.binaryZero
  | .query => r.query
  | .x => v.x
  | .reads => v.reads
  | .p => v.p
  | .tail => v.tail
  | .flag => v.flag
  | .status => v.status
  | .ans => v.ans

def keep : Stack → Bool
  | .x | .reads | .p | .tail | .flag => false
  | _ => true

theorem retain (r : Fixed) (v : Data) :
    Sweep.retain keep (bank r v) = bank r {status := v.status, ans := v.ans} := by
  funext i; cases i <;> rfl

def recLink : Link Euclid.Stack Stack where
  toSlot
    | .f => some .f
    | .r => some .reads
    | .q => some .p
    | _ => none
  fromSlot
    | .f => some (.f)
    | .reads => some (.r)
    | .p => some (.q)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def shapeLink : Link PolyShape.Stack Stack where
  toSlot
    | .p => some .p
    | .dst => some .tail
    | .flag => some .flag
    | _ => none
  fromSlot
    | .p => some (.p)
    | .tail => some (.dst)
    | .flag => some (.flag)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def extract := recLink.subcall Euclid.program
def inspect := shapeLink.subcall PolyShape.program
def prepare := extract.seq inspect

def opened (x : L) (p : PolyTape k) : Data :=
  { x, p := poly p, tail := poly (trim p.tail), flag := PolyShape.flag p }

def prepPrice (k m : ℕ) := Euclid.price k m+1+PolyShape.price k (2*m+1)

theorem prepare_run (r : Fixed) (x : L) (s : Seed k) (hf : r.f = literal (seedWord s))
    (kp : 0<k) (mp : 0<m) (vs : PolyTape k) (len : vs.length=2*m) :
    ∃ p, recover (seedWord s) m vs = some p ∧ p.length ≤ 2*m+1 ∧
      prepare.Exec (bank r {x, reads := poly vs}) (bank r (opened x p)) (prepPrice k m) := by
  obtain ⟨p,e,l,h⟩ := Euclid.run s kp m mp vs len
  let v : Data := {x,p := poly p}
  have a : extract.Exec (bank r {x, reads := poly vs}) (bank r v) (Euclid.price k m) := by
    apply recLink.subrun h
    · intro i; cases i <;> first | rfl | exact hf.symm
    · intro i; cases i <;> first | rfl | exact hf.symm
    · intro j t; cases j <;> first | rfl | cases t
  have b : inspect.Exec (bank r v) (bank r (opened x p)) (PolyShape.price k p.length) := by
    apply shapeLink.subrun (PolyShape.run p)
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro j t; cases j <;> first | rfl | cases t
  refine ⟨p,e,l,(a.seq b).mono ?_⟩
  unfold prepPrice PolyShape.price
  gcongr

end BitTape.Solve
#print axioms BitTape.Solve.prepare_run
