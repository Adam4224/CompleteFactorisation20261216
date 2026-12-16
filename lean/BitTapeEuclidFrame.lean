module

public import BitTapeEuclidGate

@[expose] public section

namespace BitTape.Euclid
open SparseRecoveryCodec (Code PolyTape degree? natDegree plus times)
open SparseRecoveryEuclid (trim Row first second)
open SparseRecoveryDivision (divide)
open SparseBitField (seedWord)
open SparseSolverField (Seed)
open BitTape.Degree (tally peak)
open BitTape.Field (word poly literal)
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 12288
variable {k : ℕ}

abbrev L := List Cell
inductive Stack where
  | f | m | x | y | a | b | q | r | u | tmp | cnt | lead | flag
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.f,.m,.x,.y,.a,.b,.q,.r,.u,.tmp,.cnt,.lead,.flag},by intro i; cases i <;> simp⟩

structure Frame where
  f : L := []
  m : L := []
  x : L := []
  y : L := []
  a : L := []
  b : L := []
  q : L := []
  r : L := []
  u : L := []
  tmp : L := []
  cnt : L := []
  lead : L := []
  flag : L := []

def bank (v : Frame) : Store Stack Cell
  | .f => v.f
  | .m => v.m
  | .x => v.x
  | .y => v.y
  | .a => v.a
  | .b => v.b
  | .q => v.q
  | .r => v.r
  | .u => v.u
  | .tmp => v.tmp
  | .cnt => v.cnt
  | .lead => v.lead
  | .flag => v.flag

def set (v : Frame) (i : Stack) (x : L) : Frame :=
  match i with
  | .f => {v with f := x}
  | .m => {v with m := x}
  | .x => {v with x := x}
  | .y => {v with y := x}
  | .a => {v with a := x}
  | .b => {v with b := x}
  | .q => {v with q := x}
  | .r => {v with r := x}
  | .u => {v with u := x}
  | .tmp => {v with tmp := x}
  | .cnt => {v with cnt := x}
  | .lead => {v with lead := x}
  | .flag => {v with flag := x}

theorem read_set (v : Frame) (i : Stack) (x : L) : bank (set v i x) i=x := by
  cases i <;> rfl

theorem skip_set (v : Frame) {i j : Stack} (ne : j ≠ i) (x : L) :
    bank (set v i x) j=bank v j := by
  cases i <;> cases j <;> first | rfl | exact False.elim (ne rfl)

theorem clear (v : Frame) (i : Stack) :
    (Block.clear i).Exec (bank v) (bank (set v i [])) ((bank v i).length+2) :=
  Block.clear_exec i rfl (read_set _ _ _) (fun _ h => (skip_set _ h _).symm)

theorem move (v : Frame) (i j : Stack) (ne : i ≠ j) (empty : bank v j = []) :
    (Block.move i j ne).Exec (bank v) (bank (set (set v i []) j (bank v i)))
      (4*(bank v i).length+7) :=
  Block.move_exec i j ne rfl empty (by rw [skip_set _ ne,read_set]) (read_set _ _ _)
    (by intro t ti tj; rw [skip_set _ tj,skip_set _ ti])

def frame (f m x y a b : L) : Frame := {f,m,x,y,a,b}

noncomputable def rows (s : Seed k) (m : ℕ) (x y : SparseRecoveryEuclid.Row k) : Frame :=
  frame (literal (seedWord s)) (tally m) (poly x.rem) (poly y.rem) (poly x.den) (poly y.den)

noncomputable def live (s : Seed k) (m : ℕ) (x y : SparseRecoveryEuclid.Row k) : Frame :=
  {rows s m x y with flag := Gate.flag m y.rem}

def gateLink : Link Gate.Stack Stack where
  toSlot
    | .count => some .cnt
    | .limit => some .m
    | .save => some .tmp
    | .flag => some .flag
  fromSlot
    | .cnt => some (.count)
    | .m => some (.limit)
    | .tmp => some (.save)
    | .flag => some (.flag)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def gate := gateLink.call Gate.rule .test .done Gate.stopped

theorem gate_run (f x y a b : L) (m : ℕ) (mp : 0<m) (p : PolyTape k) :
    gate.Exec (bank {frame f (tally m) x y a b with cnt := tally (trim p).length})
      (bank {frame f (tally m) x y a b with flag := Gate.flag m p}) (2*m+p.length+2) := by
  apply gateLink.invoke Gate.stopped (Gate.run m mp p)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

theorem peak_bound (p : PolyTape k) : (peak p).length ≤ k+1 := by
  unfold peak
  split <;> simp

end BitTape.Euclid
#print axioms BitTape.Euclid.gate_run
