module

public import BitTapePickLive
public import BitTapePickFoldRun
public import BitTapePickSufficient

@[expose] public section

/-! Append the scalar product directly to the sampled trial and
archive selectors. The selected record words remain on their tape. -/
noncomputable section
namespace BitTape.Pick.Finish
open BitYBackend (Call Final Rate Cost)
open BitSparseResidentLayout (archiveFlags archiveSupports)
open BitSparseLiveReserve (Mounted fromSupports)
open BitSparseCost (front back)
open SparseSupportTranspose (Table columns)
open SparseSequentialProducts (edges)
open SparsePrintedIteration (Pattern)
open NativeMixedLedger (Archive)
open LateAuxiliarySchedule (base)
open BitPrivateInitializedSlot (raw)
open BitTape.Pass (weight)
open _root_.Filter
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 25000
set_option synthInstance.maxSize 100000
variable {k N : ℕ}
open Live (actual answer budget)
open Content (body)
open BitTape.Site (keyWidth key_fit)
open Scalar (num)
open SparseSolverField (Seed width)
open BitPublicFinalClock (foldRun selectRun)
open BitTape.Law (Input seeds)

variable (x : Call k N) (s : Seed (width (Fintype.card (Fin x.rows)))) (i : Fin x.rows)
variable (xs : Stage.Log N)

inductive Extra where
  | base | modulus | product
  deriving DecidableEq

instance : Fintype Extra := ⟨{.base,.modulus,.product},by intro i;cases i <;> simp⟩

abbrev Stack := Join.Stack ⊕ Extra

def joinLink : Link Join.Stack Stack where
  toSlot i := some (.inl i)
  fromSlot
    | .inl i => some i
    | .inr _ => none
  forward := by intro i j h;cases h;rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

def foldLink : Link Fold.Stack Stack where
  toSlot
    | .base => some (.inr .base)
    | .modulus => some (.inr .modulus)
    | .src => some (.inl (.inr .scalars))
    | .acc => some (.inr .product)
  fromSlot
    | .inr .base => some .base
    | .inr .modulus => some .modulus
    | .inl (.inr .scalars) => some .src
    | .inr .product => some .acc
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by
    rintro ((j|j)|j) i h
    · contradiction
    · cases j <;> cases h; rfl
    · cases j <;> cases h <;> rfl

def trial := joinLink.drawSub Join.program
def fold := foldLink.subcall Fold.program
def program := trial.seq fold.draw
def machine := Draw.compile program.rule program.done

def bank (v : Store Join.Stack Cell) (N start : ℕ) (out : L) : Store Stack Cell
  | .inl i => v i
  | .inr .base => num N.size (start%N)
  | .inr .modulus => num N.size N
  | .inr .product => out

def clear (v : Store Join.Stack Cell) : Store Join.Stack Cell
  | .inr .scalars => []
  | i => v i

abbrev m := Fintype.card (Fin x.rows)
abbrev n := Fintype.card (Fin x.chart.1)
abbrev packet := Input (m x) (n x) (width (m x))
abbrev sample := SparseFiniteSolver.Seeds (Fin x.rows) (Fin x.chart.1) s.Scalar
def prior := Join.ticks (weight (front (actual x))) (m x) (n x) (keyWidth (m x) (n x))
  (width (m x)) (Stage.width x.archive) (count x.archive) xs.length
  (source (Stage.width x.archive) x.archive (body x.archive)).length N.size

def initial (start : ℕ) :=
  bank (Join.initial s (actual x) i x.archive (body x.archive) xs (keyWidth (m x) (n x))) N start []

def pending (clock : ℕ) (t : sample x s) :=
  Join.result s (actual x) i x.archive (body x.archive) xs (keyWidth (m x) (n x)) clock t

def finish (clock start : ℕ) (ans : Answer) :=
  (foldRun clock start (ids x.archive ans) xs).1

def result (clock start : ℕ) (t : sample x s) :=
  bank (clear (pending x s i xs clock t)) N start
    (num N.size ((finish x xs clock start (BitSparseCost.canonical s (actual x) i t).reply).getD 1).val)

def steps := prior x xs + 1 + Fold.steps N x.rows
def time := budget x xs.length + 2 + 2*Fold.steps N x.rows

theorem price_eq : 2*steps x xs = time x xs := by
  rw [steps,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  rfl

theorem trial_run (start clock : ℕ) (v : packet x)
    (order : (xs.map Prod.fst).Pairwise (·<·)) (fit : ∀ a∈xs, a.1 < raw k N) :
    trial.Exec (initial x s i xs start)
      (bank (pending x s i xs clock (seeds s (actual x) v)) N start [])
      (LiteralSparsePacket.write v) (prior x xs) := by
  apply joinLink.drawRun (Join.run s (actual x) i x.archive (body x.archive) xs clock
    (Pipeline.positive i) (key_fit _ _).1 (key_fit _ _).2 v order (Live.fits x xs fit))
  · intro j;rfl
  · intro j;rfl
  · rintro (j|j) h
    · contradiction
    · cases j <;> rfl

theorem fold_run (big : 1<N) (clock start : ℕ) (t : sample x s) :
    fold.Exec (bank (pending x s i xs clock t) N start []) (result x s i xs clock start t)
      (Fold.steps N x.rows) := by
  let ans := (BitSparseCost.canonical s (actual x) i t).reply
  have h := (Fold.selected big clock start (ids x.archive ans) xs).2
  apply foldLink.subrun (h.mono (Fold.steps_mono (ids_le x.archive ans)))
  · intro j;cases j <;> rfl
  · intro j;cases j <;> rfl
  · rintro ((j|j)|j) h
    · rfl
    · cases j <;> first | rfl | cases h
    · cases j <;> cases h

theorem run (big : 1<N) (clock start : ℕ) (v : packet x)
    (order : (xs.map Prod.fst).Pairwise (·<·)) (fit : ∀ a∈xs, a.1 < raw k N) :
    program.Exec (initial x s i xs start) (result x s i xs clock start (seeds s (actual x) v))
      (LiteralSparsePacket.write v) (steps x xs) := by
  have h := (trial_run x s i xs start clock v order fit).seq
    (fold_run x s i xs big clock start (seeds s (actual x) v)).draw
  rwa [List.append_nil] at h

end BitTape.Pick.Finish
#print axioms BitTape.Pick.Finish.run
