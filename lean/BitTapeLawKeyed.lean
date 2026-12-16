module

public import BitTapeLaw
public import BitTapeMove
public import BitTapeDrawBlock

@[expose] public section

/-! The four input vectors occupy separate public tapes. The raw
version of v is transient and is cleared before the caller resumes. -/
noncomputable section
namespace BitTape.Packet.Keyed
open SparseSolverField (Seed width)
open SparsePrintedIteration (Pattern)
open SparseFiniteSolver (Seeds events)
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code)
open BitSparseIndexed (keyed tabulate)
open BitTape.Law (Input seeds)
open BitTape.Pass (vector)
open BitTape.Field (poly)
open BitTape.Sparse (rowInput colInput)
open LiteralSparseFair (Raw)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 14000
variable {R C : Type} [Fintype R] [Fintype C]
variable {A : Matrix R C (ZMod 2)} {k : ℕ}

abbrev Tape := List Cell

inductive Stack where
  | m | n | k | key | d | e | v | u | plain
  deriving DecidableEq

instance : Fintype Stack := ⟨{.m,.n,.k,.key,.d,.e,.v,.u,.plain},by intro i;cases i <;> simp⟩

def bank (m n k : ℕ) (key d e v u plain : Tape) : Store Stack Cell
  | .m => List.replicate m .mark
  | .n => List.replicate n .mark
  | .k => List.replicate k .mark
  | .key => key
  | .d => d
  | .e => e
  | .v => v
  | .u => u
  | .plain => plain

def setup (m n k : ℕ) (key d e v u : Tape) := bank m n k key d e v u []
def initial (m n k w : ℕ) := setup m n k (bits (List.replicate w false)) [] [] [] []

def result (s : Seed k) (P : Pattern A) (a : Seeds R C s.Scalar) (w : ℕ) :=
  setup (Fintype.card R) (Fintype.card C) k []
    (Column.source (keyed (rowInput s P a.1.1)))
    (Column.source (keyed (colInput s P a.1.2)))
    (vector w (rowInput s P a.2.1))
    (Column.source (keyed (rowInput s P a.2.2)))

def loaded {m n : ℕ} (w : ℕ) (t : Input m n k) :=
  bank m n k (bits (List.replicate w false))
    (poly (List.ofFn t.2.1.1)) (poly (List.ofFn t.2.1.2)) []
    (poly (List.ofFn t.2.2.2)) (poly (List.ofFn t.2.2.1))

def keyLink : Link Key.Stack Stack where
  toSlot
    | .key => some .key
    | .src => some .plain
    | .dst => some .v
    | _ => none
  fromSlot
    | .key => some (.key)
    | .plain => some (.src)
    | .v => some (.dst)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl


def index := keyLink.call Key.rule Key.start Key.done Key.stopped

def finish := index.seq (Block.clear .plain)

def indexPrice (m k w : ℕ) := Key.price w k m+1+(m*(k+1)+2)

theorem finish_run (s : Seed k) (P : Pattern A) (w : ℕ) (t : Input (Fintype.card R) (Fintype.card C) k) :
    finish.Exec (loaded w t) (result s P (seeds s P t) w) (indexPrice (Fintype.card R) k w) := by
  let a := seeds s P t
  let d := Column.source (keyed (rowInput s P a.1.1))
  let e := Column.source (keyed (colInput s P a.1.2))
  let u := Column.source (keyed (rowInput s P a.2.2))
  let x := rowInput s P a.2.1
  let v := poly (List.ofFn x.get)
  let mid := bank (Fintype.card R) (Fintype.card C) k [] d e (vector w x) u v
  have h : index.Exec (loaded w t) mid (Key.price w k (Fintype.card R)) := by
    rw [loaded,Law.d_eq s P t,Law.e_eq s P t,Law.v_eq s P t,Law.u_eq s P t]
    apply keyLink.invoke Key.stopped (Key.run w x)
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro j h; cases j <;> first | rfl | cases h
  have g : (Block.clear .plain).Exec mid (result s P a w) (v.length+2) :=
    Block.clear_exec _ rfl rfl (by intro i ne; cases i <;> first | rfl | contradiction)
  rw [show v.length = Fintype.card R*(k+1) by simp [v]] at g
  exact h.seq g

end BitTape.Packet.Keyed
#print axioms BitTape.Packet.Keyed.finish_run
