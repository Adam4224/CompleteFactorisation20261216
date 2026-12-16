module

public import BitTapePickStage
public import BitTapePipelineRun
public import BitTapeDrawSubcall

@[expose] public section

/-! Public ports of the composed sampled trial. The answer and status
slots are the actual output slots of Pipeline. The caller supplies the
private metadata and chronological log, read-only on exit. -/
namespace BitTape.Pick.Join
open NativeMixedLedger (Archive)
open BitTape.Pick.Stage (Log)
open SparseSolverField (Seed)
open SparsePrintedIteration (Pattern)
open SparseFiniteSolver (Seeds)
open BitSparseCost (front canonical)
open BitTape.Pass (weight)
open BitTape.Law (Input seeds)
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 100000
variable {R C : Type} [Fintype R] [Fintype C] {M : Matrix R C (ZMod 2)}
variable {raw k N d w : ℕ}


inductive Extra where
  | data | rows | key | log | scalars | ok
  deriving DecidableEq
instance : Fintype Extra :=
  ⟨{.data,.rows,.key,.log,.scalars,.ok},by intro i;cases i <;> simp⟩

abbrev Stack := Pipeline.Stack ⊕ Extra

def bank (v : Store Pipeline.Stack Cell) (data rows key log scalars ok : L) : Store Stack Cell
  | .inl i => v i
  | .inr .data => data
  | .inr .rows => rows
  | .inr .key => key
  | .inr .log => log
  | .inr .scalars => scalars
  | .inr .ok => ok

def sampleLink : Link Pipeline.Stack Stack where
  toSlot i := some (.inl i)
  fromSlot
    | .inl i => some i
    | .inr _ => none
  forward := by intro i j h;cases h;rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

def stageLink : Link Stage.Stack Stack where
  toSlot
    | .inl .answer => some (.inl (.inl (.inr .ans)))
    | .inl .status => some (.inl (.inl (.inr .status)))
    | .inl .data => some (.inr .data)
    | .inl .rows => some (.inr .rows)
    | .inl .ids => none
    | .inr .key => some (.inr .key)
    | .inr .log => some (.inr .log)
    | .inr .scalars => some (.inr .scalars)
    | .inr .ok => some (.inr .ok)
  fromSlot
    | .inl (.inl (.inr .ans)) => some (.inl .answer)
    | .inl (.inl (.inr .status)) => some (.inl .status)
    | .inr .data => some (.inl .data)
    | .inr .rows => some (.inl .rows)
    | .inr .key => some (.inr .key)
    | .inr .log => some (.inr .log)
    | .inr .scalars => some (.inr .scalars)
    | .inr .ok => some (.inr .ok)
    | _ => none
  forward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl
  backward := by
    rintro (((j|j)|j)|j) i h
    · contradiction
    · cases j <;> cases h <;> rfl
    · contradiction
    · cases j <;> cases h <;> rfl

def sample := sampleLink.drawSub Pipeline.program
def stage := stageLink.subcall Stage.program
def program := sample.seq stage.draw

def purged (v : Store Pipeline.Stack Cell) : Store Pipeline.Stack Cell
  | .inl (.inr .ans) => []
  | i => v i

variable (s : Seed d) (P : Pattern M) (i : R)
variable (A : Archive raw k) (f : A.Row → List Bool) (xs : Log N)

def mount (v : Store Pipeline.Stack Cell) :=
  bank v (source (Stage.width A) A f) [] (Tickets.template (Stage.width A))
    (Chrono.Scalar.table (Stage.width A) xs) [] []

noncomputable def initial (w : ℕ) := mount A f xs (Pipeline.initial s P i w)

noncomputable def result (w clock : ℕ) (t : Seeds R C s.Scalar) :=
  let ans := (canonical s P i t).reply
  let o := (BitPublicFinalClock.selectRun clock (ids A ans) xs).1
  bank (purged (Pipeline.after s P i t w)) (source (Stage.width A) A f)
    (bodies f (selected A ans)) [] (Chrono.Scalar.table (Stage.width A) xs)
    (Stage.scalarWords o) (Stage.success o)

theorem sample_run (pos : 0<d) (hm : Fintype.card R≤2^w) (hn : Fintype.card C≤2^w)
    (v : Input (Fintype.card R) (Fintype.card C) d) :
    sample.Exec (initial s P i A f xs w) (mount A f xs (Pipeline.after s P i (seeds s P v) w))
      (LiteralSparsePacket.write v) (Pipeline.ticks (weight (front P)) (Fintype.card R) (Fintype.card C) w d) := by
  apply sampleLink.drawRun (Pipeline.run s P i pos hm hn v)
  · intro j; rfl
  · intro j; rfl
  · rintro (j|j) h
    · contradiction
    · cases j <;> rfl

theorem stage_run (w clock : ℕ) (t : Seeds R C s.Scalar)
    (order : (xs.map Prod.fst).Pairwise (·<·)) (fit : ∀ x∈xs,x.1<2^Stage.width A) :
    stage.Exec (mount A f xs (Pipeline.after s P i t w)) (result s P i A f xs w clock t)
      (Stage.ticks A f xs w (canonical s P i t).reply) := by
  apply stageLink.subrun (Stage.run A f xs w clock (canonical s P i t).reply order fit)
  · rintro (j|j) <;> cases j <;> rfl
  · rintro (j|j) <;> cases j <;> rfl
  · rintro (((j|j)|j)|j) h
    · rfl
    · cases j <;> first | rfl | cases h
    · rfl
    · cases j <;> cases h

end BitTape.Pick.Join
#print axioms BitTape.Pick.Join.stage_run
