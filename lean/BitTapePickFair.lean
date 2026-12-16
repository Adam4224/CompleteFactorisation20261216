module

public import BitTapePickRate
public import BitTapePipelineFair

@[expose] public section

/-! Endpoints of the actual finite control after a joint sampled
trial and two deterministic filters. The two status cells are distinct.
Only the solver's negative answer participates in the sparse trial law. -/
noncomputable section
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

open SparseSolverField (width)
open BitTape.Site (keyWidth key_fit)

variable (s : Seed (width (Fintype.card R))) (P : Pattern M) (i : R)
variable (A : Archive raw k) (f : A.Row → List Bool) (xs : Log N)


def time := cost (weight (front P)) (Fintype.card R) (Fintype.card C)
  (count A) raw xs.length (source (Stage.width A) A f).length N.size

def fromInput (p : ℕ) :=
  enter program.start (Block.fill program.Aux
    (initial s P i A f xs (keyWidth (Fintype.card R) (Fintype.card C)))) p

def stoppedState (clock p : ℕ) (r : Stream) :=
  enter program.done (Block.fill program.Aux (result s P i A f xs
    (keyWidth (Fintype.card R) (Fintype.card C)) clock (Pipeline.sample s P p r)))
    (p+Law.size (Fintype.card R) (Fintype.card C) (width (Fintype.card R)))

def statusPort : Stack ⊕ program.Aux := .inl (.inl (.inl (.inr .status)))
def port (j : Extra) : Stack ⊕ program.Aux := .inl (.inr j)

theorem physical (clock : ℕ) (order : (xs.map Prod.fst).Pairwise (·<·))
    (fit : ∀ x∈xs,x.1<2^Stage.width A) (p : ℕ) (r : Stream) :
    let m := Fintype.card R
    let n := Fintype.card C
    let v := stoppedState s P i A f xs clock p r
    let ans := Pipeline.reply s P i p r
    let o := (BitPublicFinalClock.selectRun clock (ids A ans) xs).1
    machine.Halts r (fromInput s P i A f xs p) v (time P A f xs) ∧
      v.cursor = p+(3*m+n)*width m ∧
      (v.tapes statusPort).head = some (.bit ans.isSome) ∧
      v.tapes (port .rows) = load (bodies f (selected A ans)) ∧
      v.tapes (port .scalars) = load (Stage.scalarWords o) ∧
      v.tapes (port .ok) = load (Stage.success o) ∧
      v.tapes (port .data) = load (source (Stage.width A) A f) ∧
      v.tapes (port .log) = load (Chrono.Scalar.table (Stage.width A) xs) := by
  intro m n v ans o
  have h := halts s P i A f xs clock (Pipeline.positive i)
    (key_fit _ _).1 (key_fit _ _).2 order fit p r
  exact ⟨h,rfl,load_head [Cell.bit ans.isSome],rfl,rfl,rfl,rfl,rfl⟩

def failed (p : ℕ) : Set Stream :=
  Pipeline.negative machine (fromInput s P i A f xs p) (time P A f xs) statusPort

variable (order : (xs.map Prod.fst).Pairwise (·<·)) (fit : ∀ x∈xs,x.1<2^Stage.width A)
include order fit

theorem failed_eq (p : ℕ) : failed s P i A f xs p = Fair.failed s P i p := by
  apply Set.ext
  intro r
  have h := physical s P i A f xs 0 order fit p r
  exact Pipeline.negative_iff h.1 h.2.2.1

open BitZFair (law)
open MeasureTheory

theorem tail (p : ℕ) {S : Set Stream} (hs : MeasurableSet S) :
    let bits := Law.size (Fintype.card R) (Fintype.card C) (width (Fintype.card R))
    law.real (failed s P i A f xs p ∩ Fair.drop (p+bits) ⁻¹' S) =
      law.real (failed s P i A f xs p) * law.real S := by
  rw [failed_eq s P i A f xs order fit]
  exact Fair.failed_tail s P i p hs

theorem failure [DecidableEq R] [DecidableEq C]
    (feasible : RetainedPivotMarkCore.Feasible M i) (p : ℕ) :
    (16*Fintype.card R:ℝ) * law.real (failed s P i A f xs p) ≤ 1 := by
  rw [failed_eq s P i A f xs order fit]
  exact Fair.failure s P i feasible p

end BitTape.Pick.Join
#print axioms BitTape.Pick.Join.physical
#print axioms BitTape.Pick.Join.tail
#print axioms BitTape.Pick.Join.failure
