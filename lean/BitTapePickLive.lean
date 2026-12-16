module

public import BitTapePickMovement

@[expose] public section

/-! Specialization of the physical states and fair-stream law to the
actual assembled support pattern. The chosen mark is any valid row. -/
noncomputable section
namespace BitTape.Pick.Live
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
set_option maxHeartbeats 450000
set_option maxRecDepth 25000
set_option synthInstance.maxSize 50000
variable {m n k N : ℕ}

open Content (body)
open SparseSolverField (Seed width)
open BitZFair (law)
open MeasureTheory

variable (x : Call k N) (s : Seed (width (Fintype.card (Fin x.rows)))) (i : Fin x.rows)
variable (xs : Stage.Log N)

def physicalStart (p : ℕ) := Join.fromInput s (actual x) i x.archive (body x.archive) xs p
def physicalStop (clock p : ℕ) (r : Stream) :=
  Join.stoppedState s (actual x) i x.archive (body x.archive) xs clock p r

def answer (p : ℕ) (r : Stream) := Pipeline.reply s (actual x) i p r

def failed (p : ℕ) := Join.failed s (actual x) i x.archive (body x.archive) xs p

theorem fits (fit : ∀ a∈xs, a.1 < raw k N) : ∀ a∈xs,a.1<2^Stage.width x.archive :=
  fun a h=>(fit a h).trans_le (Chrono.Scalar.capacity (count x.archive) (raw k N)).2

variable (order : (xs.map Prod.fst).Pairwise (·<·)) (fit : ∀ a∈xs, a.1 < raw k N)
include order fit

theorem physical (clock p : ℕ) (r : Stream) :
    let v := physicalStop x s i xs clock p r
    let ans := answer x s i p r
    let o := (BitPublicFinalClock.selectRun clock (ids x.archive ans) xs).1
    Join.machine.Halts r (physicalStart x s i xs p) v (budget x xs.length) ∧
      v.cursor = p+(3*x.rows+x.chart.1)*width x.rows ∧
      (v.tapes Join.statusPort).head = some (.bit ans.isSome) ∧
      v.tapes (Join.port .rows) = load (bodies (body x.archive) (selected x.archive ans)) ∧
      v.tapes (Join.port .scalars) = load (Stage.scalarWords o) ∧
      v.tapes (Join.port .ok) = load (Stage.success o) := by
  intro v ans o
  have h := Join.physical s (actual x) i x.archive (body x.archive) xs clock order (fits x xs fit) p r
  refine ⟨h.1,?_,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩
  exact h.2.1.trans (by simp only [Fintype.card_fin])

theorem failure (feasible : RetainedPivotMarkCore.Feasible (matrix x.chart.2) i) (p : ℕ) :
    (16*x.rows:ℝ) * law.real (failed x s i xs p) ≤ 1 := by
  have h := Join.failure s (actual x) i x.archive (body x.archive) xs order (fits x xs fit) feasible p
  rw [Fintype.card_fin] at h
  exact h

theorem tail (p : ℕ) {S : Set Stream} (hs : MeasurableSet S) :
    law.real (failed x s i xs p ∩ Fair.drop (p+(3*x.rows+x.chart.1)*width x.rows) ⁻¹' S) =
      law.real (failed x s i xs p) * law.real S := by
  have h := Join.tail s (actual x) i x.archive (body x.archive) xs order (fits x xs fit) p hs
  unfold Law.size at h
  simp only [Fintype.card_fin] at h
  exact h

end BitTape.Pick.Live
#print axioms BitTape.Pick.Live.physical
#print axioms BitTape.Pick.Live.failure
#print axioms BitTape.Pick.Live.tail
