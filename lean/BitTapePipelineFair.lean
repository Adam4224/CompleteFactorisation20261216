module

public import BitTapePipelineRead

@[expose] public section

/-! The event is defined on the machine state after the explicit
budget. Stopping is absorbing, so the status agrees with the first
halt even when the machine stopped before the budget. -/
noncomputable section
namespace BitTape.Pipeline
open BitZFair (law)
open MeasureTheory
open SparsePrintedIteration (Pattern)
open SparseFiniteSolver (Seeds execute)
open SparseSolverField (Seed width)
open SparseSequentialProducts (coordinates)
open BitSparseCost (front canonical)
open BitTape.Pass (weight)
open BitTape.Site (keyWidth key_fit)
set_option maxRecDepth 35000
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 100000
variable {R C : Type} [Fintype R] [Fintype C] {A : Matrix R C (ZMod 2)}
variable (s : Seed (width (Fintype.card R))) (P : Pattern A) (i : R)

def negative {I Q : Type} (M : Machine I Cell Q) (x : State I Cell Q) (n : ℕ) (j : I) :
    Set Stream := {r | (((M.next r)^[n] x).tapes j).head = some (.bit false)}

theorem negative_iff {I Q : Type} {M : Machine I Cell Q} {x y : State I Cell Q}
    {r : Stream} {n : ℕ} {j : I} (h : M.Halts r x y n) {z : Solve.Answer}
    (head : (y.tapes j).head = some (.bit z.isSome)) :
    r ∈ negative M x n j ↔ z=none := by
  change (((M.next r)^[n] x).tapes j).head = some (.bit false) ↔ _
  rw [h.at_cap,head]
  cases z <;> simp

def failed (p : ℕ) : Set Stream :=
  negative machine (fromInput s P i p) (time P) statusPort

theorem failed_eq (p : ℕ) : failed s P i p = Fair.failed s P i p := by
  apply Set.ext
  intro r
  have h := physical s P i p r
  exact negative_iff h.1 h.2.2.1

theorem tail (p : ℕ) {S : Set Stream} (hs : MeasurableSet S) :
    let bits := Law.size (Fintype.card R) (Fintype.card C) (width (Fintype.card R))
    law.real (failed s P i p ∩ Fair.drop (p+bits) ⁻¹' S) =
      law.real (failed s P i p) * law.real S := by
  rw [failed_eq]
  exact Fair.failed_tail s P i p hs

variable [DecidableEq R] [DecidableEq C]
theorem sound (p : ℕ) (r : Stream) (rows : List (ℕ × ZMod 2))
    (hit : reply s P i p r = some rows) :
    ∃ x : R → ZMod 2, x i=1 ∧ A.transpose.mulVec x=0 ∧
      rows=coordinates (x ∘ P.rowOrder.symm) := by
  let t := sample s P p r
  unfold reply at hit
  rw [BitSparseCost.canonical_value s (positive i) P i t] at hit
  cases h : execute A s.basis i t with
  | none => rw [h] at hit; contradiction
  | some x =>
    rw [h,Option.map_some] at hit
    have g := SparseBinaryKrylov.trial_sound A s.basis i t.1.1 t.1.2 t.2.1 t.2.2 x h
    exact ⟨x,g.1,g.2,(Option.some.inj hit).symm⟩

theorem failure (feasible : RetainedPivotMarkCore.Feasible A i) (p : ℕ) :
    (16*Fintype.card R:ℝ) * law.real (failed s P i p) ≤ 1 := by
  rw [failed_eq]
  exact Fair.failure s P i feasible p

end BitTape.Pipeline
#print axioms BitTape.Pipeline.sound
#print axioms BitTape.Pipeline.failure
#print axioms BitTape.Pipeline.tail
