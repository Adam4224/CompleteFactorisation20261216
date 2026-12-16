module

public import BitTapeFairPacket
public import BitTapeLawPacket

@[expose] public section

/-! Transfer the finite raw failure count to the actual fair stream at
a fixed cursor. The trial uses the table order of the supplied pattern. -/
noncomputable section
namespace BitTape.Fair
open MeasureTheory
open BitZFair (law)
open BitTape.Law (Input seeds rawSeeds size)
open BitSparseCost (canonical)
open SparseFiniteSolver (events)
open SparseSolverField (Seed width)
open SparsePrintedIteration (Pattern)
open Packet (sample covers_write)
set_option synthInstance.maxSize 16000
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {R C : Type} [Fintype R] [Fintype C]
variable {A : Matrix R C (ZMod 2)} {k : ℕ}

theorem raw_probability {m n : ℕ} (p : ℕ) (E : Input m n k → Prop) :
    law.real (event p E) =
      (events (fun t => E ((Law.fair m n k).symm t))).card / (2:ℝ)^size m n k := by
  rw [Law.count _ E,probability,Nat.zero_add]
  rfl

theorem keyed (s : Seed k) (P : Pattern A) (h : ℕ) (w : Stream) (p : ℕ) :
    let m := Fintype.card R
    let n := Fintype.card C
    let t := sample 0 m n k w p
    let D := Packet.Keyed.program
    (Draw.compile D.rule D.done).Halts w
      (enter D.start (Block.fill D.Aux (Packet.Keyed.initial m n k h)) p)
      (enter D.done (Block.fill D.Aux (Packet.Keyed.result s P (seeds s P t) h)) (p+size m n k))
      (2*Packet.Keyed.price m n k h) := by
  intro m n t D
  have x := Packet.Keyed.paid s P h t p w ((covers_write w p t).mpr rfl)
  rw [Law.write_length] at x
  exact x

variable [DecidableEq R] [DecidableEq C]
variable (s : Seed (width (Fintype.card R))) (P : Pattern A) (i : R)
  (feasible : RetainedPivotMarkCore.Feasible A i)

def failed (p : ℕ) : Set Stream :=
  event p (fun t => (canonical s P i (seeds s P t)).reply=none)

omit [DecidableEq R] [DecidableEq C] in
theorem measurable_failed (p : ℕ) : MeasurableSet (failed s P i p) :=
  measurable_event p _

omit [DecidableEq R] [DecidableEq C] in
theorem failed_count (p : ℕ) :
    law.real (failed s P i p) =
      (events (fun t => (canonical s P i (rawSeeds s P t)).reply=none)).card /
        (2:ℝ)^size (Fintype.card R) (Fintype.card C) (width (Fintype.card R)) :=
  raw_probability p (fun t => (canonical s P i (seeds s P t)).reply=none)

include feasible in
theorem failure (p : ℕ) : (16*Fintype.card R:ℝ)*law.real (failed s P i p) ≤ 1 := by
  rw [failed_count,←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast Law.raw_failure s P i feasible

omit [DecidableEq R] [DecidableEq C] in
theorem failed_tail (p : ℕ) {S : Set Stream} (hs : MeasurableSet S) :
    let bits := size (Fintype.card R) (Fintype.card C) (width (Fintype.card R))
    law.real (failed s P i p ∩ drop (p+bits) ⁻¹' S) = law.real (failed s P i p) * law.real S := by
  have h := independent p (fun t => (canonical s P i (seeds s P t)).reply=none) hs
  rw [Nat.zero_add] at h
  exact h

end BitTape.Fair
#print axioms BitTape.Fair.keyed
#print axioms BitTape.Fair.failure
#print axioms BitTape.Fair.failed_tail
