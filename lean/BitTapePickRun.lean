module

public import BitTapePickJoin

@[expose] public section

/-! One sample-independent deadline for the composed program. -/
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


variable (s : Seed d) (P : Pattern M) (i : R)
variable (A : Archive raw k) (f : A.Row → List Bool) (xs : Log N)

def ticks (a m n w d W r l cells b : ℕ) :=
  Pipeline.ticks a m n w d+1+Stage.cost w W m r l cells b

theorem reply_le (pos : 0<d) (t : Seeds R C s.Scalar) :
    ((canonical s P i t).reply.getD []).length ≤ Fintype.card R := by
  classical
  rw [BitSparseCost.canonical_value s pos P i]
  cases SparseFiniteSolver.execute M s.basis i t <;> simp [SparseSequentialProducts.coordinates_length]

theorem run (clock : ℕ) (pos : 0<d) (hm : Fintype.card R≤2^w) (hn : Fintype.card C≤2^w)
    (v : Input (Fintype.card R) (Fintype.card C) d)
    (order : (xs.map Prod.fst).Pairwise (·<·)) (fit : ∀ x∈xs,x.1<2^Stage.width A) :
    program.Exec (initial s P i A f xs w) (result s P i A f xs w clock (seeds s P v))
      (LiteralSparsePacket.write v)
      (ticks (weight (front P)) (Fintype.card R) (Fintype.card C) w d (Stage.width A)
        (count A) xs.length (source (Stage.width A) A f).length N.size) := by
  have h := (sample_run s P i A f xs pos hm hn v).seq
    (stage_run s P i A f xs w clock (seeds s P v) order fit).draw
  rw [List.append_nil] at h
  apply h.mono
  have le := reply_le s P i pos (seeds s P v)
  unfold ticks Stage.ticks Stage.cost Pick.price
  gcongr

def machine := Draw.compile program.rule program.done

theorem halts (clock : ℕ) (pos : 0<d) (hm : Fintype.card R≤2^w) (hn : Fintype.card C≤2^w)
    (order : (xs.map Prod.fst).Pairwise (·<·)) (fit : ∀ x∈xs,x.1<2^Stage.width A)
    (p : ℕ) (r : Stream) :
    let m := Fintype.card R
    let n := Fintype.card C
    machine.Halts r
      (enter program.start (Block.fill program.Aux (initial s P i A f xs w)) p)
      (enter program.done (Block.fill program.Aux (result s P i A f xs w clock (Pipeline.sample s P p r)))
        (p+Law.size m n d))
      (2*ticks (weight (front P)) m n w d (Stage.width A)
        (count A) xs.length (source (Stage.width A) A f).length N.size) := by
  intro m n
  let v := Packet.sample 0 m n d r p
  have h := (run s P i A f xs clock pos hm hn v order fit).paid p r
    ((Packet.covers_write r p v).mpr rfl)
  rw [Law.write_length] at h
  exact h

theorem finite : Finite (Stack ⊕ program.Aux) ∧ Finite (Control (Stack ⊕ program.Aux) Cell program.PC) :=
  program.finite

end BitTape.Pick.Join
#print axioms BitTape.Pick.Join.halts
#print axioms BitTape.Pick.Join.finite
