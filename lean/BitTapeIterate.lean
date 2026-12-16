module

public import BitTapeAdvance
public import BitTapeRepeat

@[expose] public section

/-! An arbitrary number of scaled steps on a fixed set of 13 tapes.
The loop consumes its unary tally and returns the last vector. -/
namespace BitTape.Iterate
open SparseSolverField (Seed)
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code)
open SparseBitField (seedWord)
open BitSparseIndexed (advance)
open BitTape.Pass (vector weight)
open BitTape.Advance (prepared fee)
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {m n k w : ℕ}

abbrev Stack := Option Advance.Stack
abbrev PC := Repeat.PC Advance.PC
def rule := Repeat.rule Advance.rule Advance.start Advance.done
def price (a b m n w k t : ℕ) := t*(fee a b m n w k+2)+1

theorem price_le (a b m n w k t : ℕ) :
    2 * price a b m n w k t ≤ 204*(t+1)*(a+b+m+n+1)*(w+k+3)^2 := by
  unfold price fee Half.price
  ring_nf
  omega

variable (s : Seed k) (fw : Table m (List (Fin n))) (bw : Table n (List (Fin m)))
variable (d : Table m (Code k)) (e : Table n (Code k))

noncomputable def step (x : Table m (Code k)) := (advance (seedWord s) fw bw d e x).1

theorem run (hm : m≤2^w) (hn : n≤2^w) (t : ℕ) (x : Table m (Code k)) :
    let a := prepared s fw bw d e w
    Runs rule Repeat.start
      (Repeat.pair (List.replicate t Cell.mark) (Advance.setup a (vector w x)))
      Repeat.done
      (Repeat.pair [] (Advance.setup a (vector w ((step s fw bw d e)^[t] x))))
      (price (weight fw) (weight bw) m n w k t) := by
  intro a
  have h := Repeat.run (fun x : Table m (Code k) => Advance.setup a (vector w x))
    (step s fw bw d e) Advance.stopped (Advance.run s fw bw d e hm hn)
    (List.replicate t Cell.mark) x
  rw [List.length_replicate] at h
  exact h

theorem halts (hm : m≤2^w) (hn : n≤2^w) (t : ℕ) (x : Table m (Code k)) (p : ℕ) (r : Stream) :
    let a := prepared s fw bw d e w
    (compile rule Repeat.done).Halts r
      (enter Repeat.start (Repeat.pair (List.replicate t Cell.mark) (Advance.setup a (vector w x))) p)
      (enter Repeat.done (Repeat.pair []
        (Advance.setup a (vector w ((step s fw bw d e)^[t] x)))) p)
      (204*(t+1)*(weight fw+weight bw+m+n+1)*(w+k+3)^2) := by
  intro a
  exact ((run s fw bw d e hm hn t x).toMachine (Repeat.stopped _ _ _) p r).mono
    (price_le _ _ _ _ _ _ _) |>.halts (by simp [compile,enter])

end BitTape.Iterate
#print axioms BitTape.Iterate.halts
