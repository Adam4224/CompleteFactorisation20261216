module

public import BitTapeFieldRead

@[expose] public section

/-! One squaring and multiplication on the same physical arithmetic registers. -/
namespace BitTape.FieldInverse
open BitTape.Field (word literal square powerStep)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open SparseRecoveryCodec (Code)
open SparseSequentialBits (prod)
set_option synthInstance.maxSize 12000
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
variable {k : ℕ}

abbrev Pass := FieldMul.PC ⊕ Move
def beginPass : Pass := .inl FieldMul.start
def endPass : Pass := .inr .done
def pass (m : Mode) := chain multiply FieldMul.done (bridge m) .wipe

theorem pass_stopped (m : Mode) : Stopped (pass m) endPass :=
  chain_stopped _ _ _ (bridge_stopped m)

def unitPrice (k : ℕ) := FieldMul.price k+1+(3*k+6)

theorem next_pass (m : Mode) (act : m≠.finish) (s : Seed k) (x a b : Code k) :
    let f := seedWord s
    let y := prod f a b
    Runs (pass m) beginPass (store (literal f) (word x) (word a) (word b) [])
      endPass (store (literal f) (word x) (word y)
        (if m=.product then word x else word y) []) (unitPrice k) :=
  (mul_run s (word x) a b).follow mul_stopped
    (bridge_run m _ x a b _ act)

theorem finish_pass (s : Seed k) (x y : Code k) :
    let f := seedWord s
    Runs (pass .finish) beginPass (store (literal f) (word x) (word y) (word y) [])
      endPass (store (literal f) (word x) [] [] (word (square f y))) (unitPrice k) := by
  let f := seedWord s
  have h := wipe .finish (literal f) (word x) (word y) (word y) (word (square f y)) rfl
  rw [Field.word_length] at h
  exact ((mul_run s (word x) y y).follow mul_stopped h).mono (by unfold unitPrice; omega)

abbrev Round := Pass ⊕ Pass
def beginRound : Round := .inl beginPass
def endRound : Round := .inr endPass
def round := chain (pass .product) endPass (pass .duplicate) beginPass
def roundPrice (k : ℕ) := unitPrice k+1+unitPrice k

theorem round_stopped : Stopped round endRound :=
  chain_stopped _ _ _ (pass_stopped .duplicate)

noncomputable def frame (s : Seed k) (x y : Code k) : Store Core Cell :=
  store (literal (seedWord s)) (word x) (word y) (word y) []

theorem round_run (s : Seed k) (x y : Code k) :
    Runs round beginRound (frame s x y)
      endRound (frame s x (powerStep (seedWord s) x y)) (roundPrice k) :=
  (next_pass .product (by decide) s x y y).follow (pass_stopped .product)
    (next_pass .duplicate (by decide) s x (square (seedWord s) y) x)

def loop := Repeat.rule round beginRound endRound

theorem loop_run (s : Seed k) (x : Code k) :
    Runs loop Repeat.start (Repeat.pair (counter (k-2)) (frame s x x))
      Repeat.done (Repeat.pair [] (frame s x ((powerStep (seedWord s) x)^[k-2] x)))
      ((k-2)*(roundPrice k+2)+1) := by
  have h := Repeat.run (frame s x) (powerStep (seedWord s) x) round_stopped
    (round_run s x) (counter (k-2)) x
  simp only [counter,List.length_replicate] at h
  exact h

end BitTape.FieldInverse
#print axioms BitTape.FieldInverse.loop_run
