module

public import BitTapeBlock

@[expose] public section

/-! Callback interface for multiplying a fixed-width accumulator
by the next scalar. The multiplier is consumed. -/
namespace BitTape.Pick.Scalar
set_option autoImplicit false

inductive Port where
  | acc | mult | modulus
  deriving DecidableEq

instance : Fintype Port :=
  ⟨{.acc,.mult,.modulus},by intro i; cases i <;> simp⟩

def setup (acc mult modulus : List Cell) : Store Port Cell
  | .acc => acc
  | .mult => mult
  | .modulus => modulus

def num (w n : ℕ) := bits (low n w)

def Spec (N w t : ℕ) (mul : Block Port) : Prop :=
  ∀ a b : ℕ, a<N → b<N →
    mul.Exec (setup (num w a) (num w b) (num w N))
      (setup (num w (a*b%N)) [] (num w N)) t

end BitTape.Pick.Scalar
