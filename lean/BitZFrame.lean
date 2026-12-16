module

public import BitZGatePrice

@[expose] public section

/-! Recursive controller storage uses the original input width. At
most b+1 stack frames hold a phase, the parent and the right input.
A separate append-only port accepts the two-bit tagged digits. -/
namespace BitZFrame
open BitXHeap BitYFeasible
open BitZGate (gate span)
set_option maxHeartbeats 2000000

def width (r b : ℕ) := (b+2)^2 + (2*(b+2)^r+1)

/-- Padded sweeps for pushing and popping the frame, preparing both
gate calls, copying their results and emitting up to 2*b+1 bits. -/
def traffic (r b : ℕ) : Traffic :=
  .repeat (2*r+16) (.repeat (width r b+1) (check (width r b)))

def overhead (r b : ℕ) := 1+(traffic r b).price 32 (width r b)

def expense (r N k : ℕ) (m : RAM) :=
  (gate r N k m).log.price 32 (span r N)

def test (r N : ℕ) (m : RAM) := !isZero (gate r N 0 m).words.1
def quotient (r N k : ℕ) (m : RAM) := value (gate r N k m).words.2

theorem stack (b r : ℕ) :
    (b+1)*(2*b+2)+(2*b+1) ≤ scratch 32 (width r b) := by
  unfold scratch width
  nlinarith [Nat.zero_le ((b+2)^r)]

theorem nodraw (r b : ℕ) : (traffic r b).draws = 0 := by
  simp [traffic,Traffic.draws]

theorem overhead_small (r : ℕ) : Small id (overhead r) := by
  have a := (Small.scale (w:=@id ℕ)).add (.const 2)
  have w : Small id (width r) := (a.pow 2).add (((Small.const 2).mul (a.pow r)).add (.const 1))
  have h := (BitZClock.local_prices 32 w).1
  refine ((Small.const 1).add ((Small.const (2*r+16)).mul
    ((w.add (.const 1)).mul ((Small.const 8).mul h)))).mono ?_
  intro b
  simp only [overhead,traffic,Traffic.price]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (check_le _ _))) _

variable {r e : ℕ}

theorem test_eq (ok : BitZGate.Certified r e) (N : ℕ) (m : RAM) :
    test r N m = NativeLiteralPrimeTest.test N := by
  unfold test
  rw [(ok N 0 (Nat.zero_le _) m).1.words]
  simp only
  cases NativeLiteralPrimeTest.test N <;> rfl

theorem quotient_eq (ok : BitZGate.Certified r e) (N k : ℕ) (m : RAM) (le : k ≤ N) :
    quotient r N k m = N / k := by
  unfold quotient
  rw [(ok N k le m).1.words]
  exact value_encode (Nat.lt_size_self _)

def nodeFee (r e b : ℕ) := overhead r b + (b+2)^e + (b+2)^e

theorem expense_bound (ok : BitZGate.Certified r e) {N k b : ℕ} (m : RAM)
    (le : k ≤ N) (bound : N.size ≤ b) : expense r N k m ≤ (b+2)^e :=
  (ok N k le m).2.trans (Nat.pow_le_pow_left (by omega) _)

theorem node_small (r e : ℕ) : Small id (nodeFee r e) := by
  have fee := ((Small.scale (w:=@id ℕ)).add (.const 2)).pow e
  exact ((overhead_small r).add fee).add fee

end BitZFrame
