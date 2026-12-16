module

public import BitTapeOrderCoeff
public import BitTapeMove

@[expose] public section

/-! A fixed one-tick local action can be wired into larger arithmetic
blocks without adding a caller-visible work tape. -/
namespace BitTape.Order.Control
variable {I : Type}

def one (f : View I Cell → I → Cmd Cell) : Block I where
  Aux := Empty
  PC := Bool
  rule
    | false,v => (true,fun | .inl i => f (fun j => v (.inl j)) i | .inr _ => .stay)
    | true,_ => (true,fun _ => .stay)
  start := false
  done := true
  stopped _ := rfl

theorem exec (f : View I Cell → I → Cmd Cell) (m s : Store I Cell)
    (h : ∀ i,(f (peek m) i).act (m i)=s i) : (one f).Exec m s 1 := by
  apply Runs.one rfl
  rintro (i|i)
  · exact h i
  · cases i

end BitTape.Order.Control
