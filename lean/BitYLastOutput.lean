module

public import BitYLastControl

@[expose] public section

namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

variable {r w ρ : T} {i j : ℕ}

def Output (r ρ w : T) (B : ℕ) :=
  WithinCall r ρ w .nil B ∨ ∃ x t, WithinCall r ρ w (.pair (.pair x t) .nil) B

theorem Output.mono (a : Output r ρ w i) (h : i ≤ j) : Output r ρ w j := by
  rcases a with a | ⟨x,t,b⟩
  · exact .inl (a.mono h)
  · exact .inr ⟨x,t,b.mono h⟩

def lastEnv (r v ρ : T) :=
  resultEnv r v.right.left.left v.right.left.right.left v.right.left.right.right
    (push v (endStep r) ρ)

end
end BitYLast
