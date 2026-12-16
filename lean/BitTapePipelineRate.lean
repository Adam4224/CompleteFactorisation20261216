module

public import BitTapePipelineRun
public import BitTapeTrialPrice

@[expose] public section

namespace BitTape
theorem Machine.Halts.at_cap {I Γ Q : Type} {M : Machine I Γ Q} {x y : State I Γ Q}
    {r : Stream} {n : ℕ} (h : M.Halts r x y n) : (M.next r)^[n] x = y := by
  obtain ⟨stop,t,le,eq,_⟩ := h
  rw [← Nat.sub_add_cancel le,Function.iterate_add_apply,eq,Machine.fixed stop]

namespace Pipeline
open BitYBackend (Rate Cost)
open SparseSolverField (width)
open Filter
set_option maxHeartbeats 6800000
set_option maxRecDepth 30000

def cap (b m n w k : ℕ) := 11000000*(m+1)*(b+m+n+1)*(w+k+3)^4

theorem priced (b m n w k : ℕ) : 2*ticks b m n w k ≤ cap b m n w k := by
  have h := Trial.priced b m n w k
  have u := Packet.Keyed.price_le m n k w
  have t := Template.price_le m n w k
  unfold ticks cap
  unfold Trial.cap at h
  ring_nf at h u t ⊢
  omega

def cost (b m n : ℕ) := 2*ticks b m n (Site.keyWidth m n) (width m)

theorem rate {X : ℕ → Type} {a : ℝ} {i m n : Cost X}
    (inc : Rate a i) (rows : Rate a m) (cols : Rate a n) :
    Rate (2*a) (fun N z => cost (i N z) (m N z) (n N z)) := by
  have h := Rates.repeated rows ((inc.add rows).add cols) (rows.add cols).size
    (BitYSparseCore.width_rate rows) 11000000 4
  exact h.mono (Eventually.of_forall fun _ _ => priced _ _ _ _ _)

end Pipeline
end BitTape
#print axioms BitTape.Pipeline.rate
