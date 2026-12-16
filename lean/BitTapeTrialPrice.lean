module

public import BitTapeTrialRun
public import BitTapeSiteRate

@[expose] public section

namespace BitTape.Trial
open BitYBackend (Rate Cost)
open SparseSolverField (width)
open Filter
set_option maxHeartbeats 8500000
set_option maxRecDepth 34000

def cap (b m n w k : ℕ) := 10000000*(m+1)*(b+m+n+1)*(w+k+3)^4

theorem priced (b m n w k : ℕ) : 2*price b m n w k ≤ cap b m n w k := by
  have h := Site.fits b m n w k (2*m)
  unfold price ticks room observePrice Solve.bound Solve.prepPrice Solve.branchPrice
    Euclid.price PolyShape.price cap
  unfold Site.bound at h
  ring_nf at h ⊢
  omega

theorem rate {X : ℕ → Type} {a : ℝ} {i m n : Cost X}
    (inc : Rate a i) (rows : Rate a m) (cols : Rate a n) :
    Rate (2*a) (fun N z => 2*price (i N z) (m N z) (n N z) (Site.keyWidth (m N z) (n N z))
      (width (m N z))) := by
  have h := Rates.repeated rows ((inc.add rows).add cols) (rows.add cols).size
    (BitYSparseCore.width_rate rows) 10000000 4
  exact h.mono (Eventually.of_forall fun _ _ => priced _ _ _ _ _)

end BitTape.Trial
#print axioms BitTape.Trial.rate
