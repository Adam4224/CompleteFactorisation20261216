module

public import BitYMountJoined
public import BitYLastRemaining
public import BitYFinalCosts

@[expose] public section

/-! The installed single-field program satisfies the three local cost
estimates on the same tail of schedule indices. -/
namespace BitYClosed
open BitYLast Filter
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

theorem all_costs {k : ℕ} (late : 15 ≤ k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    Work k :=
  criteria (BitYMount.private_costs late rh grh) (auxiliary late) (Backend.final_costs late)

theorem work (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃ᶠ k : ℕ in atTop, Work k :=
  (eventually_ge_atTop 15).frequently.mono fun _ late => all_costs late rh grh

end BitYClosed
#print axioms BitYClosed.all_costs
#print axioms BitYClosed.work
