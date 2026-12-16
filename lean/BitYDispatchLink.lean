module

public import BitYDispatchRate
public import BitYLinkRough

@[expose] public section

/-! Verify that the live continuation computes the public decision and
the two degree indices, then runs the charged private entry. -/
namespace BitYDispatch
open BitXCode BitYCost BitYSeed BitXHeap BitYPhase
noncomputable section
set_option maxHeartbeats 11000000
set_option maxRecDepth 32000

noncomputable def entry : T := YPrograms.code.BitXUncut.atDegrees

theorem test {k N : ℕ} (yes : BitPublicAttempt.guard k N = true)
    {K U ρ : T} {i j : ℕ} (hk : Within K ρ (num k) i) (hn : Within U ρ (num N) j) :
    Within (.app (.app YPrograms.code.instDecidableEqBool
      (.app (.app (binary fast_guard) K) U)) (.literal (.bit true))) ρ
      (.bit true) (i+j+(k+N.size+2)^BitYSeed.exp fast_guard + 250) := by
  have b := binary_count fast_guard hk hn
  change Within _ _ (.bit (BitPublicAttempt.guard k N)) _ at b
  rw [yes] at b
  have z := within_eval% (T.app (.app YPrograms.code.instDecidableEqBool
    (.app (.app (binary fast_guard) K) U)) (.literal (.bit true))) at ρ using [b]
  exact z.mono (by omega)

theorem actual : Enters rough entry := by
  intro k N n w y yes paid
  have z := within_eval% rough at (root rough N k w) using [test yes,enter_count paid]
  exact (BitYVisits.visits_le z).trans (by unfold extra; omega)

end
end BitYDispatch
set_option linter.hashCommand false in
#print axioms BitYDispatch.actual
