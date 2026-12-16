module

public import BitYFinalRun
public import BitYReconstructRowsRate

@[expose] public section

/-! Recover the access allowance from the reached stage and apply
the integer-width estimates on the same archive and scalar record. -/
namespace BitYLast.Backend
open BitXCode BitYCost BitYBackend Filter
open BitYFlagPhysical (price price_rate)
open BitYReconstruct.Rows (app_rate)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

theorem final_costs {k : ℕ} (late : 15 ≤ k) : FinalCosts k := by
  have ready := price_rate (X:=Events k) late (fun _ e => e.1.stage.v)
  obtain ⟨b,rate,every⟩ := app_rate (X:=Events k) late (fun _ e => e.2.call) ready
  refine paired late scalar_installed (rate.add (Rate.c 100)) ?_
  filter_upwards [every] with N run
  intro q z
  apply rows_paid rows_installed q z
  intro M D K A R F I r f ids ρ i j l m u p h valid repr fast hn hd hk ha hr hf hi
  exact run (q,z) valid repr fast hn hd hk ha hr hf hi

end BitYLast.Backend
#print axioms BitYLast.Backend.final_costs
