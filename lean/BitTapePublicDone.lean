module

public import BitTapePublicSource
public import BitTapePublicTransfer
public import BitTapePackQueue

@[expose] public section

/-! Bind the request itinerary to the physical, order-preserving queue. -/
noncomputable section
namespace BitTape.Public
open BitTape.Packing
set_option maxHeartbeats 2600000
set_option maxRecDepth 38000
set_option synthInstance.maxSize 110000
variable {k d e : ℕ} {P J : Draw.Block Pair.Port}

theorem queue_rolls : Rolls Queue.block Queue.price := by
  intro N P ctx M K n bits tail rh grh S xs setup bad ps o short next paid run
  exact Queue.exec short next paid run

theorem paid (late : 15≤k) (reader : ScreenReport.All P d)
    (engine : Private.Source.Price Field.dispatch (Trial.Auxiliary.runner coefficient P) J e) :
    Paid (Queue.block (Sweep.block J)) k :=
  transfer late (sources late reader engine) queue_rolls Queue.price_mono Queue.price_rate

end BitTape.Public
#print axioms BitTape.Public.paid
