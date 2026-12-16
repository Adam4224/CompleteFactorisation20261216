module

public import BitTapePreHitMainFieldMount
public import BitTapeOrderSelected

@[expose] public section

/-! The mounted itinerary has no external field-call premise. -/
namespace BitTape.PreHit.Main.Itinerary
open BitTape.Order
variable {k : ℕ}

theorem fields (late : 15≤k) : Bundle.Fields block k price Params.data :=
  fields_of (Selected.exec late)

end BitTape.PreHit.Main.Itinerary
#print axioms BitTape.PreHit.Main.Itinerary.fields
