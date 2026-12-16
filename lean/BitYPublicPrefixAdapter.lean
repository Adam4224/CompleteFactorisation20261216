module

public import BitYPublicRank

@[expose] public section

open BitXCode BitYPublic.Floor.Rank
noncomputable section

def YPrograms.code.BitPrivateStripFloorPrice.prefixMeter := code fast
theorem YPrograms.correct.BitPrivateStripFloorPrice.prefixMeter (ρ : T) :
    Realizes (Rule (RP RN RN)) BitPrivateStripFloorPrice.prefixMeter
      YPrograms.code.BitPrivateStripFloorPrice.prefixMeter ρ :=
  realizes _ fast (fun _ => ⟨_,_,rfl,rfl,rfl⟩) ρ

#print axioms YPrograms.correct.BitPrivateStripFloorPrice.prefixMeter
