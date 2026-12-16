module

public import BitYPublicDecode

@[expose] public section

open BitXCode BitYPublic.Floor.Rank
noncomputable section

def YPrograms.code.BitPrivateStripDecodePrice.decode := code decode_fast
theorem YPrograms.correct.BitPrivateStripDecodePrice.decode (ρ : T) :
    Realizes (Rule (RP (RO BitYPublic.RPair) RN)) BitPrivateStripDecodePrice.decode
      YPrograms.code.BitPrivateStripDecodePrice.decode ρ :=
  realizes _ decode_fast (fun _ => decode_rep _) ρ

#print axioms YPrograms.correct.BitPrivateStripDecodePrice.decode
