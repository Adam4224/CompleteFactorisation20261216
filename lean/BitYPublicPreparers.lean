module

public import BitYPublicSlots
public import BitYPublicDemand

@[expose] public section

open BitXCode BitYPublic

def YPrograms.code.LiteralReachedArchive.readSlots := Slots.code

theorem YPrograms.correct.LiteralReachedArchive.readSlots (ρ : T) :
    Realizes Slots.Rule (@LiteralReachedArchive.readSlots)
      YPrograms.code.LiteralReachedArchive.readSlots ρ :=
  Slots.realizes ρ

def YPrograms.code.BitPublicPivotDebit.needed := Demand.code

theorem YPrograms.correct.BitPublicPivotDebit.needed (ρ : T) :
    Realizes Demand.Rule (@BitPublicPivotDebit.needed)
      YPrograms.code.BitPublicPivotDebit.needed ρ :=
  Demand.realizes ρ

#print axioms YPrograms.correct.LiteralReachedArchive.readSlots
#print axioms YPrograms.correct.BitPublicPivotDebit.needed
