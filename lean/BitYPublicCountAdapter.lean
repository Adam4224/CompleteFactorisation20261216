module

public import BitYPublicStrip
public import BitYPublicPrefixAdapter
public import BitYPublicDecodeAdapter
public import BitYPublicNormAdapter

@[expose] public section

/-! Install the charged strip population, prefix, rank decoder and
homogeneous norm in advance of the public trial binding. -/
noncomputable section
open BitXCode
def YPrograms.code.BitAuxiliaryPaidTrial.count := BitYPublic.Floor.Strip.code

theorem YPrograms.correct.BitAuxiliaryPaidTrial.count (ρ : T) :
    Realizes (Arrow BitYPublic.Floor.Strip.RStrip fun _ => RP RN RN)
      BitAuxiliaryPaidTrial.count YPrograms.code.BitAuxiliaryPaidTrial.count ρ := by
  apply Realizes.lam
  intro s x rx
  exact ⟨_,(BitYPublic.Floor.Strip.run rx ρ).value,_,_,rfl,rfl,rfl⟩

#print axioms YPrograms.correct.BitAuxiliaryPaidTrial.count
