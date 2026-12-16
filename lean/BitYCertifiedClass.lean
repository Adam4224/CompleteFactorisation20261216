module

public import BitYPrivateColumnsRule
public import BitYRetain
public import BitYClassGrid
public import BitYClassIndex
public import BitYPrivateDrawLimits
public import BitYPrivateCaps
public import BitYCertifiedRoots

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

noncomputable def YPrograms.code.KalaiBinaryClassCursor.factored :=
  BitYRetain.code

theorem YPrograms.correct.KalaiBinaryClassCursor.factored (ρ : BitXCode.T) :
    BitXCode.Realizes BitYRetain.Rule KalaiBinaryClassCursor.factored
      YPrograms.code.KalaiBinaryClassCursor.factored ρ :=
  BitYRetain.rule ρ

#print axioms YPrograms.correct.KalaiBinaryClassCursor.factored

noncomputable def YPrograms.code.KalaiBinaryClassCursor.rectangles :=
  BitYClassGrid.code

open BitXCode in
theorem YPrograms.correct.KalaiBinaryClassCursor.rectangles (ρ : T) :
    Realizes (Arrow RN fun _ => RL (RP RN RN)) KalaiBinaryClassCursor.rectangles
      YPrograms.code.KalaiBinaryClassCursor.rectangles ρ :=
  BitYClassGrid.rule ρ

noncomputable def YPrograms.code.KalaiBinaryClassCursor.index :=
  BitYClassIndex.code

open BitXCode in
theorem YPrograms.correct.KalaiBinaryClassCursor.index (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => Arrow (RL RB) fun _ => RP (RO RN) (RL RB))
      KalaiBinaryClassCursor.index YPrograms.code.KalaiBinaryClassCursor.index ρ :=
  BitYClassIndex.rule ρ

#print axioms YPrograms.correct.KalaiBinaryClassCursor.rectangles
#print axioms YPrograms.correct.KalaiBinaryClassCursor.index

noncomputable def YPrograms.code.BitPrivateInitializedSlot.caps :=
  BitYPrivate.capsCode

open BitXCode in
theorem YPrograms.correct.BitPrivateInitializedSlot.caps (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun _ => BitYPrivate.CapsR)
      BitPrivateInitializedSlot.caps YPrograms.code.BitPrivateInitializedSlot.caps ρ :=
  BitYPrivate.caps_rule ρ

noncomputable def YPrograms.code.BitPrivateInitializedSlot.columns :=
  BitYPrivate.columnsCode

open BitXCode in
theorem YPrograms.correct.BitPrivateInitializedSlot.columns (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun N => Arrow RN fun _ => Arrow RN fun _ =>
      Arrow (BitYPrivate.ColumnTableR N.size) fun _ => RN)
      BitPrivateInitializedSlot.columns YPrograms.code.BitPrivateInitializedSlot.columns ρ :=
  BitYPrivate.columns_rule ρ

noncomputable def YPrograms.code.BitPrivateCachedOutput.drawLimits :=
  BitYPrivate.drawLimitsCode

open BitXCode in
theorem YPrograms.correct.BitPrivateCachedOutput.drawLimits (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => BitYPrivate.DrawLimitsR)
      BitPrivateCachedOutput.drawLimits YPrograms.code.BitPrivateCachedOutput.drawLimits ρ :=
  BitYPrivate.draw_limits_rule ρ

#print axioms YPrograms.correct.BitPrivateCachedOutput.drawLimits
#print axioms YPrograms.correct.BitPrivateInitializedSlot.columns

run_meta do YCompile.certify [
  ``KalaiBinaryClassCursor.accepted,
  ``BitPrivateInitializedSlot.caps]

#print axioms YPrograms.correct.KalaiBinaryClassCursor.accepted
#print axioms YPrograms.correct.BitPrivateInitializedSlot.caps
