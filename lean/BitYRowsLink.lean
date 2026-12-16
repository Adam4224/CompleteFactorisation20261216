module

public import BitYCertifiedRows
public import BitYCertifiedSetup
public import BitYRowsBound

@[expose] public section

/-! The strengthened parser proof is for the exact installed program. -/
namespace BitYSetup
open BitXCode
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
set_option maxRecDepth 26000
set_option maxHeartbeats 6000000
theorem identical : YPrograms.code.StrongRows.BitNumericalSetupCursor.run =
    YPrograms.code.BitNumericalSetupCursor.run := by rfl

theorem strong (ρ : T) :
    Realizes (Arrow RN fun {k} => Arrow RN fun {N} => Arrow RN fun {n} => Arrow RN fun {m} =>
      Arrow (BitXCode.Erased (NeZero N)) fun [NeZero N] =>
      Arrow (Arrow RN (fun _ => RB)) fun _ => Arrow (RSeed N n (M N)) fun _ =>
      Arrow (RSeed N m (fieldHeight k N)) fun _ => Arrow (RL RB) fun _ =>
        RO (RP (Field.OutcomeR N (Assembled n m)) (RL RB)))
      (@BitNumericalSetupCursor.run) YPrograms.code.BitNumericalSetupCursor.run ρ := by
  rw [← identical]
  exact YPrograms.correct.StrongRows.BitNumericalSetupCursor.run ρ

end BitYSetup
#print axioms BitYSetup.strong
