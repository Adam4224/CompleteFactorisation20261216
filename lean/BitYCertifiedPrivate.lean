module

public import BitYGuardedCapture

@[expose] public section

/-! Install the guarded run under the original private capture specification. -/
open BitXCode

noncomputable def YPrograms.code.BitPrivateCapture.run := YPrograms.code.BitYGuarded.run

def captureRelation {α : Type} {R : Rel α} {f : α} {p e : T} (_ : Realizes R f p e) := R

theorem YPrograms.correct.BitPrivateCapture.run (e : T) :
    Realizes (captureRelation (YPrograms.correct.BitYGuarded.run e))
      (@BitPrivateCapture.run) YPrograms.code.BitPrivateCapture.run e := by
  rw [← BitYGuarded.same]
  exact YPrograms.correct.BitYGuarded.run e

#print axioms YPrograms.correct.BitPrivateCapture.run
