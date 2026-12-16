module

public import BitYCertifiedGate

@[expose] public section

/-! Freeze the genus trial before lowering the single-prime callback. -/
set_option maxRecDepth 24000
set_option maxHeartbeats 40000000

run_meta do YCompile.certify [
  ``BitYSource.mount]

#print axioms YPrograms.correct.BitYSource.mount

open BitXCode
noncomputable def YPrograms.code.BitPrivatePaidScreen.mount := YPrograms.code.BitYSource.mount

def screenRelation {α : Type} {R : Rel α} {f : α} {p e : T} (_ : Realizes R f p e) := R

theorem YPrograms.correct.BitPrivatePaidScreen.mount (e : T) :
    Realizes (screenRelation (YPrograms.correct.BitYSource.mount e))
      (@BitPrivatePaidScreen.mount) YPrograms.code.BitPrivatePaidScreen.mount e := by
  rw [← BitYSource.same]
  exact YPrograms.correct.BitYSource.mount e

#print axioms YPrograms.correct.BitPrivatePaidScreen.mount
