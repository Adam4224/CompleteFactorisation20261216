module

public import BitYCertifiedContinuation

@[expose] public section

/-! Execute the uncut calculation on a long comparison word, with no
prefix sentinel. Only the numerical output goes to the heap validator. -/
namespace BitYEntry
open BitXCode
set_option maxRecDepth 16000
set_option maxHeartbeats 40000000

def uncut (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (w : List Bool) : Option (Option ℕ) :=
  (BitXUncut.run k N rh grh w).map (fun z => z.1.map Subtype.val)

end BitYEntry

set_option maxRecDepth 16000
set_option maxHeartbeats 40000000
run_meta do YCompile.certify [
  ``BitXUncut.afterReached,
  ``BitXUncut.rough,
  ``BitXUncut.run,
  ``BitYEntry.uncut]

#print axioms YPrograms.correct.BitXUncut.run
#print axioms YPrograms.correct.BitYEntry.uncut
