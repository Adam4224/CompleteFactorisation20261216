module

public import BitPrivateProbeCache

@[expose] public section

/-! Associate the resident auxiliary form with the actual ordered slot. -/
namespace BitDenseSeededWatchdog
open NativeMixedLedger (FieldSlot)
open LateOpenedProbePayoff (Data)

abbrev Forms (N n m : ℕ) :=
  (i : FieldSlot N.size) → FieldIncidences.Form (LateOpenedFamilyBudget.levels n m i+2)

def auxForm {k N n m : ℕ} [NeZero N] (D : Data k N n m) (F : Forms N n m)
    (i : Fin (LateUniformOpenedProbes.auxiliaryDraws D.aux).length) : FieldIncidences.Form (m+2) :=
  F (some (LateOpenedAuxiliaryRows.index D.aux i))

theorem auxForm_eq {k N n m : ℕ} [NeZero N] (D : Data k N n m) (F : Forms N n m)
    (equal : ∀ i, F i=(D.P i).form)
    (i : Fin (LateUniformOpenedProbes.auxiliaryDraws D.aux).length) :
    auxForm D F i=(LateOpenedFamilyBudget.fromAux D.auxSeed D.positiveBits D.auxEnv
      (D.aux (LateOpenedAuxiliaryRows.index D.aux i))).form :=
  equal (some (LateOpenedAuxiliaryRows.index D.aux i))
end BitDenseSeededWatchdog
