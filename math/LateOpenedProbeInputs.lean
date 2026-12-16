module

public import LateAuxiliaryCoveringSetup
public import LateUniformPhysicalProbes

@[expose] public section

/-! Astra 6.2. The fixed part of the opened limiting epoch, before
the literal probe bits. The auxiliary branch remains an actual setup result. -/
noncomputable section
namespace LateOpenedProbePayoff
open Finset FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization (M)
open NativeLateMainJointLaw (Tape law accepted)
open LateOpenedFieldColumns (Seed)
open LateOpenedFamilyBudget (proposals fromMain fromAux AuxDraw)
open LateAuxiliarySchedule (fieldHeight)
open LateUniformOpenedProbes (auxiliaryDraws)
open OriginalPhysicalSetupPool (auxRun physical)
open NativeMixedLedger (FieldSlot)
open MainInternalChildLoop (Outcome)
open scoped Classical

set_option maxRecDepth 26000
set_option maxHeartbeats 7800000
set_option synthInstance.maxSize 6000

structure Data (k N n m : ℕ) [NeZero N] where
  main : Seed N n (M N)
  auxSeed : Seed N m (fieldHeight k N)
  large : 64≤N.size
  positiveBits : 0<N.size
  env : 0<envSize (M N)
  auxEnv : 0<envSize (fieldHeight k N)
  z : {z : Tape // z∈(law k N (M N) (n+2) large env).support}
  aux : Fin N.size→AuxDraw k N m positiveBits auxEnv
  mainOK : accepted (N:=N) main.base.form z.val
  priorWidths : ∀i : FieldSlot N.size,
    NativeMixedPrepared.Family.width (N:=N) i≤LateUniformProbeFamily.width N

namespace Data
variable {k N n m : ℕ} [NeZero N] (D : Data k N n m)

abbrev P := proposals (fromMain D.main D.large D.env D.z)
  (fun i=>fromAux D.auxSeed D.positiveBits D.auxEnv (D.aux i))

abbrev Coins := LateUniformProbeFamily.Tape D.P
abbrev Probes := LateUniformProbeFamily.Tuple D.P

def auxResult : Outcome N (List (FieldIncidences.Form (m+2))) :=
  auxRun (physical (N:=N) D.auxSeed.base.form) (auxiliaryDraws D.aux)

abbrev usable : Prop :=
  LateAuxiliaryCoveringSetup.usable (j:=k) D.auxSeed.base.form D.positiveBits (auxiliaryDraws D.aux)

instance live : Nonempty D.Coins :=
  ⟨fun i=>Classical.choice (NativeProbeLiteralField.tape_live (D.P i) (LateUniformProbeFamily.width N))⟩

end Data
end LateOpenedProbePayoff
set_option linter.hashCommand false in
#print axioms LateOpenedProbePayoff.Data.live
