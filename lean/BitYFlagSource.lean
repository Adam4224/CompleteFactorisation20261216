module

public import BitYFlagData
public import BitYFlagProbed
public import BitPublicResidentField

@[expose] public section

/-! Source relations for the loaded numerical family. -/
namespace BitYFlag
open BitXCode BitYCost
open NativeMixedLedger (Family FieldSlot)
open BitYSetup (RSeed)
open BitYProbeCount (RProposal RNumbers FinCalls)
open BitYFamily (I Q slot Lookups)
open LateOpenedProbePayoff (Data)
open LateOpenedFamilyBudget (levels)
open NativeLateMainJointLaw (Tape)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
open LateUniformProbeFamily (width)
open LateOpenedFieldColumns (Seed)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open BitPublicResidentField (family)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000
noncomputable section

abbrev RTape : Rel Tape := fun z=>
  more (RP RN RN z.1) (more (RL (RO RI) z.2) (fun _=>True))

abbrev RData (k N n m : ℕ) [NeZero N] : Rel (Data k N n m) := fun D=>
  more (RSeed N n (M N) D.main)
  (more (RSeed N m (fieldHeight k N) D.auxSeed)
  (more (Erased _ D.large)
  (more (Erased _ D.positiveBits)
  (more (Erased _ D.env)
  (more (Erased _ D.auxEnv)
  (more (RTape D.z.val)
  (more (Arrow (RF N.size) (fun _=>RS RTape _) D.aux)
  (more (Erased _ D.mainOK)
  (more (Erased _ D.priorWidths) (fun _=>True))))))))))

def AuxCalls {k N n m : ℕ} [NeZero N] (D : Data k N n m) (d : T) (C : ℕ) :=
  FinCalls (fun _=>RS RTape _) C D.aux d.right.right.right.right.right.right.right.left

abbrev SourceRel :=
  Arrow RN fun {k}=> Arrow RN fun {N}=>Arrow RN fun {n}=>Arrow RN fun {m}=>
  Arrow (Erased (NeZero N)) fun inst=>
    letI : NeZero N := inst
    Arrow (RData k N n m) fun D=>Arrow (Arrow (I N.size) (Q D.P)) fun _=>
    Arrow (Arrow (I N.size) (fun _=>RNumbers)) fun a=>
    Arrow (Erased (∀ i,a i=numbers (D.P i) (width N))) fun _=>RFamily N N.size

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.SourceRel
