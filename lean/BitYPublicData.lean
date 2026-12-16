module

public import BitPublicPivotDebit
public import BitYCost
public import BitXStruct
public import BitXData

@[expose] public section

/-! Shared value relations at the public cursor boundary. -/
namespace BitYPublic
open BitXCode BitYCost
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open BitAuxiliaryPaidDrive (Pay)
open SmallFactorStreamedTrials (Input)
open BitAuxiliaryNumberSchedule (Schedule Frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

abbrev RPair := RP RN RN
abbrev RAtom : Rel Atom := fun a =>
  more (RN a.1) (more (RPair a.2) (more (RL RPair a.3) (more (RL RPair a.4) (fun _ => True))))
abbrev RWord : Rel Word := RL RAtom
abbrev RRecords : Rel Records := RL (RP RPair RWord)
abbrev RRows (s : ℕ) : Rel (Returned s) := RL (RP (RF s) RRecords)
abbrev RKept := RL (RP RN RRecords)

abbrev RFrame : Rel Frame := fun f =>
  more (RN f.1) (more (RN f.2) (more (RN f.3) (fun _ => True)))
abbrev RSchedule : Rel Schedule := fun s =>
  more (RN s.height) (more (RN s.base) (more (RN s.inverse)
    (more (RFrame s.first) (more (RL RFrame s.tail) (fun _ => True)))))

abbrev RRead {α : Type} (R : Rel α) := RO (RP R (RL RB))
abbrev RBill {α : Type} (R : Rel α) := RP RN (RRead R)
abbrev RPay {α : Type} (R : Rel α) : Rel (Pay α) := Arrow (RL RB) (fun _ => RBill R)
abbrev RInput {α : Type} (R : Rel α) : Rel (Input α) := Arrow (RL RB) (fun _ => RRead R)

end BitYPublic
