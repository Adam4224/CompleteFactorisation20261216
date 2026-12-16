module

public import LateOpenedProbeInputs
public import LateReachedMarkedPost
public import LateOpenedAuxiliaryQuota
public import LatePrivateRowTrace
public import LatePrivateArray
public import LateUniformOpenedProbes

@[expose] public section

/-! Astra 6.2. A single initialized late tuple fixes the field
metadata, the six private caps, and the actual public continuation. -/
noncomputable section
namespace LateOpenedEpoch
open Finset NativeMixedLedger NativeInitializedField NativeMixedPrepared
open FifthIncoming FifthIncomingNormalization FifthIncomingPublic
open LateOpenedFieldColumns (Seed)
open LateOpenedFamilyBudget (fromMain fromAux proposals AuxDraw)
open LateAuxiliarySchedule (fieldHeight)
open LateUniformOpenedProbes (auxiliaryDraws trip)
open OriginalPhysicalSetupPool (auxRun physical)
open NativeLateMainJointLaw (Tape law accepted)
open LateAddressedSlots (ArrayBook tapes)
open MainPrivateStoppedDriver MainPrivatePostQuota MainPrivateJointSign MainPrivateStoppedClassLaw
open KalaiClassLaw KalaiCompositeRow KalaiCompositeHalving KalaiCompositeAmbient KalaiPhysicalPrivateRow
open PhysicalPublicContinuation (Hist)
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option autoImplicit false
set_option maxRecDepth 31000
set_option synthInstance.maxSize 6000

/-- Store setup witnesses without deriving recursors specialized to the entire
dependent type of all prime-probe tables. -/
structure OpenedBook (D : Type) (Forms Draws : D→Type)
    (acceptedForms : (d : D)→Forms d→Prop) (safeDraws : (d : D)→Draws d→Prop) where
  toData : D
  auxForms : Forms toData
  auxOK : acceptedForms toData auxForms
  probes : Draws toData
  safe : safeDraws toData probes

abbrev Tuple (k N n m : ℕ) [NeZero N] :=
  OpenedBook (LateOpenedProbePayoff.Data k N n m) (fun _=>List (FieldIncidences.Form (m+2)))
    (fun d=>d.Probes) (fun d fs=>d.auxResult=.row fs) (fun d t=>LateUniformProbeFamily.Good d.P t)

namespace Tuple
variable {k N n m : ℕ} [NeZero N] (A : Tuple k N n m)
abbrev main := A.toData.main
abbrev auxSeed := A.toData.auxSeed
abbrev large := A.toData.large
abbrev positiveBits := A.toData.positiveBits
abbrev env := A.toData.env
abbrev auxEnv := A.toData.auxEnv
abbrev z := A.toData.z
abbrev aux := A.toData.aux
abbrev mainOK := A.toData.mainOK
abbrev priorWidths := A.toData.priorWidths
abbrev P := A.toData.P
abbrev F := LateUniformProbeFamily.family A.P A.probes
def guards : NativeMixedPrepared.Family.Guards A.F :=
  LateUniformOpenedProbes.guards A.main A.auxSeed A.large A.positiveBits A.env A.auxEnv A.z A.aux A.mainOK A.auxOK A.probes
def book := LateUniformProbeFamily.book A.P A.probes A.priorWidths
def usable := LateUniformProbeFamily.usable A.P A.probes A.safe
abbrev pages := LatePrivateColumnBudget.pages A.F k
abbrev source := LatePrivateRowTrace.engine k N n A.z.val.1.1 A.z.val.1.2 (A.main.base.form A.z.val.1.1 A.z.val.1.2) A.z.val.2 (A.F.bad none)
abbrev limits := LatePrivateCutoffs.caps k N A.pages
abbrev pack (rows : LateOpenedAuxiliaryRows.RawRows A.aux) := rows.map (LateOpenedAuxiliaryRows.liftRow A.aux)
abbrev covers := ∀p∈LateAuxiliaryPoolSupply.targets k N,∃i : Fin N.size,
  LateAuxiliaryPoolSupply.succeeds (j:=k) A.auxSeed.base.form A.positiveBits p (trip (A.aux i).val)
end Tuple

section Run
variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)] (A : Tuple k (u*v) n m)
local notation "R" => LatePrivateCutoffs.raw k (u*v)
abbrev Work (L : Hist u v R) := LateAuxiliaryRoutedPivot.Book (j:=k) (N:=u*v) (auxiliaryDraws A.aux).get L
def pivot (L : Hist u v R) (a : Work A L) :=
  LateAuxiliaryRoutedPool.execute (j:=k) (N:=u*v) A.auxSeed.base.form (auxiliaryDraws A.aux)
    (LateOpenedAuxiliaryRows.bad A.aux A.auxSeed) L a
abbrev Pre := ArrayBook k A.source R
abbrev Toss (b : Pre A) := LateReachedMarkedPost.Toss k A.F A.guards A.book A.usable A.pack (Work A) (pivot A) A.source A.limits b
def post (b : Pre A) (t : Toss A b) :=
  LateReachedMarkedPost.post k A.F A.guards A.book A.usable A.pack (Work A) (pivot A) A.source A.limits b t
def factorMass :=
  ∑ b : Pre A,LatePrivateArray.physicalWeight A.source b*(∑ z : Toss A b,PublicReachedCoinLaw.weight z*
    physicalEventMass (KalaiOuterAcceptance.scale_covers (u*v)) (fun t : Fin (R+1)→Classes u v=>
      (execute (post A b z) A.limits (tapes A.source b) (t 0) (fun i=>t i.succ)).isSome))
end Run
end LateOpenedEpoch
