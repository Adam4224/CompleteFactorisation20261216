module

public import BitYBackendRoot

@[expose] public section

/-! A backend input retains the actual reached transcript. The payload
is arbitrary for the reconstruction bounds since selection is a zip. -/
namespace BitYBackend
open LateOpenedProbePayoff (Data)
open NativeMixedLedger (FieldSlot Archive Family)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitPublicFinalCursor (Raw)
open BitPublicPivotDebit (SourceForm)
open BitPublicSparseReserve (pack)
open NativePhysicalPrepared (Returned)
open LateAuxiliarySchedule (base fieldDegree)
open FifthWindowCase (mainDegree)
open BitYSparse (Entered PivotData)
open BitPublicPaidTerminal (numericalRows)
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 20000

structure Call (k N : ℕ) where
  [nz : NeZero N]
  n : ℕ
  m : ℕ
  dn : n+2=mainDegree N
  dm : m+2=fieldDegree k N
  D : Data k N n m
  out : D.Probes
  rh : RiemannHypothesis
  grh : CharacterAbel.GRH
  a : FieldSlot N.size→ProbeNumbers
  known : ∀i,a i=numbers (D.P i) (LateUniformProbeFamily.width N)
  form : SourceForm D
  log : Returned (Raw (k:=k) (N:=N))
  ws : PivotData D
  tail : List Bool
  entered : Entered D rh grh a form log ws tail
  payload : List (ℕ×ZMod 2)

noncomputable section
variable {k N : ℕ}

namespace Call

def archive (x : Call k N) : Archive (BitPrivateInitializedSlot.raw k N) N.size :=
  letI := x.nz
  ⟨numericalRows k N x.log,pack x.D x.ws⟩

def F (x : Call k N) : Family N N.size :=
  letI := x.nz
  BitPublicResidentField.family x.D x.out x.a x.known

def ids (x : Call k N) : List x.archive.Row := LiteralSelectedRows.pickRows x.archive x.payload

def rows (x : Call k N) := x.archive.privateRows.length+x.archive.pivotRows.length

theorem picked (x : Call k N) : x.ids.length≤x.rows := by
  unfold ids LiteralSelectedRows.pickRows
  apply (List.length_filterMap_le _ _).trans
  rw [List.length_zip]
  apply (min_le_left _ _).trans
  simp only [RetainedBitPreparation.orderedRows,List.length_append,List.length_map,List.length_finRange,
    rows,le_refl]

end Call

structure Focus (k N : ℕ) where
  call : Call k N
  slot : FieldSlot N.size

namespace Focus
variable (z : Focus k N)

def low := LiteralPhysicalFieldData.low (z.call.F.proposal z.slot)
def leading := (z.call.F.proposal z.slot).A.natAbs.size
def reports := z.call.ids.flatMap (z.call.archive.fieldRecord z.slot)
def atoms := LiteralPhysicalFieldData.copies z.reports
def span := BitPublicReconstructionReserve.envelope z.leading z.atoms

theorem data (z : Focus k N) :
    letI := z.call.nz
    z.low=LiteralPhysicalFieldData.low (z.call.D.P z.slot) ∧
    z.leading=(z.call.D.P z.slot).A.natAbs.size := by
  let _ := z.call.nz
  unfold low leading Call.F
  rw [BitYSparse.resident_eq _ _ _ _ z.call.rh z.call.grh]
  exact ⟨rfl,rfl⟩

end Focus
end
end BitYBackend
set_option linter.hashCommand false in
#print axioms BitYBackend.Focus.data
