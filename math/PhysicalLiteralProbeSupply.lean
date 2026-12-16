module

public import PhysicalProbePrecisionBound
public import PhysicalPrintedProbeWidths
public import NativeProbeLiteralTable
public import NativeProbeFailureArithmetic

@[expose] public section

/-! Astra 6.2. The bounded probe law on every physically returned field tuple. -/
noncomputable section
namespace PhysicalLiteralProbeSupply
open PhysicalProbeSourceLaw
open Real Filter NativeInitializedField NativeMixedLedger NativeProbeParameters NativeProbeKummer
open PublicFieldSquares ProbeExactLOTransfer NativeProbeIdealField NativeProbePrintedBudget
open PhysicalOpenedEpoch PhysicalOpenedMetadata PhysicalReturnedMain PhysicalReturnedSlots
open PhysicalNativeSetup NativeProbeCheckedFamily OriginalAuxiliaryPool OriginalPhysicalSetupPool
open OriginalPhysicalSetupSelected (Seeds)
open FifthWindowCase FifthIncoming FifthIncomingPublic AuxiliaryPrintedScales AuxiliaryPrintedProfile
open NativeProbeIdealTable
open FieldIncidences (Form)
open scoped Classical NumberField Topology BigOperators
set_option maxHeartbeats 4100000
set_option maxRecDepth 16500

theorem actual {c : ℝ} (cp : 0<c) (src : Sources c) :
    ∀ᶠ N : ℕ in atTop,∀ [NeZero N],∀ (n m : ℕ) (S : Seeds N n m) (dn : n+2=mainDegree N)
    (dm : m+2=ActualFieldDegree.degree d N) (a : FieldDraw) (as : List FieldDraw)
    (su : mainSupport N n a) (sa : ∀x∈as,auxSupport N m x) {f : Form (n+2)} {fs : List (Form (m+2))}
    (ran : execute (physical (N:=N) S.mainBase.form) (physical (N:=N) S.auxBase.form) a as=.row (f,fs)),
    as.length=N.size → ∀ reserve : ℚ,
    let pool:=PhysicalOpenedEpoch.P S dm a as sa ran
    let xx:=PhysicalOpenedEpoch.X S dn a reserve
    let xm:=PhysicalOpenedEpoch.xm S dn a as su ran reserve
    PrivateVirtualUniform.prob (fun t : NativeProbeLiteralTable.Tape pool xx xm=>
      NativeProbeRejectionTable.Bad (NativeProbeIdealTable.Good pool xx xm) (NativeProbeLiteralTable.run pool xx xm t))≤1/64 := by
  filter_upwards [PhysicalOpenedMetadata.support,eventuallyWide c,PhysicalPrintedProbeWidths.widths,InputDegreeScale.sizeTop.eventually_ge_atTop 2048]
    with N geometry wide widths large
  have big : 64≤N.size:=by omega
  intro nz n m S dn dm a as su sa f fs ran len reserve pool xx xm
  let empty : Probes (initializedPool pool) xx xm := ⟨fun _=>0,fun _ i=>Fin.elim0 i⟩
  have geo:=geometry n m S dn dm a as su sa ran len reserve empty
  have odd (j : FieldSlot pool.k) : Odd (NativeProbeIdealTable.level pool xx j+2) := by
    cases j with
    | none => change Odd (n+2);rw [dn];exact (ActualFieldDegree.rounding _).1
    | some j => change Odd (m+2);rw [dm];exact (ActualFieldDegree.rounding _).1
  let prop:=NativeProbeIdealTable.proposal pool xx xm
  let w:=NativeProbeIdealTable.width (N:=N) pool
  have chooseZero (j : FieldSlot pool.k) : ∃β,NativeProbeIdealField.Analytic (prop j) (w j) c β := by
    obtain ⟨β,h,g⟩:=src (prop j) (w j) (odd j) (wide (prop j) (w j))
    exact ⟨β,⟨odd j,wide (prop j) (w j),h,g⟩⟩
  choose β analytic using chooseZero
  have caps (j : FieldSlot pool.k) : NativeProbeIdealTable.count pool xx xm j≤N.size^8 :=
    singleCap (prop j) big (geo.1 j) (geo.2 j)
  have degrees (j : FieldSlot pool.k) : NativeProbeIdealTable.level pool xx j+2≤N.size:=by
    have h:=(geo.1 j);change 2*(NativeProbeIdealTable.level pool xx j+2)≤N.size at h;omega
  have precision (j : FieldSlot pool.k) : NativeProbeIdealField.prec (prop j) (w j)≤N.size^10:=
    (PhysicalProbePrecisionBound.precisionBound (prop j) (w j) big (geo.1 j) (geo.2 j) (widths j)).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have slots : Fintype.card (FieldSlot pool.k)≤N.size+1:=by
    simp only [FieldSlot,Fintype.card_option,Fintype.card_fin]
    exact Nat.add_le_add_right len.le _
  apply (NativeProbeLiteralTable.fail_sum (P:=pool) (X:=xx) (xm:=xm) cp analytic).trans
  have lim:=NativeProbeFailureArithmetic.total (fun j=>NativeProbeIdealTable.level pool xx j+2)
    (fun j=>NativeProbeIdealField.prec (prop j) (w j)) (NativeProbeIdealTable.count pool xx xm)
    large slots degrees precision caps
  simpa only [NativeProbeLiteralTable.Rate,NativeProbeLiteralField.failure,NativeProbeLiteralField.cycles,
    NativeProbeLiteralProposalLaw.debit,NativeProbeFailureArithmetic.x,Nat.cast_pow] using lim

end PhysicalLiteralProbeSupply
#print axioms PhysicalLiteralProbeSupply.actual
