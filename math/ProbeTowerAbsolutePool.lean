module

public import ProbeAbsoluteField
public import Mathlib.Data.Nat.Size
public import PhysicalLiteralProbeSupply
import all NativeProbeLiteralTable

@[expose] public section

/-! Astra 6.2. Absolute prime-ideal inputs on the actual initialized field
pool, including the capped literal proposal tapes. -/
noncomputable section
namespace ProbeTowerAbsolutePool

open Real Filter Finset
open PrivateVirtualUniform NativeProbeRejectionTable NativeProbeFiniteCoupling
open NativeProbeIdealTable NativeProbeCheckedFamily PhysicalNativeSetup PrivateAddressedSlots
open NativeInitializedField NativeMixedLedger NativeProbeParameters
open PhysicalOpenedEpoch PhysicalOpenedMetadata PhysicalReturnedMain PhysicalReturnedSlots
open OriginalAuxiliaryPool OriginalPhysicalSetupPool
open OriginalPhysicalSetupSelected (Seeds)
open FifthWindowCase FifthIncoming FifthIncomingPublic AuxiliaryPrintedScales AuxiliaryPrintedProfile
open FieldIncidences (Form)
open private price_each from NativeProbeLiteralTable
open scoped Classical NumberField Topology BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 18500
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 150000

/-- The same constant works at every sufficiently large input. Each eligible
field chooses its own base zero, shared by all of its kept square classes. -/
def Sources (c : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ {n : ℕ} (P : Proposal N n) (w : ℕ),
    Odd (n+2) →
    ProbeEffectiveWindow.threshold (c/2) 8 ≤ NativeProbeIdealField.prec P w →
    ∃ β, ProbeAbsoluteField.Source P w c β

theorem eventuallyWide (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ {n : ℕ} (P : Proposal N n) (w : ℕ),
      ProbeEffectiveWindow.threshold (c/2) 8 ≤ NativeProbeIdealField.prec P w := by
  let t := ProbeEffectiveWindow.threshold (c/2) 8
  filter_upwards [eventually_ge_atTop (2^t : ℕ)] with N h n P w
  have input : t ≤ N.size := (Nat.lt_size.mpr h).le
  exact input.trans
    (ProbePrintedWindow.precision_ge N.size (n+2) (H P) (Delta P) (D P) (G P) (V P w)).2.1

theorem fail_sum {N : ℕ} (P : Pool N) (X : Context N)
    (xm : PhysicalRetainedLedger.admissible X) {c : ℝ} (hc : 0<c)
    {β : FieldSlot P.k → Option ProbeExceptionalMass.Zero}
    (src : ∀ j, ProbeAbsoluteField.Source (proposal P X xm j) (width P j) c (β j)) :
    prob (fun tape : NativeProbeLiteralTable.Tape P X xm =>
      Bad (Good P X xm) (NativeProbeLiteralTable.run P X xm tape)) ≤
      ∑ j, NativeProbeLiteralTable.Rate P X xm j := by
  let A := NativeProbeLiteralTable.FieldTape P X xm
  let S := FieldTuple P X xm
  letI (j : FieldSlot P.k) : Fintype (A j) := NativeProbeLiteralTable.fieldTapeFinite P X xm j
  let execute := NativeProbeLiteralTable.FieldRun P X xm
  let ok (j : FieldSlot P.k) := NativeProbeIdealField.Good (proposal P X xm j) (width P j)
  haveI (j : FieldSlot P.k) : Nonempty (A j) :=
    NativeProbeLiteralField.tape_live (proposal P X xm j) (width P j)
  have bound (j : FieldSlot P.k) :
      prob (fun t : A j => Bad (ok j) (execute j t)) ≤ NativeProbeLiteralTable.Rate P X xm j :=
    (NativeProbeLiteralField.close_to_ideal (proposal P X xm j) (width P j)).trans
      (add_le_add_left (ProbeAbsoluteField.bad_price (proposal P X xm j) (width P j) hc (src j)) _)
  have first := price_each (J:=FieldSlot P.k) (A:=A) (S:=S) execute ok
    (NativeProbeLiteralTable.Rate P X xm) bound
  have join :
      prob (fun tape : NativeProbeLiteralTable.Tape P X xm =>
        Bad (Good P X xm) (NativeProbeLiteralTable.run P X xm tape)) =
        @prob (∀j,A j) (@Pi.instFintype (FieldSlot P.k) A
            (fun i j=>Classical.propDecidable (i=j)) _ (fun _=>inferInstance))
          (fun tape=>Bad (fun out : ∀j,S j=>∀j,ok j (out j))
            (assemble (fun j=>execute j (tape j)))) :=
    sameProb _ _ _ _ (fun _=>Iff.rfl)
  rw [join]
  exact first

theorem actual {c : ℝ} (cp : 0<c) (src : Sources c) :
    ∀ᶠ N : ℕ in atTop,∀ [NeZero N],∀ (n m : ℕ) (S : Seeds N n m) (dn : n+2=mainDegree N)
    (dm : m+2=ActualFieldDegree.degree d N) (a : FieldDraw) (as : List FieldDraw)
    (su : mainSupport N n a) (sa : ∀x∈as,auxSupport N m x) {f : Form (n+2)} {fs : List (Form (m+2))}
    (ran : execute (physical (N:=N) S.mainBase.form) (physical (N:=N) S.auxBase.form) a as=.row (f,fs)),
    as.length=N.size → ∀ reserve : ℚ,
    let pool:=PhysicalOpenedEpoch.P S dm a as sa ran
    let xx:=PhysicalOpenedEpoch.X S dn a reserve
    let xm:=PhysicalOpenedEpoch.xm S dn a as su ran reserve
    prob (fun t : NativeProbeLiteralTable.Tape pool xx xm =>
      Bad (Good pool xx xm) (NativeProbeLiteralTable.run pool xx xm t))≤1/64 := by
  filter_upwards [PhysicalOpenedMetadata.support,eventuallyWide c,PhysicalPrintedProbeWidths.widths,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2048,src] with N geometry wide widths large endpoint
  have big : 64≤N.size:=by omega
  intro nz n m S dn dm a as su sa f fs ran len reserve pool xx xm
  let empty : Probes (initializedPool pool) xx xm := ⟨fun _=>0,fun _ i=>Fin.elim0 i⟩
  have geo:=geometry n m S dn dm a as su sa ran len reserve empty
  have odd (j : FieldSlot pool.k) : Odd (NativeProbeIdealTable.level pool xx j+2) := by
    cases j with
    | none =>
      change Odd (n+2)
      rw [dn]
      exact (ActualFieldDegree.rounding _).1
    | some j =>
      change Odd (m+2)
      rw [dm]
      exact (ActualFieldDegree.rounding _).1
  let prop:=NativeProbeIdealTable.proposal pool xx xm
  let w:=NativeProbeIdealTable.width (N:=N) pool
  have chooseZero (j : FieldSlot pool.k) : ∃ β, ProbeAbsoluteField.Source (prop j) (w j) c β :=
    endpoint (prop j) (w j) (odd j) (wide (prop j) (w j))
  choose β analytic using chooseZero
  have caps (j : FieldSlot pool.k) : NativeProbeIdealTable.count pool xx xm j≤N.size^8 :=
    PhysicalProbeSourceLaw.singleCap (prop j) big (geo.1 j) (geo.2 j)
  have degrees (j : FieldSlot pool.k) : NativeProbeIdealTable.level pool xx j+2≤N.size:=by
    have h:=(geo.1 j)
    change 2*(NativeProbeIdealTable.level pool xx j+2)≤N.size at h
    omega
  have precision (j : FieldSlot pool.k) : NativeProbeIdealField.prec (prop j) (w j)≤N.size^10:=
    (PhysicalProbePrecisionBound.precisionBound (prop j) (w j) big (geo.1 j) (geo.2 j) (widths j)).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have slots : Fintype.card (FieldSlot pool.k)≤N.size+1:=by
    simp only [FieldSlot,Fintype.card_option,Fintype.card_fin]
    exact Nat.add_le_add_right len.le _
  apply (ProbeTowerAbsolutePool.fail_sum (P:=pool) (X:=xx) (xm:=xm) cp (β:=β) analytic).trans
  have lim:=NativeProbeFailureArithmetic.total (fun j=>NativeProbeIdealTable.level pool xx j+2)
    (fun j=>NativeProbeIdealField.prec (prop j) (w j)) (NativeProbeIdealTable.count pool xx xm)
    large slots degrees precision caps
  simpa only [NativeProbeLiteralTable.Rate,NativeProbeLiteralField.failure,NativeProbeLiteralField.cycles,
    NativeProbeLiteralProposalLaw.debit,NativeProbeFailureArithmetic.x,Nat.cast_pow] using lim

end ProbeTowerAbsolutePool

set_option linter.hashCommand false in
#print axioms ProbeTowerAbsolutePool.actual
