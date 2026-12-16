module

public import NativeProbeOperationalRoots
public import NativeProbeArrayBits

@[expose] public section

/-! Astra 6.2. Exact fail-fast control flow for the opened probe fields.
A correct Boolean prime decision routine can be substituted on every
tape with no probability change. -/
noncomputable section
namespace NativeProbeOperational

open NativeProbeOrderedAssembly NativeProbeIdealTable NativeProbeInitializedTuple
open NativeProbeCheckedFamily PhysicalNativeSetup NativeMixedLedger NativeInitializedField
open PrivateVirtualUniform PrivateAddressedSlots NativeProbeRejectionTable
open scoped Classical BigOperators
open NativeProbeLiteralField (tag_scan)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16500
set_option synthInstance.maxSize 5000

private theorem sameScan {A S : Type*} (pop : Finset S) (f g : A→Option S) (m : ℕ)
    (safe₁ : ∀a q,f a=some q→q∈pop) (safe₂ : ∀a q,g a=some q→q∈pop)
    (eq : f=g) (t : Fin m→A) :
    tag_scan pop f m safe₁ t=tag_scan pop g m safe₂ t := by cases eq; rfl

variable (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
variable {N n : ℕ} (Q : Proposal N n) (w : ℕ)

def trial : NativeProbeLiteralField.Raw Q w→Option (SignedCertificates.Probe Q.f) :=
  NativeProbeOperationalRoots.withPrime Q.f (NativeProbeIdealField.window Q w) (n+2)
    (NativeProbeLiteralField.cycles N) test correct (NativeProbeLiteralField.physical_guard Q w)

theorem trial_eq : trial test correct Q w=NativeProbeLiteralField.trial Q w :=
  funext (NativeProbeOperationalRoots.withPrime_eq Q.f (NativeProbeIdealField.window Q w) (n+2)
    (NativeProbeLiteralField.cycles N) test correct (NativeProbeLiteralField.physical_guard Q w))

section Scan
attribute [local irreducible] NativeProbeLiteralField.trial NativeProbeInitializedTuple.pop
  NativeProbeParameters.precision ProbePrintedWindow.xNat
theorem trial_sound (t : NativeProbeLiteralField.Raw Q w) (q : SignedCertificates.Probe Q.f)
    (h : trial test correct Q w t=some q) : q∈pop Q w := by
  have native : NativeProbeLiteralField.trial Q w t=some q :=
    (congrFun (trial_eq test correct Q w) t).symm.trans h
  exact @NativeProbeLiteralField.trial_sound N n Q w t q native

def block (t : Fin (NativeProbeIdealField.cap Q w)→NativeProbeLiteralField.Raw Q w) :
    Option (NativeProbeIdealField.Population Q w) :=
  tag_scan (pop Q w) (trial test correct Q w) (NativeProbeIdealField.cap Q w)
    (trial_sound test correct Q w) t

theorem block_eq (t : Fin (NativeProbeIdealField.cap Q w)→NativeProbeLiteralField.Raw Q w) :
    block test correct Q w t=NativeProbeLiteralField.executeBlock Q w t := by
  unfold block NativeProbeLiteralField.executeBlock
  exact sameScan _ _ _ _ _ _ (trial_eq test correct Q w) _

end Scan

def field (t : NativeProbeLiteralField.Tape Q w) : Option (NativeProbeIdealField.Tuple Q w) :=
  seq (NativeProbeIdealField.count Q) (fun i=>block test correct Q w (t i))

theorem field_eq (t : NativeProbeLiteralField.Tape Q w) :
    field test correct Q w t=NativeProbeLiteralField.run Q w t := by
  unfold field NativeProbeLiteralField.run
  rw [seq_eq]
  apply congrArg assemble
  funext i
  exact block_eq test correct Q w (t i)

variable (P : Pool N) (X : Context N) (xm : PhysicalRetainedLedger.admissible X)

def run (t : NativeProbeLiteralTable.Tape P X xm) : Option (Tuple P X xm) :=
  optionSeq P.k (fun j=>field test correct (proposal P X xm j) (width P j) (t j))

theorem run_eq (t : NativeProbeLiteralTable.Tape P X xm) :
    run test correct P X xm t=NativeProbeLiteralTable.run P X xm t := by
  unfold run NativeProbeLiteralTable.run
  rw [option_eq]
  apply congrArg assemble
  funext j
  exact field_eq test correct (proposal P X xm j) (width P j) (t j)

def runBits (t : NativeProbeArrayBits.BitsTape P X xm) : Option (Tuple P X xm) :=
  run test correct P X xm (NativeProbeArrayBits.unpack P X xm t)

def Ready (t : NativeProbeArrayBits.BitsTape P X xm) : Prop :=
  ∃ out : Tuple P X xm, runBits test correct P X xm t=some out ∧
    PhysicalOpenedEpoch.Drawn (family (initializedPool P) X xm (probes P X xm out)) ∧
    PhysicalOpenedEpoch.Separates (family (initializedPool P) X xm (probes P X xm out))

theorem ready_eq (t : NativeProbeArrayBits.BitsTape P X xm) :
    Ready test correct P X xm t↔NativeProbeArrayBits.Ready P X xm t := by
  unfold Ready runBits NativeProbeArrayBits.Ready NativeProbeLiteralTable.Ready
  rw [run_eq]

theorem returned {c : ℝ} (hc : 0<c) {β : FieldSlot P.k→Option ProbeExceptionalMass.Zero}
    (a : Analytic P X xm c β) :
    1-(∑ j,NativeProbeLiteralTable.Rate P X xm j)≤prob (Ready test correct P X xm) := by
  have eq : prob (Ready test correct P X xm)=prob (NativeProbeArrayBits.Ready P X xm) :=
    NativeProbeFiniteCoupling.sameProb _ _ _ _ (ready_eq test correct P X xm)
  rw [eq]
  exact NativeProbeArrayBits.returned_bits P X xm hc a

end NativeProbeOperational
