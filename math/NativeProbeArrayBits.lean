module

public import NativeProbeFairBits
public import NativeProbeLiteralTable
public import NativeProbeFailureArithmetic

@[expose] public section

/-! Astra 6.2. The full literal tape is an independent product of fair
binary blocks. This reindexing leaves the returned physical probe table
and its readiness predicate pointwise identical. -/
noncomputable section
namespace NativeProbeArrayBits

open NativeProbeIdealTable NativeProbeFairBits NativeProbeLiteralField
open NativeProbeCheckedFamily PhysicalNativeSetup NativeMixedLedger NativeInitializedField
open PrivateVirtualUniform PrivateAddressedSlots
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 17000
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 4500

variable {N n : ℕ} (Q : Proposal N n) (w : ℕ)

abbrev e := (NativeProbeIdealField.prec Q w)^8
abbrev ProbeBits := RawBits (e Q w) (n+2) (cycles N)
abbrev FieldBits := Fin (NativeProbeIdealField.count Q)→
  Fin (NativeProbeIdealField.cap Q w)→ProbeBits Q w

theorem positive : 0<e Q w := pow_pos (NativeProbeIdealField.precision_pos Q w) 8

def raw : ProbeBits Q w ≃ NativeProbeLiteralField.Raw Q w :=
  literal (e Q w) (n+2) (cycles N) (positive Q w)

def field : FieldBits Q w ≃ NativeProbeLiteralField.Tape Q w :=
  Equiv.piCongrRight (fun _=>Equiv.piCongrRight (fun _=>raw Q w))

variable (P : Pool N) (X : Context N) (xm : PhysicalRetainedLedger.admissible X)

abbrev BitsTape := ∀ j : FieldSlot P.k, FieldBits (proposal P X xm j) (width P j)

instance fieldBitsFinite (j : FieldSlot P.k) : Fintype (FieldBits (proposal P X xm j) (width P j)) :=
  inferInstance

instance bitsTapeFinite : Fintype (BitsTape P X xm) :=
  @Pi.instFintype (FieldSlot P.k) _ _ _ (fieldBitsFinite P X xm)

def unpack : BitsTape P X xm ≃ NativeProbeLiteralTable.Tape P X xm :=
  Equiv.piCongrRight (fun j=>field (proposal P X xm j) (width P j))

def run (t : BitsTape P X xm) : Option (Tuple P X xm) :=
  NativeProbeLiteralTable.run P X xm (unpack P X xm t)

def Ready (t : BitsTape P X xm) : Prop :=
  NativeProbeLiteralTable.Ready P X xm (unpack P X xm t)

theorem uniform (test : NativeProbeLiteralTable.Tape P X xm→Prop) :
    prob (fun t : BitsTape P X xm=>test (unpack P X xm t))=prob test :=
  prob_equiv (unpack P X xm) test

theorem returned_bits {c : ℝ} (hc : 0<c) {β : FieldSlot P.k→Option ProbeExceptionalMass.Zero}
    (a : Analytic P X xm c β) :
    1-(∑ j,NativeProbeLiteralTable.Rate P X xm j)≤prob (Ready P X xm) := by
  change _≤prob (fun t=>NativeProbeLiteralTable.Ready P X xm (unpack P X xm t))
  rw [uniform P X xm (NativeProbeLiteralTable.Ready P X xm)]
  exact NativeProbeLiteralTable.returned P X xm hc a

end NativeProbeArrayBits
