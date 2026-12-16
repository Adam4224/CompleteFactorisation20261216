module

public import NativeProbeLiteralField
public import NativeProbeIdealTable

@[expose] public section

/-! Astra 6.2. Returned bounded probes for the actual ordered opened
fields. Every output is on the existing physical probe address family. -/
noncomputable section
namespace NativeProbeLiteralTable

open PrivateVirtualUniform NativeProbeRejectionTable NativeProbeFiniteCoupling
open NativeProbeIdealTable NativeProbeCheckedFamily PhysicalNativeSetup
open PrivateAddressedSlots NativeMixedLedger Finset
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 150000

private theorem price_each {J : Type*} [Fintype J] {A S : J→Type*}
    [∀j,Fintype (A j)] [∀j,Nonempty (A j)]
    (draw : ∀j,A j→Option (S j)) (good : ∀j,S j→Prop)
    (debit : J→ℝ) (bound : ∀j,prob (fun a=>Bad (good j) (draw j a))≤debit j) :
    prob (fun t : ∀j,A j=>Bad (fun out=>∀j,good j (out j)) (assemble (fun j=>draw j (t j))))≤∑j,debit j :=
  (field_union draw good).trans (sum_le_sum (fun j _=>bound j))

variable {N : ℕ} (P : Pool N) (X : Context N) (xm : PhysicalRetainedLedger.admissible X)

abbrev FieldTape (j : FieldSlot P.k) := NativeProbeLiteralField.Tape (proposal P X xm j) (width P j)
abbrev Tape := ∀ j : FieldSlot P.k,FieldTape P X xm j

instance fieldTapeFinite (j : FieldSlot P.k) : Fintype (FieldTape P X xm j) :=
  inferInstanceAs (Fintype (NativeProbeLiteralField.Tape (proposal P X xm j) (width P j)))

instance tapeFinite : Fintype (Tape P X xm) :=
  @Pi.instFintype (FieldSlot P.k) (FieldTape P X xm) _ _ (fieldTapeFinite P X xm)

def FieldRun (j : FieldSlot P.k) : FieldTape P X xm j→Option (FieldTuple P X xm j) :=
  NativeProbeLiteralField.run (proposal P X xm j) (width P j)

def run (t : Tape P X xm) : Option (Tuple P X xm) := assemble (fun j=>FieldRun P X xm j (t j))

def Rate (j : FieldSlot P.k) : ℝ :=
  1/(128*(N.size+1):ℝ)+(count P X xm j:ℝ)*Real.exp (-(15/32)*(N.size:ℝ)^2) +
    (count P X xm j:ℝ)*(cap P X xm j:ℝ)*NativeProbeLiteralField.failure N (level P X j+2)

def Ready (t : Tape P X xm) : Prop :=
  ∃ out : Tuple P X xm, run P X xm t=some out ∧
    PhysicalOpenedEpoch.Drawn (family (initializedPool P) X xm (probes P X xm out)) ∧
    PhysicalOpenedEpoch.Separates (family (initializedPool P) X xm (probes P X xm out))

theorem ready_iff (t : Tape P X xm) :
    Ready P X xm t ↔ ∃ out,run P X xm t=some out ∧ Good P X xm out := by
  constructor
  · rintro ⟨out,r,_,s⟩
    exact ⟨out,r,(separates P X xm out).mpr s⟩
  · rintro ⟨out,r,s⟩
    exact ⟨out,r,drawn P X xm out,(separates P X xm out).mp s⟩

theorem fail_sum {c : ℝ} (hc : 0<c) {β : FieldSlot P.k→Option ProbeExceptionalMass.Zero}
    (a : Analytic P X xm c β) :
    prob (fun tape : Tape P X xm=>Bad (Good P X xm) (run P X xm tape))≤
      ∑ j,Rate P X xm j := by
  let A := FieldTape P X xm
  let S := FieldTuple P X xm
  letI (j : FieldSlot P.k) : Fintype (A j) := fieldTapeFinite P X xm j
  let execute := FieldRun P X xm
  let ok (j : FieldSlot P.k) := NativeProbeIdealField.Good (proposal P X xm j) (width P j)
  haveI (j : FieldSlot P.k) : Nonempty (A j) := NativeProbeLiteralField.tape_live (proposal P X xm j) (width P j)
  have first := price_each (J:=FieldSlot P.k) (A:=A) (S:=S) execute ok (Rate P X xm)
    (fun j=>NativeProbeLiteralField.bad_price (proposal P X xm j) (width P j) hc (a j))
  have join :
      prob (fun tape : Tape P X xm=>Bad (Good P X xm) (run P X xm tape)) =
        @prob (∀j,A j) (@Pi.instFintype (FieldSlot P.k) A
            (fun i j=>Classical.propDecidable (i=j)) _ (fun _=>inferInstance))
          (fun tape=>Bad (fun out : ∀j,S j=>∀j,ok j (out j))
            (assemble (fun j=>execute j (tape j)))) :=
    sameProb _ _ _ _ (fun _=>Iff.rfl)
  rw [join]
  exact first

theorem returned {c : ℝ} (hc : 0<c) {β : FieldSlot P.k→Option ProbeExceptionalMass.Zero}
    (a : Analytic P X xm c β) :
    1-(∑j,Rate P X xm j)≤prob (Ready P X xm) := by
  letI (j : FieldSlot P.k) : Nonempty (FieldTape P X xm j) :=
    NativeProbeLiteralField.tape_live (proposal P X xm j) (width P j)
  have eq : prob (fun t=>¬Ready P X xm t)=prob (fun t : Tape P X xm=>Bad (Good P X xm) (run P X xm t)) :=
    sameProb _ _ _ _ (fun t=>not_congr (ready_iff P X xm t))
  have p := fail_sum P X xm hc a
  rw [←eq,prob_compl] at p
  linarith only [p]

end NativeProbeLiteralTable
