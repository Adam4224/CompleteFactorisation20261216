module

public import PhysicalNativeSetup
public import PhysicalFieldSetup
public import NativeProbePhysicalSlots
public import NativeProbePrintedBudget

@[expose] public section

/-! Astra 6.2. The continued main and auxiliary setup outcomes give the
actual conditional Checked record consumed by the five-screen epoch. -/
noncomputable section
namespace NativeProbeCheckedFamily

open PhysicalNativeSetup NativeInitializedField NativeMixedLedger NativeMixedPrepared
open NativeProbePhysicalSlots NativeProbeParameters PrivateAddressedSlots
open NativeActualMixedArchive PhysicalPivotCoverage Polynomial MainInternalChildLoop
open scoped NumberField Classical
set_option maxHeartbeats 4900000
set_option maxRecDepth 17500
set_option synthInstance.maxHeartbeats 100000

variable {N : ℕ}

def initializedPool (P : Pool N) : Pool N :=
  { P with
    slot := fun i => initialized (P.slot i)
    admitted := fun i => initialized_admitted (P.slot i) (P.admitted i) P.monic P.irreducible P.binaryDegree }

@[simp] theorem covers (P : Pool N) : (initializedPool P).covers ↔ P.covers := Iff.rfl


section Checked
variable [NeZero N] (P : Pool N) (X : Context N) (xm : PhysicalRetainedLedger.admissible X)
local notation "I" => initializedPool P
local notation "Main" => PhysicalNativeSetup.main X xm

def mainSetup : Prop :=
  ∃ out, PhysicalFieldSetup.run (N:=N) X.Q X.r (OriginalMainLocalCount.fieldForm X.fieldData X.Q X.r)
    X.coefficients = .row out

def auxSetup : Prop :=
  ∀ i : Fin P.k, ∃ out, PhysicalFieldSetup.run (N:=N) (P.slot i).Q (P.slot i).r
    ((P.slot i).base.form (P.slot i).Q (P.slot i).r) (P.slot i).xs = .row out

theorem guardOfReturn {n : ℕ} (p : Proposal N n)
    (h : ∃ out, PhysicalFieldSetup.run (N:=N) p.Q p.r p.base p.tape = .row out) :
    IsUnit (p.Q : ZMod N) ∧ IsUnit (p.A : ZMod N) ∧
      IsUnit (aeval p.m (derivative p.f)) := by
  obtain ⟨out,done⟩ := h
  have v := PhysicalFieldSetup.returned p.Q p.r p.base p.tape out done
  have eq : out = p.form := v.coefficients
  refine ⟨v.qUnit,?_,?_⟩
  · simpa only [eq] using v.leadUnit
  · have unit := v.derivativeUnit
    rw [eq] at unit
    exact unit

theorem familyBad (p : Probes I X xm) (mainBad : X.bad = bad Main) (j : FieldSlot P.k) :
    (family I X xm p).bad j = bad ((family I X xm p).proposal j) := by
  cases j with
  | none => exact mainBad
  | some i => rfl

theorem guards (p : Probes I X xm) (main : mainSetup X) (aux : auxSetup P) :
    Family.Guards (family I X xm p) := by
  let F := family I X xm p
  have each (j : FieldSlot P.k) :
      let S := F.proposal j
      IsUnit (S.Q : ZMod N) ∧ IsUnit (S.A : ZMod N) ∧
        IsUnit (aeval S.m (derivative S.f)) := by
    cases j with
    | none => exact guardOfReturn Main main
    | some i =>
      let S := ((Pool.aux (initializedPool P)) i).proposal
      have done : ∃ out, PhysicalFieldSetup.run (N:=N) S.Q S.r S.base S.tape = .row out := aux i
      exact guardOfReturn S done
  exact ⟨fun j => (each j).1, fun j => (each j).2.1, fun j => (each j).2.2⟩

def probeH (p : Probes I X xm) (j : FieldSlot P.k) := H ((family I X xm p).proposal j)
def probeDelta (p : Probes I X xm) (j : FieldSlot P.k) := Delta ((family I X xm p).proposal j)

theorem precision_is_printed (p : Probes I X xm) (mainBad : X.bad = bad Main) (j : FieldSlot P.k) :
    NativePrintedProbeBook.precise (family I X xm p) (probeH P X xm p) (probeDelta P X xm p) j =
      NativeProbeParameters.precision ((family I X xm p).proposal j) (Family.width (N:=N) j) := by
  unfold NativePrintedProbeBook.precise NativeProbeParameters.precision D
  rw [familyBad P X xm p mainBad j]
  rfl

def checked (p : Probes I X xm) (main : mainSetup X) (aux : auxSetup P)
    (mainBad : X.bad = bad Main)
    (draw : ∀ (j : FieldSlot P.k) (q : Fin (p.count j)),
      ∃ s ∈ ProbePopulation.trials
        (ProbePrintedWindow.xNat (NativeProbeParameters.precision ((family I X xm p).proposal j)
          (Family.width (N:=N) j))) ((family I X xm p).level j+2),
        ProbePopulation.proposal (ProbeRootEnumeration.roots ((family I X xm p).proposal j).f) s =
          some ((family I X xm p).probes j q))
    (usable : ∀j, SignedCertificates.Usable ((family I X xm p).proposal j).beta
      ((family I X xm p).proposal j).f ((family I X xm p).proposal j).A
      (keep ((family I X xm p).proposal j)) ((family I X xm p).probes j)) :
    PhysicalNativeSetup.Checked I X xm p where
  guard := guards P X xm p main aux
  book := NativePrintedProbeBook.book (family I X xm p) (probeH P X xm p) (probeDelta P X xm p) (by
    intro j q
    rw [precision_is_printed P X xm p mainBad j]
    exact draw j q)
  usable j := by
    rw [familyBad P X xm p mainBad j]
    exact usable j
  nonzeroBad j := by
    rw [familyBad P X xm p mainBad j]
    exact NativeSylvesterNonzero.bad_ne_zero ((family I X xm p).proposal j) one_ne_zero

end Checked
end NativeProbeCheckedFamily
