module

public import NativeProbeContent
public import NativeSlotBridge

@[expose] public section

/-! Astra 6.2. The main field and the unchanged auxiliary tuple carry the
same physically computed primitive-polynomial bad integer on both sides
of the pivot executor and the sparse public ledger. -/
noncomputable section
namespace NativeProbePhysicalSlots

open NativeInitializedField NativeProbeParameters NativeMixedLedger NativeActualMixedArchive
open PhysicalPivotCoverage Polynomial
open scoped Classical NumberField
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000

variable {N m n k : ℕ} {b : Polynomial (ZMod 2)}

def initialized (s : Slot N n b) : Slot N n b :=
  { s with bad := NativeSylvester.bad n (NativeSampledPolynomial.ofForm s.data.form) 1 }

@[simp] theorem initialized_clean (s : Slot N n b) (p : ℕ) :
    (initialized s).clean p ↔ s.clean p := Iff.rfl

theorem initialized_admitted (s : Slot N n b) (h : s.admitted)
    (mo : b.Monic) (ir : Irreducible b) (degree : b.natDegree=n+2) :
    (initialized s).admitted := by
  let _P := (AuxDraw.fromSlot s h mo ir degree).proposal
  obtain ⟨hQ,hr,qU,supp,len,tape,_⟩ := h
  refine ⟨hQ,hr,qU,supp,len,tape,?_⟩
  exact NativeSylvesterGood.lead_dvd _P 1

@[simp] theorem initialized_bad (s : Slot N n b) (h : s.admitted)
    (mo : b.Monic) (ir : Irreducible b) (degree : b.natDegree=n+2) :
    (initialized s).bad = bad (AuxDraw.fromSlot (initialized s)
      (initialized_admitted s h mo ir degree) mo ir degree).proposal := rfl

def aux (slots : Fin k → Slot N n b) (h : ∀ i, (slots i).admitted)
    (mo : b.Monic) (ir : Irreducible b) (degree : b.natDegree=n+2) : Fin k → AuxDraw N n :=
  AuxDraw.fromSlots (fun i => initialized (slots i))
    (fun i => initialized_admitted (slots i) (h i) mo ir degree) mo ir degree

@[simp] theorem aux_data (slots : Fin k → Slot N n b) (h : ∀ i, (slots i).admitted)
    (mo : b.Monic) (ir : Irreducible b) (degree : b.natDegree=n+2) :
    (fun i => (aux slots h mo ir degree i).data) = fun i => (initialized (slots i)).data := rfl

def mixed (main : Proposal N m) (slots : Fin k → Slot N n b) (h : ∀ i, (slots i).admitted)
    (mo : b.Monic) (ir : Irreducible b) (degree : b.natDegree=n+2)
    (count : FieldSlot k → ℕ)
    (probes : (j : FieldSlot k) → Fin (count j) →
      SignedCertificates.Probe (combinedProposal main (aux slots h mo ir degree) j).f) : Family N k :=
  combined main (bad main) (aux slots h mo ir degree) count probes

@[simp] theorem mixed_bad (main : Proposal N m) (slots : Fin k → Slot N n b) (h : ∀ i, (slots i).admitted)
    (mo : b.Monic) (ir : Irreducible b) (degree : b.natDegree=n+2)
    (count : FieldSlot k → ℕ)
    (probes : (j : FieldSlot k) → Fin (count j) →
      SignedCertificates.Probe (combinedProposal main (aux slots h mo ir degree) j).f) (j : FieldSlot k) :
    (mixed main slots h mo ir degree count probes).bad j =
      bad ((mixed main slots h mo ir degree count probes).proposal j) := by
  cases j <;> rfl

end NativeProbePhysicalSlots
