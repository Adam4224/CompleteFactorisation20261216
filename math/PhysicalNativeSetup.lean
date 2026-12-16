module

public import NativeSlotBridge
public import PhysicalColumnAllowance

@[expose] public section

/-! Astra 6.2. A fixed ordered tuple of auxiliary polynomial proposals,
their actual prime and offset draws, and the field and probe data
available before a private row is sampled. -/
noncomputable section
namespace PhysicalNativeSetup
open NativeMixedLedger NativeMixedPrepared NativeActualMixedArchive NativePhysicalPrepared
open AuxiliaryPrintedProfile AuxiliaryPrintedScales PhysicalPivotCoverage
open PrivateAddressedSlots Polynomial
open scoped Classical

structure Pool (N : ℕ) where
  m : ℕ
  degree : m+2=ActualFieldDegree.degree AuxiliaryPrintedProfile.d N
  binary : Polynomial (ZMod 2)
  monic : binary.Monic
  irreducible : Irreducible binary
  binaryDegree : binary.natDegree=m+2
  k : ℕ
  slot : Fin k→Slot N m binary
  admitted : ∀f,(slot f).admitted

variable {N : ℕ} (P : Pool N)
def Pool.aux : Fin P.k→AuxDraw N P.m :=
  AuxDraw.fromSlots P.slot P.admitted P.monic P.irreducible P.binaryDegree
def Pool.fields := List.ofFn (fun i : Fin P.k=>i)
def Pool.covers := ∀p : ℕ,p.Prime → AuxiliaryExecutedFrame.baseCap N<p → p≤parentCap AuxiliaryPrintedFieldSupply.first N →
  ∃f : Fin P.k,(P.slot f).clean p

variable (X : Context N) (xm : PhysicalRetainedLedger.admissible X)
abbrev main := NativePhysicalPrepared.proposal X xm.1 xm.2.1
abbrev build (count : FieldSlot P.k→ℕ) (probes : (j : FieldSlot P.k)→Fin (count j)→
      SignedCertificates.Probe (combinedProposal (main X xm) P.aux j).f) :=
  combined (main X xm) X.bad P.aux count probes

structure Probes where
  count : FieldSlot P.k→ℕ
  draws : (j : FieldSlot P.k)→Fin (count j)→SignedCertificates.Probe (combinedProposal (main X xm) P.aux j).f

variable (p : Probes P X xm)
abbrev family := build P X xm p.count p.draws

structure Checked where
  guard : NativeMixedPrepared.Family.Guards (family P X xm p)
  book : NativeMixedPrepared.Family.ProbeBook (family P X xm p)
  usable : ∀j,SignedCertificates.Usable ((family P X xm p).proposal j).beta
    ((family P X xm p).proposal j).f ((family P X xm p).proposal j).A
    (NativePhysicalPrepared.keep ((family P X xm p).bad j)) ((family P X xm p).probes j)
  nonzeroBad : ∀j,(family P X xm p).bad j≠0

theorem auxData : PhysicalArchiveHigh.data (family P X xm p) = fun f=>(P.slot f).data := rfl
theorem allListed (f : Fin P.k) : f∈P.fields := List.mem_ofFn.mpr ⟨f,rfl⟩
theorem leading (f : Fin P.k) : (PhysicalArchiveHigh.data (family P X xm p) f).form
    (Fin.last (PhysicalArchiveHigh.data (family P X xm p) f).degree)∣
    (PhysicalArchiveHigh.data (family P X xm p) f).bad :=
  (P.admitted f).2.2.2.2.2.2
end PhysicalNativeSetup
