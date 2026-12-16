module

public import NativeMixedPrepared

@[expose] public section

/-! Astra 6.2. Preserve the actual sampled centered bases, offsets and polynomial
tapes of the main field and each physical auxiliary slot. -/
noncomputable section
namespace NativeActualMixedArchive
open NativeInitializedField NativeMixedLedger
open PhysicalPivotPool AuxiliaryPrintedScales AuxiliaryPrintedProfile
open FifthIncoming (fieldPrimes offsets)
open Polynomial KalaiCompositeRow KalaiCompositeHalving
open scoped Classical NumberField

structure AuxDraw (N n : ℕ) where
  binary : Polynomial (ZMod 2)
  monic : binary.Monic
  irreducible : Irreducible binary
  degree : binary.natDegree = n+2
  centered : FifthIncomingPublic.BaseFamily N n (height d N) binary
  Q : ℕ
  r : ℕ
  primeDraw : Q ∈ fieldPrimes (height d N)
  offsetDraw : r ∈ offsets (height d N)
  tape : List (Option ℤ)
  bad : ℤ

namespace AuxDraw
variable {N n : ℕ} (D : AuxDraw N n)

def proposal := NativeAuxiliaryField.ofAux D.monic D.irreducible D.degree D.centered D.primeDraw D.offsetDraw D.tape
def data := NativeAuxiliaryField.pivotData D.proposal D.bad

end AuxDraw

def level (m n k : ℕ) : FieldSlot k → ℕ
  | none => m
  | some _ => n

def combinedProposal {N m n k : ℕ} (main : Proposal N m) (aux : Fin k → AuxDraw N n) :
    (j : FieldSlot k) → Proposal N (level m n k j)
  | none => main
  | some f => (aux f).proposal

def combined {N m n k : ℕ} (main : Proposal N m) (mainBad : ℤ) (aux : Fin k → AuxDraw N n)
    (count : FieldSlot k → ℕ)
    (probes : (j : FieldSlot k) → Fin (count j) →
      SignedCertificates.Probe (combinedProposal main aux j).f) : Family N k where
  level := level m n k
  proposal := combinedProposal main aux
  bad j := match j with
    | none => mainBad
    | some f => (aux f).bad
  probeCount := count
  probes := probes

def privateValue {u v raw : ℕ} [Fact (2<u)] [Fact (2<v)] (ends : Fin raw → Classes u v) :
    Fin raw → ZMod (u*v) := fun i => (canonical (ends i)).norm

end NativeActualMixedArchive
