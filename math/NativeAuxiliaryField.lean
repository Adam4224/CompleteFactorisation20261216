module

public import NativePhysicalPrepared
public import NativeAuxiliaryBox
public import PhysicalPivotRows

@[expose] public section

/-! Astra 6.2. Auxiliary initialized fields use the sampled centered base,
offset and coefficient tape of the actual pivot pool. -/
noncomputable section
namespace NativeAuxiliaryField

open NativeInitializedField NativeRetainedField NativeReturnedBox NativeProbeHeight
open AuxiliaryPrintedProfile AuxiliaryPrintedScales PhysicalPivotPool
open FifthIncoming (fieldPrimes offsets)
open MainInternalRequestLoop (Atom Word)
open MainReturnedNormFactors (ValidNorm)
open scoped NumberField Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

def ofAux {N n : ℕ} {f₂ : Polynomial (ZMod 2)} (mo : f₂.Monic) (ir : Irreducible f₂)
    (degree : f₂.natDegree = n+2) (B : FifthIncomingPublic.BaseFamily N n (height d N) f₂)
    {Q r : ℕ} (hQ : Q ∈ fieldPrimes (height d N)) (hr : r ∈ offsets (height d N))
    (xs : List (Option ℤ)) : Proposal N n where
  Q := Q
  r := r
  base := B.form Q r
  tape := xs
  anchor := (B.valid Q hQ r hr).2.2.2.1
  binary := by
    rw [show FifthWindowCase.baseForm 2 (B.form Q r) = f₂ from (B.valid Q hQ r hr).2.2.2.2]
    exact ir
  binaryMonic := by
    rw [show FifthWindowCase.baseForm 2 (B.form Q r) = f₂ from (B.valid Q hQ r hr).2.2.2.2]
    exact mo
  binaryDegree := by
    rw [show FifthWindowCase.baseForm 2 (B.form Q r) = f₂ from (B.valid Q hQ r hr).2.2.2.2]
    exact degree

def pivotData {N n : ℕ} (P : Proposal N n) (bad : ℤ) : FieldData :=
  ⟨n+2, P.Q, P.r, P.form, bad⟩

theorem pivot_width {N n : ℕ} {Obs Result F : Type} [Fintype F]
    (field : F → PhysicalPivotPool.FieldData) (fields : List F)
    (L : KalaiAdaptiveTranscript.Log Obs PrivateWordProduct.Records Result n)
    (bits : PhysicalPivotPool.Book field N L) {ws}
    (ret : PhysicalPivotPool.execute field N fields L bits = .row ws)
    {pe : ℕ×ℕ} {f : F} {W : Word} (hit : (pe,f,W) ∈ ws) :
    Within (NativeAuxiliaryBox.sourceWidth N) W := by
  obtain ⟨_,_,_,t,done⟩ := PhysicalPivotPool.actualSource field fields L bits ret hit
  exact NativeAuxiliaryBox.source (field f).form (field f).bad t W done

theorem pivot_factors {N n : ℕ} {Obs Result F : Type} [Fintype F]
    (field : F → PhysicalPivotPool.FieldData) (fields : List F)
    (L : KalaiAdaptiveTranscript.Log Obs PrivateWordProduct.Records Result n)
    (bits : PhysicalPivotPool.Book field N L) {ws}
    (ret : PhysicalPivotPool.execute field N fields L bits = .row ws)
    {pe : ℕ×ℕ} {f : F} {W : Word} (hit : (pe,f,W) ∈ ws) :
    ∀ a ∈ W, ValidNorm (field f).form a ∧
      AuxiliaryReturnedFactors.ValidRational
        (parentCap AuxiliaryPrintedFieldSupply.first N) (field f).Q (field f).r a := by
  obtain ⟨_,_,_,t,done⟩ := PhysicalPivotPool.actualSource field fields L bits ret hit
  exact (AuxiliaryReturnedFactors.sourceValid (field f).form (field f).bad t W done).1

end NativeAuxiliaryField
