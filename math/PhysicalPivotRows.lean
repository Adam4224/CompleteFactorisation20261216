module

public import PhysicalPivotPool
public import PhysicalPivotIdentity
public import AuxiliaryReturnedIdealParity
public import PhysicalRetainedLedger

@[expose] public section

/-! Astra 6.2. An actual ordered auxiliary pool provides the signed
high-prime identity block, even if an earlier analytically bad field
finishes before the witness field. -/
noncomputable section
namespace PhysicalPivotRows
open PhysicalPivotPool MainInternalRequestLoop RetainedPivotQueue KalaiAdaptiveTranscript
open FifthSignedSourceWord FifthRationalLedger AuxiliaryExecutedFrame
open AuxiliaryPrintedProfile AuxiliaryPrintedFieldSupply FifthSourcePublicRow
open PrivateWordProduct PrintedPublicMatrixLayout
open scoped Classical
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096

variable {N n : ℕ} {Obs R : Type*} {F : Type} [Fintype F] (field : F→FieldData)
variable (fields : List F) (L : Log Obs Records R n) (b : Book field N L)

theorem columns (ids : F→ℕ) (lead : ∀ f∈fields,(field f).form (Fin.last (field f).degree)∣(field f).bad)
    {ws} (ret : execute field N fields L b=.row ws) :
    ∀pe f W,(pe,f,W)∈ws →
      (∀q : ℕ,baseCap N<q →
        ((exponentVector ((W.map (correction (ids f))).flatten) (.prime q):ℤ):ZMod 2)=if q=pe.1 then 1 else 0) ∧
      (∀q : ℕ,q.Prime → baseCap N<q → ¬(q:ℤ)∣(field f).bad →
        (∀s : ZMod q,publicColumn (field f).form W q s=0) ∧
        (W.map (fun a=>((FieldIncidences.norm (field f).form a.point).factorization q:ZMod 2))).sum=0) := by
  intro pe f W inc
  obtain ⟨_,_,mem,t,done⟩ := actualSource field fields L b ret inc
  exact ⟨PhysicalPivotIdentity.actual (field f).form (field f).bad (ids f) t W done,
    AuxiliaryReturnedIdealParity.sourceColumns (field f).form (field f).bad t W done (lead f mem)⟩

theorem one_for_each {ws} (ret : execute field N fields L b=.row ws) (p : ℕ) (needed : p∈demanded N L) :
    ∃! e : (ℕ×ℕ)×(F×Word),e∈ws ∧ e.1.1=p := by
  have listed := RetainedPivotExecution.requested (LocalTape field N) (trial field N) fields L b ret
  obtain ⟨t,hit,eq⟩ := List.mem_map.mp (listed.1.symm ▸ needed)
  refine ⟨t,⟨hit,eq⟩,?_⟩
  rintro x ⟨xmem,xeq⟩
  exact List.inj_on_of_nodup_map listed.2 xmem hit (xeq.trans eq.symm)
end PhysicalPivotRows
