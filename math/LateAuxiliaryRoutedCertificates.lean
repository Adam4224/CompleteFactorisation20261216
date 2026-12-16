module

public import LateAuxiliaryRoutedPivot
public import LateAuxiliaryReturnedWord
public import LateAuxiliaryReturnedColumns
import all PrivatePhysicalColumns

@[expose] public section

/-! Astra 6.2. Preserve the individual selected field address and the
routed word's norm and column certificates through the ordered pivot queue. -/
noncomputable section
namespace LateAuxiliaryRoutedCertificates
open Finset FifthIncoming FifthIncomingPublic LateAuxiliarySchedule
open LateAuxiliaryOrderedPivot (Draw LocalTape trial)
open LateAuxiliaryRoutedPivot (Book run)
open LateAuxiliaryExecutedTree (SourceTape source)
open RetainedPivotExecution (firstWord returns_source)
open LateAuxiliaryPivotQueue (demanded)
open KalaiAdaptiveTranscript
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open MainParentChildIncidences (tapeForm)
open MainReturnedNormFactors (ValidNorm)
open FifthSignedSourceWord (correction)
open FifthSourcePublicRow (publicColumn)
open FifthRationalLedger
open private listWitness from PrivatePhysicalColumns
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 4096

variable {j N n l : ℕ} [NeZero N] {I : Type} [Fintype I] {Obs Res : Type*}
variable (fields : I→Draw) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : I→ℤ)
variable (L : Log Obs Records Res l) (indices : List I)

abbrev Fval (i : I) := tapeForm (fields i).1 (fields i).2.1 (f (fields i).1 (fields i).2.1) (fields i).2.2

theorem selected (bits : Book (j:=j) (N:=N) fields L) {rows : List ((ℕ×ℕ)×(I×Word))}
    (ret : run (j:=j) (N:=N) fields f bad indices L bits=.row rows)
    {pe : ℕ×ℕ} {i : I} {W : Word} (h : (pe,i,W)∈rows) :
    pe.2=1 ∧ pe.1∈demanded j N L ∧ i∈indices ∧
      PhysicalAcceptedMoments.accept (N:=N) (fields i).1 (fields i).2.1 (f (fields i).1 (fields i).2.1) (fields i).2.2 ∧
      ∃t : LocalTape j N fields pe.1 i,
        source j N (fields i).1 (fields i).2.1 pe.1 (Fval fields f i) (bad i) t=.row W := by
  obtain ⟨task,tape,hit⟩ := listWitness (fun p=>(a : I)→LocalTape j N fields p a)
    (fun p b=>firstWord (LocalTape j N fields) (trial (j:=j) (N:=N) fields f bad) p b indices)
    (RetainedPivotTasks.tasks (demanded j N L)) bits rows ret pe (i,W) h
  obtain ⟨p,member,eq⟩:=List.mem_map.mp task
  subst pe
  obtain ⟨slot,read⟩ := returns_source (LocalTape j N fields) (trial (j:=j) (N:=N) fields f bad) p tape indices i W hit
  unfold trial at read
  dsimp only at read
  match e : PhysicalFieldSetup.run (N:=N) (fields i).1 (fields i).2.1 (f (fields i).1 (fields i).2.1) (fields i).2.2 with
  | .failed => rw [e] at read; cases read
  | .factor d hd => rw [e] at read; cases read
  | .row G =>
    rw [e] at read
    have val := PhysicalFieldSetup.returned _ _ _ _ _ e
    rw [val.coefficients] at e read
    exact ⟨rfl,member,slot,e,tape i,read⟩

theorem certificates (bits : Book (j:=j) (N:=N) fields L) {rows : List ((ℕ×ℕ)×(I×Word))}
    (ret : run (j:=j) (N:=N) fields f bad indices L bits=.row rows)
    (rough : ∀q : ℕ,q.Prime → q≤parentAt j (first j) N → ¬q∣N)
    (lead : ∀i∈indices,(Fval fields f i) (Fin.last (n+2))∣bad i) (code : I→ℕ) :
    rows.map (fun r=>r.1.1)=demanded j N L ∧ (rows.map (fun r=>r.1.1)).Nodup ∧
    ∀pe i W,(pe,i,W)∈rows → pe.2=1 ∧ i∈indices ∧
      (∀a∈W,IsUnit (evalAtom N (fields i).1 (fields i).2.1 a) ∧ ValidNorm (Fval fields f i) a) ∧
      rationalValue N (fields i).1 W*fieldValue N (fields i).1 (fields i).2.1 W=1 ∧
      (∀q : ℕ,baseCut j N<q →
        ((PrintedPublicMatrixLayout.exponentVector ((W.map (correction (code i))).flatten) (.prime q):ℤ):ZMod 2)=
          if q=pe.1 then 1 else 0) ∧
      (∀q : ℕ,q.Prime → baseCut j N<q → ¬(q:ℤ)∣bad i →
        (∀s : ZMod q,publicColumn (Fval fields f i) W q s=0) ∧
        (W.map (fun a=>((FieldIncidences.norm (Fval fields f i) a.point).factorization q:ZMod 2))).sum=0) := by
  have logged := RetainedPivotTasks.requested (LocalTape j N fields) (trial (j:=j) (N:=N) fields f bad)
    indices (demanded j N L) bits ret
  refine ⟨logged,logged ▸ LateAuxiliaryPivotQueue.unique j N L,?_⟩
  intro pe i W h
  obtain ⟨exp,_,slot,accept,t,yes⟩ := selected fields f bad L indices bits ret h
  have setup := PhysicalFieldSetup.returned _ _ _ _ _ accept
  obtain ⟨units,product,_,norms⟩ := LateAuxiliaryReturnedWord.product (Fval fields f i) (bad i) t W setup.qUnit rough yes
  exact ⟨exp,slot,fun a ha=>⟨units a ha,norms a ha⟩,product,
    LateAuxiliaryReturnedColumns.highRational (Fval fields f i) (bad i) (code i) t W yes,
    LateAuxiliaryReturnedColumns.sourceColumns (Fval fields f i) (bad i) t W yes (lead i slot)⟩

end LateAuxiliaryRoutedCertificates
set_option linter.hashCommand false in
#print axioms LateAuxiliaryRoutedCertificates.certificates
