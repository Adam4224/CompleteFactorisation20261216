module

public import RetainedPivotExecution
public import AuxiliaryReturnedProduct
import all PrivatePhysicalColumns

@[expose] public section

/-! Astra 6.2. The actual ordered public pivot pool, with the
numerical and modular data of every returned pivot in its own field. -/
noncomputable section
namespace PhysicalPivotPool
open Finset RetainedPivotExecution RetainedPivotQueue KalaiAdaptiveTranscript
open AuxiliaryExecutedFrame AuxiliaryExecutedTree MainInternalRequestLoop MainInternalChildLoop
open AuxiliaryPrintedFieldSupply AuxiliaryPrintedProfile PrivateWordProduct FifthRationalLedger
open FifthPrintedStoppedSource MainReturnedNormFactors
open private listWitness from PrivatePhysicalColumns
open scoped Classical
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4096

structure FieldData where
  degree : ℕ
  Q : ℕ
  r : ℕ
  form : FieldIncidences.Form degree
  bad : ℤ

variable {N n : ℕ} {Obs R : Type*} {F : Type} [Fintype F] (field : F→FieldData)

private instance frameLive (N : ℕ) (R : Row) (D : Finset Point) (C : Type) [Nonempty C] :
    Nonempty (FrameTape N R D C) := by
  letI : Nonempty (Fin (FifthOwnRawSearch.rankSpace D.card)) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  unfold FrameTape RoutedSourceTransaction.SearchTape RoutedSourceTransaction.RankBlock Block
  infer_instance

private instance familyLive (N Q r : ℕ) : ∀rs,Nonempty (FamilyTape N Q r rs)
  | [] => ⟨PUnit.unit⟩
  | R::rs => by
    letI := familyLive N Q r rs
    exact ⟨(Classical.choice inferInstance,fun _=>Classical.choice (frameLive ..))⟩

abbrev LocalTape (N p : ℕ) (f : F) := SourceTape N (field f).Q (field f).r p
instance localLive (N p : ℕ) (f : F) : Nonempty (LocalTape field N p f) := frameLive .. 

def trial (N p : ℕ) (f : F) (bits : LocalTape field N p f) : Outcome N Word :=
  source N (field f).Q (field f).r p (field f).form (field f).bad bits

abbrev Book (N : ℕ) (L : Log Obs Records R n) := RetainedPivotExecution.Tape (N:=N) (LocalTape field N) L
def execute (N : ℕ) (fields : List F) (L : Log Obs Records R n) (b : Book field N L) :=
  RetainedPivotExecution.run (LocalTape field N) (trial field N) fields L b

theorem actualSource (fields : List F) (L : Log Obs Records R n) (b : Book field N L)
    {ws} (ret : execute field N fields L b=.row ws) {pe : ℕ×ℕ} {f : F} {W : Word}
    (hit : (pe,f,W)∈ws) : pe.2=1 ∧ pe.1∈demanded N L ∧ f∈fields ∧
      ∃c : LocalTape field N pe.1 f, trial field N pe.1 f c=.row W := by
  obtain ⟨task,bits,done⟩ := listWitness (fun p=>(f : F)→LocalTape field N p f)
    (fun p h=>firstWord (LocalTape field N) (trial field N) p h fields) (tasks (N:=N) L) b ws ret pe (f,W) hit
  obtain ⟨p,member,eq⟩ := List.mem_map.mp task
  subst pe
  obtain ⟨belong,sourceRow⟩ := returns_source (LocalTape field N) (trial field N) p bits fields f W done
  exact ⟨rfl,member,belong,bits f,sourceRow⟩

theorem actualRows [NeZero N] (fields : List F) (L : Log Obs Records R n) (b : Book field N L)
    (units : ∀f∈fields,IsUnit ((field f).Q:ZMod N))
    (rough : ∀q : ℕ,q.Prime → q≤parentCap first N → ¬q∣N)
    {ws} (ret : execute field N fields L b=.row ws) :
    ws.map (fun r=>r.1.1)=demanded N L ∧ (ws.map (fun r=>r.1.1)).Nodup ∧
    ∀pe f W,(pe,f,W)∈ws → pe.2=1 ∧ f∈fields ∧
      (∀a∈W,IsUnit (evalAtom N (field f).Q (field f).r a)) ∧
      rationalValue N (field f).Q W*fieldValue N (field f).Q (field f).r W=1 ∧
      ((W.map Atom.rational).flatten.filter (fun v=>baseCap N<v.1))=[(pe.1,1)] ∧
      ∀a∈W,ValidNorm (field f).form a := by
  have ids := requested (LocalTape field N) (trial field N) fields L b ret
  refine ⟨ids.1,ids.2,?_⟩
  intro pe f W item
  obtain ⟨exp,_,member,t,eq⟩ := actualSource field fields L b ret item
  exact ⟨exp,member,AuxiliaryReturnedProduct.source (field f).form (field f).bad t W (units f member) rough eq⟩
end PhysicalPivotPool
