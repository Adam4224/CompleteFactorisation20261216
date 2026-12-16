module

public import NativeSparseReady
public import Mathlib.Data.List.FinRange

@[expose] public section

/-! Astra 6.2. Materialize the exact sparse column flags by streaming
the retained rows and actual pivot records in physical order. The
reindexed ledger is used in the proof of equality, not in this pass. -/
noncomputable section
namespace RetainedBitPreparation
open NativeMixedLedger NativeFixedLedger NativeObservedArchive NativeSparseReady
open NativeSparseIdealEntries NativePrintedExtras
open RetainedSparseAssembly RetainedMatrixCompact
open KalaiAdaptiveTranscript KalaiCompositeHalving PublicDependencyLedger
open scoped Classical NumberField
set_option maxHeartbeats 5400000
set_option maxRecDepth 15000

variable {N k : ℕ} [NeZero N]

def rational (F : Family N k) (j : FieldSlot k) (record : PrivateWordProduct.Records) :
    List (MatrixKey F×ZMod 2) :=
  let sparse := NativePhysicalExponents.sparse (slotID j) record
  sparse.support.toList.map (fun b=>(.certificate (.rational b),sparse b))

def allowed (F : Family N k) (j : FieldSlot k) (p : ℕ) : Prop :=
  p.Prime ∧ PublicIdealParity.goodPrime (F.proposal j).g (F.proposal j).A p ∧
    NativePhysicalPrepared.keep (F.bad j) p

def ideal (F : Family N k) (j : FieldSlot k) (record : PrivateWordProduct.Records) :
    List (MatrixKey F×ZMod 2) :=
  (rowEntries (allowed F j) record).map (fun z=>(.certificate (.ideal j z.1),z.2))

def probe (F : Family N k) (j : FieldSlot k) (record : PrivateWordProduct.Records) :
    List (MatrixKey F×ZMod 2) :=
  List.ofFn (fun q : F.Probe j =>
    (.certificate (.probe j q),PrivatePhysicalColumns.rowColumn record (fun W =>
      (W.map (fun a=>(NativeRowColumns.probeWeight (F.proposal j) (F.probes j q) a : ZMod 2))).sum)))

def row (F : Family N k) (j : FieldSlot k) (record : PrivateWordProduct.Records)
    (privateBit : Bool) : List (MatrixKey F×ZMod 2) :=
  rational F j record ++ ideal F j record ++ probe F j record ++ emittedNorm F record ++
    ([((.occurrence j : MatrixKey F), occurrences record),
      (.normSign,negativeOccurrences F j record),
      (.privateParity,if privateBit then 1 else 0)] : List (MatrixKey F×ZMod 2))

variable {raw : ℕ} (A : Archive raw k) (F : Family N k)

theorem row_exact (r : A.Row)
    (pu : (A.privateRows.map Prod.fst).Nodup)
    (au : (A.pivotRows.map (fun p=>p.1.1)).Nodup) :
    row F (A.origin r) (A.record r) (privateTag (Archive.rowEmbed A pu au r)) =
      NativeSparseCertificate.row A F r pu au := by
  have pol : (A.fieldProblem F (A.origin r)).g=(F.proposal (A.origin r)).g :=
    (F.proposal (A.origin r)).minpoly_beta
  have elig : NativeIdealSupport.eligible A F (A.origin r)=allowed F (A.origin r) := by
    funext p
    unfold NativeIdealSupport.eligible allowed
    rw [pol]
    rfl
  unfold row NativeSparseCertificate.row rational ideal probe emittedTail
  simp only [NativeSparseCertificate.rational, NativeSparseCertificate.ideal,
    NativeSparseCertificate.probe, NativeSparseCertificate.probeValue, Archive.sparse, NativeIdealSupport.entries,
    elig,Archive.fieldRecord,if_pos rfl,if_true]

def orderedRows : List A.Row :=
  (List.finRange A.privateRows.length).map Sum.inl ++ (List.finRange A.pivotRows.length).map Sum.inr

private theorem asRecords {X Y : Type*} (l : List X) (f : X→Y) :
    (List.finRange l.length).map (fun i=>f (l.get i))=l.map f := by
  rw [←List.ofFn_eq_map]
  exact List.ofFn_getElem_eq_map l f

theorem ordered_ids
    (pu : (A.privateRows.map Prod.fst).Nodup)
    (au : (A.pivotRows.map (fun p=>p.1.1)).Nodup) :
    (orderedRows A).map (Archive.rowEmbed A pu au) =
      A.privateRows.map (fun q=>Sum.inl q.1) ++ A.pivotRows.map (fun p=>Sum.inr p.1.1) := by
  simp only [orderedRows,List.map_append,List.map_map,Function.comp_def]
  change (List.finRange A.privateRows.length).map (fun i=>Sum.inl (A.privateRows.get i).1) ++
    (List.finRange A.pivotRows.length).map (fun i=>Sum.inr (A.pivotRows.get i).1.1)=_
  exact congrArg₂ List.append
    (asRecords A.privateRows (fun q=>Sum.inl q.1))
    (asRecords A.pivotRows (fun p=>Sum.inr p.1.1))

def flags : List (List (MatrixKey F)) :=
  A.privateRows.map (fun p=>SparseParityRuns.flags (RetainedColumnCodes.code F.probeCount) (row F none p.2 true)) ++
    A.pivotRows.map (fun p=>SparseParityRuns.flags (RetainedColumnCodes.code F.probeCount)
      (row F (some p.2.1) [(p.1,p.2.2)] false))

theorem flags_exact
    (pu : (A.privateRows.map Prod.fst).Nodup)
    (au : (A.pivotRows.map (fun p=>p.1.1)).Nodup) :
    flags A F=(orderedRows A).map (fun r=>SparseParityRuns.flags (RetainedColumnCodes.code F.probeCount)
      (NativeSparseCertificate.row A F r pu au)) := by
  simp only [flags,orderedRows,List.map_append,List.map_map,Function.comp_def,←row_exact]
  change A.privateRows.map (fun p=>SparseParityRuns.flags (RetainedColumnCodes.code F.probeCount) (row F none p.2 true)) ++
    A.pivotRows.map (fun p=>SparseParityRuns.flags (RetainedColumnCodes.code F.probeCount)
      (row F (some p.2.1) [(p.1,p.2.2)] false))=
    (List.finRange A.privateRows.length).map (fun i=>SparseParityRuns.flags (RetainedColumnCodes.code F.probeCount)
      (row F none (A.privateRows.get i).2 true)) ++
    (List.finRange A.pivotRows.length).map (fun i=>SparseParityRuns.flags (RetainedColumnCodes.code F.probeCount)
      (row F (some (A.pivotRows.get i).2.1) [((A.pivotRows.get i).1,(A.pivotRows.get i).2.2)] false))
  exact (congrArg₂ List.append
    (asRecords A.privateRows (fun p=>SparseParityRuns.flags (RetainedColumnCodes.code F.probeCount) (row F none p.2 true)))
    (asRecords A.pivotRows (fun p=>SparseParityRuns.flags (RetainedColumnCodes.code F.probeCount)
      (row F (some p.2.1) [(p.1,p.2.2)] false)))).symm

section Physical
variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)] {Result : Type*}
variable (G : Family (u*v) k) (L : PublicLog u v raw Result) (pivots : PivotRows k)
    (guards : NativeMixedPrepared.Family.Guards G)
    (pu : (L.retained.map Prod.fst).Nodup) (au : (pivots.map (Prod.fst ∘ Prod.fst)).Nodup)
    (rows : EvalRows G L pivots)

theorem physical_flags :
    flags (archive L pivots) G=(codedData G L pivots guards pu au rows).flagTable := by
  let D := codedData G L pivots guards pu au rows
  let a := archive L pivots
  let E := Archive.rowEmbed a pu au
  have ids : (orderedRows a).map E=D.rawRows := by
    refine (ordered_ids a pu au).trans ?_
    unfold RetainedSparseAssembly.Data.rawRows RetainedMatrixCompact.rowList
    change _ = L.retained.map (fun p=>Sum.inl p.1) ++
      (pivots.map (Prod.fst ∘ Prod.fst)).map Sum.inr
    simp only [a,archive,List.map_map,Function.comp_def]
  have localFlags (r : a.Row) :
      D.rowFlags (E r)=SparseParityRuns.flags (RetainedColumnCodes.code G.probeCount)
        (NativeSparseCertificate.row a G r pu au) := by
    unfold RetainedSparseAssembly.Data.rowFlags
    change SparseParityRuns.flags (RetainedColumnCodes.code G.probeCount)
      (NativeFixedProblem.extend E (fun r=>NativeSparseCertificate.row a G r pu au) [] (E r))=_
    rw [NativeFixedProblem.extend_image]
  rw [flags_exact a G pu au]
  change _ = D.flagTable
  rw [RetainedSparseAssembly.Data.flagTable,←ids,List.map_map]
  apply List.map_congr_left
  intro r _
  exact (localFlags r).symm

end Physical
end RetainedBitPreparation
#print axioms RetainedBitPreparation.physical_flags
