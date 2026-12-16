module

public import LateCertifiedMatrix
public import RetainedBitRationalPreparation
public import RetainedBitReturnDebit

@[expose] public section

/-! Astra 6.2. Run the sequential sparse solver directly on public keyed
occurrences. The emitted table, mark, and four fair scalar blocks have
the certified run's pointwise behavior on every certified history. -/
noncomputable section
namespace LatePublicSparseErasure
open NativeMixedPrepared NativeMixedLedger NativeObservedArchive NativeSparseReady
open PhysicalPublicContinuation PhysicalNativeGate
open RetainedSparseAssembly RetainedMatrixCompact
open SparseSequentialProducts SparseSequentialBits SparseSolverField SparsePrintedIteration
open scoped Classical
set_option maxHeartbeats 5500000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4096

variable {X : Type*}

def keys (code : X → ℕ) (table : List (List X)) :=
  SparseOrderedColumns.ordered code table.flatten

def supports (code : X → ℕ) (table : List (List X)) (m : ℕ) :
    Fin m → List (Fin (keys code table).length) :=
  let data := table.toArray
  let cs := keys code table
  let dataCodes := (cs.map code).toArray
  let lookup := SparseOrderedColumns.lookup (fun i : Fin cs.length =>
    dataCodes[i.val]'(by simpa only [dataCodes,List.size_toArray,List.length_map] using i.isLt))
  fun i => (data[i.val]?.getD []).filterMap (fun c => lookup (code c))

def raw {k : ℕ} (code : X → ℕ) (table : List (List X)) (m mark : ℕ)
    (d e v u : SparseSequentialBits.Tape k) : Option (List (ℕ × ZMod 2)) :=
  let n := (keys code table).length
  let rs := supports code table m
  let cs := SparseSupportTranspose.columns rs
  let w := width m
  (SparseBitSeed.search w (SparseBitSeed.candidates w)).bind fun f =>
    SparseSequentialTrial.trial f m n (edges rs) (edges cs.get) mark d e v u

private theorem edge_cast {m m' n n' : ℕ} (hm : m'=m) (hn : n'=n)
    (r : Fin m → List (Fin n)) :
    edges (fun i : Fin m' => (r (finCongr hm i)).map (finCongr hn.symm)) = edges r := by
  subst m'
  subst n'
  simp [finCongr]

private theorem coord_cast {m m' : ℕ} (hm : m'=m) {Y : Type*} (r : Fin m → Y) :
    coordinates (r ∘ finCongr hm) = coordinates r := by
  subst m'
  rfl

section Compact
open KalaiCompositeHalving KalaiAdaptiveTranscript
variable {u v m : ℕ} [Fact (2<u)] [Fact (2<v)]
variable {F B Payload Result Aux : Type*} {K Atom Probe : F→Type*}
  [∀ f, Field (K f)] [∀ f, NumberField (K f)] [∀ f, Fintype (Probe f)]
variable {L : Log (NormRep u v) Payload Result m}
variable (D : Data (N:=u*v) (F:=F) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) (Aux:=Aux) L)

private theorem support_exact :
    supports D.code D.flagTable D.rawRows.length = D.rowCodes := by
  unfold Data.rowCodes
  rw [SparsePrintedIteration.buffer_eq]
  funext i
  have inTable : i.val < D.flagTable.toArray.size := by
    simpa only [List.size_toArray, Data.flagTable, List.length_map] using i.isLt
  change (D.flagTable.toArray[i.val]?.getD []).filterMap D.lookup =
    (D.flagTable.toArray[i.val]'inTable).filterMap D.lookup
  rw [getElem?_pos D.flagTable.toArray i.val inTable,Option.getD_some]

theorem raw_exact (rank : Fin L.retained.length) (t : D.compact.SolverBits) :
    raw D.code D.flagTable D.rawRows.length rank.val
      (coordinates t.1.1) (coordinates t.1.2) (coordinates t.2.1) (coordinates t.2.2) =
        RetainedBitImplementation.run D.compact D.pattern rank t := by
  let I := D.compact
  have mr : Fintype.card I.Rows = D.rawRows.length := Fintype.card_fin _
  have nc : Fintype.card I.Columns = D.liveKeys.length := Fintype.card_fin _
  have fw : forwardEdges D.pattern = edges D.rowCodes := by
    exact edge_cast mr nc D.rowCodes
  have bw : backwardEdges D.pattern = edges (SparseSupportTranspose.columns D.rowCodes).get := by
    exact edge_cast nc mr (SparseSupportTranspose.columns D.rowCodes).get
  have inMark : (D.pattern.rowOrder (I.privateRank rank)).val = rank.val := rfl
  have cd : coordinates (t.1.1 ∘ D.pattern.rowOrder.symm) = coordinates t.1.1 :=
    coord_cast mr t.1.1
  have ce : coordinates (t.1.2 ∘ D.pattern.colOrder.symm) = coordinates t.1.2 :=
    coord_cast nc t.1.2
  have cv : coordinates (t.2.1 ∘ D.pattern.rowOrder.symm) = coordinates t.2.1 :=
    coord_cast mr t.2.1
  have cu : coordinates (t.2.2 ∘ D.pattern.rowOrder.symm) = coordinates t.2.2 :=
    coord_cast mr t.2.2
  unfold raw RetainedBitImplementation.run
  dsimp only
  rw [support_exact, fw, bw, inMark, cd, ce, cv, cu]
  change (SparseBitSeed.search (width D.rawRows.length) _).bind _ =
    (SparseBitSeed.search (width (Fintype.card I.Rows)) _).bind _
  exact congrArg₂ (fun rows cols =>
    (SparseBitSeed.search (width rows) (SparseBitSeed.candidates (width rows))).bind (fun f =>
      SparseSequentialTrial.trial f rows cols (edges D.rowCodes)
        (edges (SparseSupportTranspose.columns D.rowCodes).get) rank.val
        (coordinates t.1.1) (coordinates t.1.2) (coordinates t.2.1) (coordinates t.2.2)))
    mr.symm nc.symm
def selectedPayload (D : Data (N:=u*v) (F:=F) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) (Aux:=Aux) L)
    (out : MainPrivateObservedLedger.ObservedOutput (FieldIndex:=F) (B:=B) (K:=K)
      (Atom:=Atom) (Probe:=Probe) (Aux:=Aux) L) : List (ℕ × ZMod 2) :=
  coordinates (fun j => if D.compact.rowID (D.pattern.rowOrder.symm j) ∈ out.rows then 1 else 0)

theorem returned_payload (ready : D.compact.Ready) (pos : 0<L.retained.length)
    (rank : Fin L.retained.length) (t : D.compact.SolverBits) :
    RetainedBitImplementation.run D.compact D.pattern rank t =
      (RetainedLogSolver.returned D.compact ready D.pattern pos rank t).map (selectedPayload D) := by
  rw [RetainedBitImplementation.exact_run D.compact D.pattern pos]
  unfold RetainedLogSolver.returned
  split
  · rename_i eq
    rw [eq]
    rfl
  · rename_i x eq
    change (RetainedLogSolver.solveVector D.compact D.pattern (RetainedLogSolver.seed D.compact pos) rank t).map
      (fun x => coordinates (x ∘ D.pattern.rowOrder.symm)) =
      some (coordinates (fun j => if D.compact.rowID (D.pattern.rowOrder.symm j) ∈ D.compact.decode x then 1 else 0))
    rw [eq]
    change some (coordinates (x ∘ D.pattern.rowOrder.symm)) =
      some (coordinates (fun j => if D.compact.rowID (D.pattern.rowOrder.symm j) ∈ D.compact.decode x then 1 else 0))
    apply congrArg (fun f => some (coordinates f))
    funext i
    let j := D.pattern.rowOrder.symm i
    change x j = if D.compact.rowID j ∈ D.compact.decode x then 1 else 0
    have selected := D.compact.row_selected x j
    by_cases yes : x j=1
    · rw [if_pos (selected.mpr yes)]
      exact yes
    · rw [if_neg (fun h => yes (selected.mp h))]
      apply ZMod.val_injective 2
      have small := ZMod.val_lt (x j)
      have neq : (x j).val ≠ 1 := fun hh => yes (ZMod.val_injective 2 (by
        rw [ZMod.val_one_eq_one_mod]
        exact hh))
      have zero : (x j).val=0 := by omega
      simpa using zero

end Compact

section Physical
open NativeFixedLedger
open MainPrivatePostQuota MainPrivateEpochProbability
variable {u v s rawCount : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (idx : ℕ) (F : Family (u*v) s) (L : Hist u v rawCount) (w : PivotRows s)

def table :=
  RetainedBitRationalPreparation.expandedFlags F (archive L w)

def rowCount := L.retained.length+w.length

def replay {k : ℕ} (mark : KalaiExactCoin.Word (Nat.clog 2 (8*LatePrivateColumnBudget.pages F idx)))
    (d e v' u' : SparseSequentialBits.Tape k) : Option (List (ℕ × ZMod 2)) :=
  raw (RetainedColumnCodes.code F.probeCount) (table F L w) (rowCount L w)
    ((KalaiExactCoin.binaryDecode _) mark).val d e v' u'

variable (G : NativeMixedPrepared.Family.Guards F)
variable (T : NativeMixedPrepared.Family.ProbeBook F) (use : Usable F)
variable (h : LateCertifiedMatrix.Valid idx F L w)

abbrev shape := (codedData F L w G h.pu h.au h.rows).compact

theorem table_exact :
    table F L w=(codedData F L w G h.pu h.au h.rows).flagTable :=
  (RetainedBitRationalPreparation.expanded_flags F (archive L w)).trans
    (RetainedBitPreparation.physical_flags F L w G h.pu h.au h.rows)

theorem replay_matches (t : (LateCertifiedMatrix.native idx F G T use L w h).Tape) :
    replay idx F L w t.1 (coordinates t.2.1.1) (coordinates t.2.1.2)
      (coordinates t.2.2.1) (coordinates t.2.2.2) =
      RetainedBitReturnDebit.publicBits (shape idx F L w G h)
        (codedData F L w G h.pu h.au h.rows).pattern _ h.filled t := by
  let D := codedData F L w G h.pu h.au h.rows
  let rank := RetainedLogSolver.mark (LatePrivateColumnBudget.pages F idx) h.filled t.1
  have tm : table F L w=D.flagTable := table_exact idx F L w G h
  have rm : rowCount L w=D.rawRows.length := by
    simp only [rowCount,Data.rawRows,RetainedMatrixCompact.rowList,List.length_append,List.length_map]
    change L.retained.length+w.length=L.retained.length+(w.map (Prod.fst ∘ Prod.fst)).length
    rw [List.length_map]
  unfold replay RetainedBitReturnDebit.publicBits
  rw [tm,rm]
  change raw D.code D.flagTable D.rawRows.length rank.val _ _ _ _ = _
  exact raw_exact D rank t.2

theorem native_success (t : (LateCertifiedMatrix.native idx F G T use L w h).Tape) :
    replay idx F L w t.1 (coordinates t.2.1.1) (coordinates t.2.1.2)
      (coordinates t.2.2.1) (coordinates t.2.2.2) ≠ none ↔
      ReplySuccess ((LateCertifiedMatrix.native idx F G T use L w h).run t) := by
  rw [replay_matches idx F L w G T use h]
  change _ ↔ ReplySuccess (PhysicalCompletedSolve.reply _)
  rw [PhysicalCompletedSolve.reply_ok]
  exact RetainedBitReturnDebit.same_return
    (shape idx F L w G h) (codedData F L w G h.pu h.au h.rows).pattern
    (codedReady F L w G T h.pu h.au h.rows h.seen use) _ h.filled t
theorem native_payload (t : (LateCertifiedMatrix.native idx F G T use L w h).Tape) :
    replay idx F L w t.1 (coordinates t.2.1.1) (coordinates t.2.1.2)
      (coordinates t.2.2.1) (coordinates t.2.2.2) =
      ((LateCertifiedMatrix.native idx F G T use L w h).run t).output.map
        (selectedPayload (codedData F L w G h.pu h.au h.rows)) := by
  let D := codedData F L w G h.pu h.au h.rows
  let R := codedReady F L w G T h.pu h.au h.rows h.seen use
  let mark := RetainedLogSolver.mark (LatePrivateColumnBudget.pages F idx) h.filled t.1
  have pos : 0<L.retained.length := by rw [h.filled]; positivity
  rw [replay_matches idx F L w G T use h]
  change RetainedBitImplementation.run D.compact D.pattern mark t.2 =
    (PhysicalCompletedSolve.reply (N:=u*v)
      (RetainedLogSolver.returned D.compact R D.pattern pos mark t.2)).output.map (selectedPayload D)
  have reply {A : Type} (a : Option A) : (PhysicalCompletedSolve.reply (N:=u*v) a).output=a := by
    cases a <;> rfl
  rw [reply]
  exact returned_payload D R pos mark t.2

end Physical

end LatePublicSparseErasure
set_option linter.hashCommand false in
#print axioms LatePublicSparseErasure.native_success

set_option linter.hashCommand false in
#print axioms LatePublicSparseErasure.native_payload
