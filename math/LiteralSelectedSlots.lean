module

public import LiteralSelectedRows
public import LiteralArchiveProducts
import all KalaiCompositeRow

@[expose] public section

/-! Astra 6.2. The private indices are decoded from the selected solver
vector. Their order is the ordinary increasing absolute slot order. -/
namespace LiteralSelectedSlots
open LiteralSelectedRows LiteralArchiveSelection LiteralArchiveProducts
open NativeMixedLedger NativeFixedLedger NativeObservedArchive
open NativeSparseReady (codedReady)
open PhysicalPublicContinuation PhysicalNativeGate MainPrivatePostQuota
open MainPrivateEpochProbability MainPrivateObservedLedger KalaiAdaptiveTranscript
open KalaiCompositeRow RetainedMatrixCompact LatePublicSparseErasure Finset
open KalaiAdaptiveTranscript (hasSource)
open private check_sound from KalaiCompositeRow
open scoped Classical
set_option maxHeartbeats 7500000
set_option maxRecDepth 25000
set_option synthInstance.maxSize 4096

variable {u v raw k : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (idx : ℕ) (F : Family (u*v) k) (L : Hist u v raw) (w : PivotRows k)
variable (G : NativeMixedPrepared.Family.Guards F)
variable (h : LateCertifiedMatrix.Valid idx F L w)

theorem selected_eq (out : Output F L)
    (covered : out.rows ⊆ (D idx F L w G h).ledger.retained) :
    selected (LiteralSelectedRows.A L w) h.pu h.au (keep idx F L w h out)=out.rows := by
  refine Eq.trans ?_ (picked_keys idx F L w G h out covered)
  ext r
  simp only [selected,←picked_set,List.mem_toFinset,Finset.mem_map,List.mem_map,E]

theorem slots (out : Output F L)
    (covered : out.rows ⊆ (D idx F L w G h).ledger.retained) (a : ℕ) :
    a∈absolute (LiteralSelectedRows.A L w) (pickRows (LiteralSelectedRows.A L w) (selectedPayload (D idx F L w G h) out)) ↔
      ∃ i : selectedPrivate out.rows (privateRows L),(taggedSource L out.rows i).val=a := by
  rw [payload_matches idx F L w G h,absolute_mem (LiteralSelectedRows.A L w) h.pu h.au]
  constructor
  · rintro ⟨i,hi,mem⟩
    have selectedRow : Sum.inl i∈out.rows := by
      rw [←picked_keys idx F L w G h out covered]
      exact List.mem_toFinset.mpr mem
    have stored := row_from_retained (D idx F L w G h).compact (Sum.inl i) (covered selectedRow)
    have privateMem : (Sum.inl i : RowKey raw)∈privateRows L := Finset.mem_map.mpr ⟨i,private_mem.mp stored,rfl⟩
    have sel : Sum.inl i∈selectedPrivate out.rows (privateRows L) := by
      simpa only [KalaiCompositeRow.selectedPrivate,mem_filter] using And.intro selectedRow privateMem
    let t : selectedPrivate out.rows (privateRows L) := ⟨Sum.inl i,sel⟩
    have key := (hasSource L out.rows t).choose_spec.2
    change Sum.inl (taggedSource L out.rows t)=Sum.inl i at key
    exact ⟨t,(congrArg Fin.val (Sum.inl.inj key)).trans hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨taggedSource L out.rows i,hi,by
      apply List.mem_toFinset.mp
      have key : Sum.inl (taggedSource L out.rows i)=i.val := (hasSource L out.rows i).choose_spec.2
      rw [picked_keys idx F L w G h out covered,key]
      have good := i.property
      simp only [KalaiCompositeRow.selectedPrivate,mem_filter] at good
      exact good.1⟩

theorem output_ledger (T : NativeMixedPrepared.Family.ProbeBook F) (use : Usable F)
    (t : (LateCertifiedMatrix.native idx F G T use L w h).Tape)
    (out : Output F L)
    (returned : ((LateCertifiedMatrix.native idx F G T use L w h).run t).output=some out) :
    out.ledger=(D idx F L w G h).ledger := by
  let C := D idx F L w G h
  let R := codedReady F L w G T h.pu h.au h.rows h.seen use
  let pages := LatePrivateColumnBudget.pages F idx
  let mark := RetainedLogSolver.mark pages h.filled t.1
  have pos : 0<L.retained.length := by rw [h.filled]; positivity
  have reply {X : Type} (a : Option X) :
      (PhysicalCompletedSolve.reply (N:=u*v) a).output=a := by cases a <;> rfl
  change (PhysicalCompletedSolve.reply (N:=u*v)
    (RetainedLogSolver.returned C.compact R C.pattern pos mark t.2)).output=some out at returned
  rw [reply] at returned
  unfold RetainedLogSolver.returned at returned
  split at returned
  · cases returned
  · have same := Option.some.inj returned
    exact (congrArg MainPrivateObservedLedger.ObservedOutput.ledger same).symm

theorem output_check (out : Output F L)
    (ledger : out.ledger=(D idx F L w G h).ledger) :
    (D idx F L w G h).ledger.check out.rows=true ∧
      out.rows⊆(D idx F L w G h).ledger.retained := by
  have ok : (D idx F L w G h).ledger.check out.rows=true :=
    ledger ▸ (check_sound _ _ _ _ out.checked).1
  refine ⟨ok,?_⟩
  simp only [PublicDependencyLedger.Ledger.check,decide_eq_true_eq] at ok
  exact ok.1

end LiteralSelectedSlots
set_option linter.hashCommand false in
#print axioms LiteralSelectedSlots.slots
set_option linter.hashCommand false in
#print axioms LiteralSelectedSlots.output_ledger
