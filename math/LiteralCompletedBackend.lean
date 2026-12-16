module

public import LiteralSelectedSlots
public import LiteralArchiveSquare
public import PrivateChronologicalPlan
import all KalaiCompositeRow

@[expose] public section

/-! Astra 6.2. Reconstruct on the exact dense vector returned by the sparse
tape, then compare to the chronological private scalar fold. The runtime
sees numeric rows, vector bits, and checked arithmetic outcomes. -/
namespace LiteralCompletedBackend
open LiteralSelectedRows LiteralSelectedSlots
open LiteralArchiveSelection LiteralArchiveProducts
open LiteralPublicFactorJoin PublicCanonicalFactor
open NativeMixedLedger NativeFixedLedger NativeObservedArchive
open NativeSparseReady PhysicalPublicContinuation PhysicalNativeGate MainPrivatePostQuota
open MainPrivateEpochProbability MainPrivateObservedLedger KalaiAdaptiveTranscript
open KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open PrivateChronologicalPlan PrivateChronologicalScalars
open MainInternalChildLoop Finset
open scoped Classical BigOperators
open private check_sound from KalaiCompositeRow
open KalaiCompositeRow (selected_units)
open KalaiAdaptiveTranscript (hasSource)
set_option maxHeartbeats 12000000
set_option maxRecDepth 27000
set_option synthInstance.maxSize 8192

variable {N raw k : ℕ} [NeZero N]
variable (A₀ : Archive raw k) (F₀ : Family N k)

def continuePayload (initial : ℕ) (privateRows : List (ℕ×PrivateChronological.Row N))
    (payload : List (ℕ×ZMod 2)) : Option (LiteralPublicFactorJoin.Factor N) :=
  let rs := pickRows A₀ payload
  finish none (fun _=>scalarFold initial (absolute A₀ rs) privateRows)
    (fun _=>LiteralArchiveSquare.runRows A₀ F₀ rs)

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (idx : ℕ) (F : Family (u*v) k) (L : Hist u v raw) (w : PivotRows k)
variable (G : NativeMixedPrepared.Family.Guards F)
variable (T : NativeMixedPrepared.Family.ProbeBook F) (use : Usable F)
variable (h : LateCertifiedMatrix.Valid idx F L w)

abbrev Plan {ends : Fin raw→Classes u v} := CheckedPlan
  (FieldIndex:=FieldSlot k) (Row:=RowKey raw) (B:=FifthSignedSourceWord.RationalKey)
  (K:=F.K) (Atom:=fun _=>AtomKey raw) (Probe:=F.Probe) ends

theorem onPayload (out : Output F L)
    (ledger : out.ledger=(D idx F L w G h).ledger) :
    ∃ z,LiteralArchiveSquare.runRows (LiteralSelectedRows.A L w) F (pickRows (LiteralSelectedRows.A L w)
      (LatePublicSparseErasure.selectedPayload (D idx F L w G h) out))=.row z ∧
      sameSign z (out.ledger.candidate out.rows) := by
  obtain ⟨ok,covered⟩ := output_check idx F L w G h out ledger
  rw [payload_matches idx F L w G h]
  have selected := selected_eq idx F L w G h out covered
  have ledger' : out.ledger= fixed (LiteralSelectedRows.A L w) F (observedValue L) h.pu h.au := ledger
  have plan := LiteralArchiveSquare.native (LiteralSelectedRows.A L w) F (observedValue L) h.pu h.au G h.rows
    (keep idx F L w h out)
  rw [selected,←ledger'] at plan
  exact plan (ledger.symm ▸ ok) out.setup out.usable

theorem plan_slots {ends : Fin raw→Classes u v} (P : Plan F (ends:=ends)) (out : Output F L)
    (ledger : out.ledger=(D idx F L w G h).ledger)
    (sharedRows : P.rows=out.rows) (priv : P.privateRows=privateRows L)
    (source : ∀ i : Selected P, Sum.inl (P.source i)=i.val) :
    let ids := absolute (LiteralSelectedRows.A L w) (pickRows (LiteralSelectedRows.A L w) (LatePublicSparseErasure.selectedPayload (D idx F L w G h) out))
    ids.Pairwise (·<·) ∧ ∀ a, a∈ids ↔ ∃ i : Selected P, absoluteSlot P i=a := by
  intro ids
  refine ⟨ordered_from_payload idx F L w G h out,?_⟩
  intro a
  have covered := (output_check idx F L w G h out ledger).2
  rw [show ids=absolute (LiteralSelectedRows.A L w) (pickRows (LiteralSelectedRows.A L w) (LatePublicSparseErasure.selectedPayload (D idx F L w G h) out)) from rfl,
    slots idx F L w G h out covered]
  constructor
  · rintro ⟨i,hi⟩
    have hi' : i.val∈selectedPrivate P.rows P.privateRows := by simpa only [PrivateChronologicalPlan.Selected,sharedRows,priv] using i.property
    let j : Selected P := ⟨i.val,hi'⟩
    have same : taggedSource L out.rows i=P.source j :=
      Sum.inl.inj ((hasSource L out.rows i).choose_spec.2.trans (source j).symm)
    exact ⟨j,(congrArg Fin.val same.symm).trans hi⟩
  · rintro ⟨i,hi⟩
    have hi' : i.val∈selectedPrivate out.rows (privateRows L) := by simpa only [PrivateChronologicalPlan.Selected,sharedRows,priv] using i.property
    let j : selectedPrivate out.rows (privateRows L) := ⟨i.val,hi'⟩
    have same : taggedSource L out.rows j=P.source i :=
      Sum.inl.inj ((hasSource L out.rows j).choose_spec.2.trans (source i).symm)
    exact ⟨j,(congrArg Fin.val same).trans hi⟩

theorem publicUnit {ends : Fin raw→Classes u v} (P : Plan F (ends:=ends)) :
    IsUnit P.publicRoot := by
  have cert := (P.ledger.certified P.rows (check_sound _ _ _ _ P.checked).1 P.setup P.usable).2.1
  have unit : IsUnit (P.publicRoot^2) := by
    change IsUnit ((P.ledger.candidate P.rows)^2)
    rw [cert]
    exact Units.isUnit _
  rw [pow_two] at unit
  exact isUnit_of_mul_isUnit_left unit

theorem selected_compare {ends : Fin raw→Classes u v} (P : Plan F (ends:=ends))
    (out : Output F L) (ledger : out.ledger=(D idx F L w G h).ledger)
    (ledgerP : P.ledger=out.ledger) (selectedP : P.rows=out.rows)
    (odd : Odd (u*v)) (initial : ℕ) (privateRows : List (ℕ×PrivateChronological.Row (u*v)))
    (x z : ZMod (u*v)) (sq : x^2=P.publicRoot^2) (sign : sameSign z x)
    (privateRoot : scalarFold initial (absolute (LiteralSelectedRows.A L w) (pickRows (LiteralSelectedRows.A L w)
      (LatePublicSparseErasure.selectedPayload (D idx F L w G h) out))) privateRows=some z) :
    continuePayload (LiteralSelectedRows.A L w) F initial privateRows
      (LatePublicSparseErasure.selectedPayload (D idx F L w G h) out) =
      PublicCanonicalFactor.compare x P.publicRoot := by
  obtain ⟨y,root,signY⟩ := onPayload idx F L w G h out ledger
  have signY' : sameSign y P.publicRoot := by
    change sameSign y (P.ledger.candidate P.rows)
    rw [ledgerP,selectedP]
    exact signY
  have unit : IsUnit x := by
    have powUnit : IsUnit (x^2) := sq.symm ▸ (publicUnit F P).pow 2
    rw [pow_two] at powUnit
    exact isUnit_of_mul_isUnit_left powUnit
  unfold continuePayload
  dsimp only
  apply literal_branch odd unit sq _ _ sign signY'
  · exact privateRoot
  · exact root

end LiteralCompletedBackend
set_option linter.hashCommand false in
#print axioms LiteralCompletedBackend.selected_compare
