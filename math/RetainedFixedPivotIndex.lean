module

public import RetainedPhysicalPivotIndex
public import NativeFixedLedger

@[expose] public section

/-! Astra 6.2. The ledger reindexing from the actual physical records
discharges the high-column occurrence and signed exponent bindings. -/
noncomputable section
namespace RetainedFixedPivotIndex
open Finset KalaiAdaptiveTranscript PrivateWordProduct MainInternalRequestLoop
open FifthSignedSourceWord RetainedMatrixCompact PrintedPublicMatrixLayout
open PhysicalPivotPool RetainedPivotQueue NativeMixedLedger NativeFixedLedger
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 17000

variable {N n k : ℕ} [NeZero N] {Obs Result : Type*}
variable (L : Log Obs Records Result n)
variable (field : Fin k→FieldData) (fields : List (Fin k)) (book : Book field N L)
variable (F : Family N k) (value : Fin n→ZMod N)
variable (lead : ∀ f∈fields,(field f).form (Fin.last (field f).degree)∣(field f).bad)
variable {ws : List ((ℕ×ℕ)×(Fin k×Word))}
variable (returned : execute field N fields L book=.row ws)

abbrev archive (L : Log Obs Records Result n) (ws : List ((ℕ×ℕ)×(Fin k×Word))) : Archive n k :=
  ⟨L.retained,ws⟩

include lead returned in
theorem actual
    (I : Input (N:=N) (F:=FieldSlot k) (B:=RationalKey) (K:=F.K)
      (Atom:=fun _=>AtomKey n) (Probe:=F.Probe) (Aux:=ℕ) L)
    (privateUnique : (L.retained.map Prod.fst).Nodup)
    (pivotUnique : (ws.map (fun t=>t.1.1)).Nodup)
    (bound : I.ledger=Archive.fixed (archive L ws) F value privateUnique pivotUnique)
    (queued : I.pivots=demanded N L) :
    ∃ (high : Finset I.Columns) (pivot : high→I.Rows),
      high.card=(demanded N L).length ∧
      (∀ p,∃ j : ℕ,I.rowID (pivot p)=Sum.inr j) ∧
      (∀ p q : high,I.binary (pivot p) q=if p=q then 1 else 0) := by
  let A := archive L ws
  have physical : ∀ pe f W,(pe,f,W)∈ws → ∀ p,
      I.ledger.er (Sum.inr pe.1) (.prime p) =
        exponentVector ((W.map (correction (slotID (some f)))).flatten) (.prime p) := by
    intro pe f W item p
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp item
    have once := (actualSource field fields L book returned item).1
    have got : A.pivotRows.get i=(pe,f,W) := eq
    have count : (A.pivotRows.get i).1.2=1 := by rw [got]; exact once
    have h := Archive.pivot_exponent A F value privateUnique pivotUnique i count (.prime p)
    rw [got] at h
    rw [bound]
    exact h
  have supported : ∀ p∈I.pivots,∀ key,
      I.ledger.er (Sum.inr p) key≠0 → key∈I.ledger.base := by
    intro p mem key h
    rw [queued] at mem
    obtain ⟨r,⟨inside,id⟩,_⟩ := PhysicalPivotRows.one_for_each field fields L book returned p mem
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp inside
    have choice : Archive.rowEmbed A privateUnique pivotUnique (.inr i)=Sum.inr p := by
      change Sum.inr (A.pivotRows.get i).1.1=Sum.inr p
      exact congrArg Sum.inr ((congrArg (fun a => a.1.1) eq).trans id)
    rw [bound,←choice] at h
    have z : A.sparse (.inr i) key≠0 := by
      change (NativeFixedLedger.reindex (A.ledger F value) (Archive.rowEmbed A privateUnique pivotUnique)
        (Archive.atomEmbed A (Archive.rowEmbed A privateUnique pivotUnique))).er (Archive.rowEmbed A privateUnique pivotUnique (.inr i)) key≠0 at h
      rwa [NativeFixedLedger.er_on] at h
    rw [bound]
    exact A.rational_covers (.inr i) (Finsupp.mem_support_iff.mpr z)
  obtain ⟨high,pivot,cards,outside,exact⟩ := RetainedPhysicalPivotIndex.actual I field fields book
    (fun i=>slotID (some i)) lead returned (by rw [queued]; intro p hp; exact hp) supported physical
  exact ⟨high,pivot,cards,outside,exact⟩

end RetainedFixedPivotIndex
#print axioms RetainedFixedPivotIndex.actual
