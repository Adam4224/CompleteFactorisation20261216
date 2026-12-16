module

public import RetainedFixedPivotIndex

@[expose] public section

/-! Astra 6.2. Index the actual distinct returned pivot rows at the same threshold used by their signed high rational certificate. -/
noncomputable section
namespace LateMatrixPivots
open Finset KalaiAdaptiveTranscript PrivateWordProduct MainInternalRequestLoop
open FifthSignedSourceWord RetainedMatrixCompact PrintedPublicMatrixLayout
open PhysicalPivotPool RetainedPivotQueue NativeMixedLedger NativeFixedLedger
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 17000

variable {N n k : ℕ} [NeZero N] {Obs Result : Type*}
variable (L : Log Obs Records Result n)
variable (F : Family N k) (value : Fin n→ZMod N)
variable {ws : List ((ℕ×ℕ)×(Fin k×Word))}
open RetainedFixedPivotIndex (archive)
open RetainedPhysicalPivotIndex (primeKey)

theorem indexed
    (I : Input (N:=N) (F:=FieldSlot k) (B:=RationalKey) (K:=F.K)
      (Atom:=fun _=>AtomKey n) (Probe:=F.Probe) (Aux:=ℕ) L)
    (privateUnique : (L.retained.map Prod.fst).Nodup)
    (pivotUnique : (ws.map (fun t=>t.1.1)).Nodup)
    (bound : I.ledger=Archive.fixed (archive L ws) F value privateUnique pivotUnique)
    (cut : ℕ) (queued : I.pivots=ws.map (fun t=>t.1.1))
    (above : ∀p∈I.pivots,cut<p)
    (reports : ∀ pe f W,(pe,f,W)∈ws → pe.2=1 ∧ ∀q,cut<q →
      (exponentVector ((W.map (correction (slotID (some f)))).flatten) (.prime q):ZMod 2)=if q=pe.1 then 1 else 0) :
    ∃ (high : Finset I.Columns) (pivot : high→I.Rows),
      high.card=I.pivots.length ∧
      (∀ p,∃ j : ℕ,I.rowID (pivot p)=Sum.inr j) ∧
      (∀ p q : high,I.binary (pivot p) q=if p=q then 1 else 0) := by
  let A := archive L ws
  have physical : ∀ pe f W,(pe,f,W)∈ws → ∀ p,
      I.ledger.er (Sum.inr pe.1) (.prime p) =
        exponentVector ((W.map (correction (slotID (some f)))).flatten) (.prime p) := by
    intro pe f W item p
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp item
    have once := (reports pe f W item).1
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
    obtain ⟨r,inside,id⟩:=List.mem_map.mp mem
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
  apply RetainedPhysicalPivotIndex.indexed I I.pivots (queued ▸ pivotUnique) (fun _ h=>h) supported
  intro p hp q hq
  have qm:=above q hq
  rw [queued] at hp
  obtain ⟨⟨pe,f,W⟩,mem,eq⟩:=List.mem_map.mp hp
  change pe.1=p at eq
  change (I.ledger.er (Sum.inr p) (.prime q):ZMod 2)=_
  rw [←eq,physical pe f W mem]
  exact (reports pe f W mem).2 q qm

end LateMatrixPivots
set_option linter.hashCommand false in
#print axioms LateMatrixPivots.indexed
