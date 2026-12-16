module

public import PhysicalArchiveBudget
public import PhysicalColumnAllowance
public import RetainedLogSolver
public import RetainedFixedPivotIndex
public import PhysicalRetainedPost

@[expose] public section

/-! Astra 6.2. Given the actual stopped log and returned pivot list,
the printed solve has its constant success rate with no rank or
column-room premise. The public field metadata set the quota before
the private row log was sampled. -/
noncomputable section
namespace PhysicalCompletedSolve
open Finset KalaiAdaptiveTranscript KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open MainPrivatePostQuota MainPrivateEpochProbability MainPrivateObservedLedger
open NativeMixedLedger NativeFixedLedger NativeMixedPrepared NativePrintedExtras
open PhysicalArchiveHigh PhysicalRationalRoom PhysicalPivotPool RetainedMatrixCompact
open FifthSignedSourceWord PrivateWordProduct PhysicalColumnAllowance
open RetainedPivotQueue
open scoped Classical BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 4096

def reply {N : ℕ} {C : Type*} : Option C→Reply N C
  | none => .failure
  | some c => .certificate c

theorem reply_ok {N : ℕ} {C : Type*} (x : Option C) : ReplySuccess (reply (N:=N) x) ↔ x≠none := by
  cases x <;> simp [reply,ReplySuccess,Reply.divisor,Reply.output]

variable {u v raw k : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable {Result : Type*} (L : Log (NormRep u v) Records Result raw)
variable (F : Family (u*v) k) (val : Fin raw→ZMod (u*v))
variable {ws : List ((ℕ×ℕ)×(Fin k×MainInternalRequestLoop.Word))}
variable (pu : (L.retained.map Prod.fst).Nodup) (au : (ws.map (Prod.fst ∘ Prod.fst)).Nodup)
variable (I : Input (N:=u*v) (F:=FieldSlot k) (B:=RationalKey) (K:=F.K)
  (Atom:=fun _=>AtomKey raw) (Probe:=F.Probe) (Aux:=ℕ) L)
local notation "arch" => PhysicalRationalRoom.archive L ws

theorem marked
    (bound : I.ledger=NativeFixedLedger.Archive.fixed arch F val pu au)
    (ext : I.extra=NativePrintedExtras.extra arch F pu au)
    (queue : I.pivots=demanded (u*v) L)
    (G : NativeMixedPrepared.Family.Guards F) (T : NativeMixedPrepared.Family.ProbeBook F)
    (rows : ∀r : (PhysicalRationalRoom.archive L ws).Row,NativeMixedPrepared.Archive.RowData arch F r
      ((PhysicalRationalRoom.archive L ws).target val r))
    (badNZ : ∀j,F.bad j≠0) (fields : List (Fin k)) (bits : Book (data F) (u*v) L)
    (returned : execute (data F) (u*v) fields L bits=.row ws)
    (lead : ∀j∈fields,(data F j).form (Fin.last (data F j).degree)∣(data F j).bad)
    (privateRat : ∀r∈L.retained,∀w∈r.2,PrivatePhysicalColumns.coveredRational (u*v) w.2)
    (privateHigh : ∀r∈L.retained,high F r.2 none)
    (ready : I.Ready) (P : SparsePrintedIteration.Pattern I.binary)
    (quota : L.retained.length=2^Nat.clog 2 (8*pages F)) :
    (105/128:ℝ)≤PrivateVirtualUniform.prob (fun t : RetainedLogSolver.Coins I (pages F)=>
      ReplySuccess (reply (N:=u*v) (RetainedLogSolver.run I ready P (pages F) quota t))) := by
  obtain ⟨h,piv,num,«public»,identity⟩ := RetainedFixedPivotIndex.actual L (data F) fields bits F val lead
    returned I pu au bound queue
  have support := PhysicalArchiveBudget.original L F val pu au I bound ext G T rows badNZ fields bits
    returned lead privateRat privateHigh
  have room:=PhysicalColumnBudget.actual I slotID (2^FifthWindowCase.baseBits (u*v)) F.bad support h num
  have same : PhysicalColumnBudget.pages I (2^FifthWindowCase.baseBits (u*v)) F.bad=pages F := by
    unfold PhysicalColumnBudget.pages pages
    rw [bound]
    change _ + ∑ j : FieldSlot k, ((F.proposal j).f.natDegree * base (u*v) + 2 + Fintype.card (Fin (F.probeCount j)) + (F.bad j).natAbs.size) = _
    simp only [Fintype.card_fin]
    rfl
  rw [same] at room
  have enough : 8*(Fintype.card I.Columns-h.card)≤L.retained.length :=
    (Nat.mul_le_mul_left _ room).trans (quota ▸ Nat.le_pow_clog (by decide : 1<2) _)
  simp only [reply_ok]
  exact RetainedLogSolver.success_fraction I ready P (pages F) quota h piv «public» (by
    intro p q
    by_cases eq : p=q
    · simpa only [if_pos eq] using identity p q
    · simpa only [if_neg eq] using identity p q) enough
end PhysicalCompletedSolve
