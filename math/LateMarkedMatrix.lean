module

public import LateMatrixPivots
public import LateMatrixAllowance
public import LatePrivateColumnBudget
public import PhysicalCompletedSolve

@[expose] public section

/-! Astra 6.2. The compact private matrix uses exactly the prime cutoff and
returned pivots of its own late schedule. Its low-column allowance pays for
all remaining rational, ideal, norm, probe and field columns. -/
noncomputable section
namespace LateMarkedMatrix
open NativeMixedLedger NativeFixedLedger NativeMixedPrepared NativePrintedExtras
open PhysicalArchiveHigh PhysicalRationalRoom RetainedMatrixCompact
open Finset KalaiAdaptiveTranscript KalaiCompositeHalving KalaiCompositeRow
open FifthSignedSourceWord MainInternalRequestLoop PrivateWordProduct
open NativePhysicalExponents (sparse entries)
open MainReturnedNormFactors (ValidNorm)
open PrintedPublicMatrixLayout (exponentVector)
open LateAuxiliarySchedule (baseCut)
open MainPrivateEpochProbability (ReplySuccess)
open scoped Classical BigOperators
set_option maxHeartbeats 6200000
set_option maxRecDepth 23000
set_option synthInstance.maxSize 4096

variable {u v raw k : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable {Result : Type*} (L : Log (NormRep u v) Records Result raw)
variable (F : Family (u*v) k) (val : Fin raw→ZMod (u*v))
variable {ws : List ((ℕ×ℕ)×(Fin k×Word))}
variable (pu : (L.retained.map Prod.fst).Nodup) (au : (ws.map (Prod.fst ∘ Prod.fst)).Nodup)
variable (I : Input (N:=u*v) (F:=FieldSlot k) (B:=RationalKey) (K:=F.K)
  (Atom:=fun _=>AtomKey raw) (Probe:=F.Probe) (Aux:=ℕ) L)
local notation "arch" => PhysicalRationalRoom.archive L ws

theorem marked (idx : ℕ)
    (bound : I.ledger=NativeFixedLedger.Archive.fixed arch F val pu au)
    (extra : I.extra=NativePrintedExtras.extra arch F pu au)
    (queue : I.pivots=ws.map (fun t=>t.1.1))
    (routed : ws.map (fun t=>t.1.1)=LateAuxiliaryPivotQueue.demanded idx (u*v) L)
    (badNZ : ∀j,F.bad j≠0)
    (norms : ∀r : (PhysicalRationalRoom.archive L ws).Row,∀w∈(PhysicalRationalRoom.archive L ws).record r,∀a∈w.2,ValidNorm (F.proposal ((PhysicalRationalRoom.archive L ws).origin r)).form a)
    (primes : ∀r : (PhysicalRationalRoom.archive L ws).Row,∀w∈(PhysicalRationalRoom.archive L ws).record r,∀a∈w.2,∀pe∈a.rational,pe.1.Prime)
    (highs : ∀r : (PhysicalRationalRoom.archive L ws).Row,LateMatrixAllowance.high F (baseCut idx (u*v)) ((PhysicalRationalRoom.archive L ws).record r) ((PhysicalRationalRoom.archive L ws).origin r))
    (reports : ∀ pe f W,(pe,f,W)∈ws → pe.2=1 ∧ ∀q,baseCut idx (u*v)<q →
      (exponentVector ((W.map (correction (slotID (some f)))).flatten) (.prime q):ZMod 2)=if q=pe.1 then 1 else 0)
    (ready : I.Ready) (pattern : SparsePrintedIteration.Pattern I.binary)
    (filled : L.retained.length=2^Nat.clog 2 (8*LatePrivateColumnBudget.pages F idx)) :
    (105/128:ℝ)≤PrivateVirtualUniform.prob (fun t : RetainedLogSolver.Coins I (LatePrivateColumnBudget.pages F idx)=>
      ReplySuccess (PhysicalCompletedSolve.reply (N:=u*v) (RetainedLogSolver.run I ready pattern _ filled t))) := by
  have asked := queue.trans routed
  have above (p : ℕ) (h : p∈I.pivots) : baseCut idx (u*v)<p :=
    ((LateAuxiliaryPivotQueue.demand_iff idx (u*v) L p).mp (asked ▸ h)).1
  have key (t) (h : t∈ws) : t.1.1∈I.pivots := by
    rw [queue]
    exact List.mem_map.mpr ⟨t,h,rfl⟩
  obtain ⟨H,pivot,number,pub,unit⟩:=LateMatrixPivots.indexed L F val I pu au bound _ queue above reports
  have sparseHigh (t) (h : t∈ws) (q : ℕ) (hq : baseCut idx (u*v)<q) :
      (sparse (slotID (some t.2.1)) [(t.1,t.2.2)] (.prime q):ZMod 2)=if q=t.1.1 then 1 else 0 := by
    obtain ⟨one,entry⟩:=reports t.1 t.2.1 t.2.2 h
    simpa only [sparse,entries,one,Nat.cast_one,one_mul,Prod.mk.eta,List.map_id',List.append_nil] using entry q hq
  have support:=LateMatrixAllowance.support L F val pu au I bound extra idx asked ready.setup badNZ norms primes highs key sparseHigh
  have room:=PhysicalColumnBudget.actualFor I slotID _ F.bad support H number
  have same : PhysicalColumnBudget.pages I (baseCut idx (u*v)) F.bad=LatePrivateColumnBudget.pages F idx := by
    unfold PhysicalColumnBudget.pages LatePrivateColumnBudget.pages
    rw [bound]
    change _ + ∑ j : FieldSlot k, ((F.proposal j).f.natDegree * baseCut idx (u*v) + 2 + Fintype.card (Fin (F.probeCount j)) + (F.bad j).natAbs.size) = _
    simp only [Fintype.card_fin]
  rw [same] at room
  have eight : 8*(Fintype.card I.Columns-H.card)≤L.retained.length :=
    (Nat.mul_le_mul_left _ room).trans (filled ▸ Nat.le_pow_clog (by decide : 1<2) _)
  simp only [PhysicalCompletedSolve.reply_ok]
  exact RetainedLogSolver.success_fraction I ready pattern _ filled H pivot pub unit eight

end LateMarkedMatrix
set_option linter.hashCommand false in
#print axioms LateMarkedMatrix.marked
