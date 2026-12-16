module

public import BitTapePrivateCaptureActions
public import BitTapePrivateCaptureSlotEmit
public import BitTapePrivateCaptureSemantic
public import BitTapePrivateCaptureGeometry

@[expose] public section

/-! Combine the controller with its log writers. The last screen still
emits an observation. An endpoint divisor precedes observation and
therefore exits with the existing books. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open TreeIO (state width)
open MainPrivateScreenScan (Caps Counts)
open KalaiClassLaw (Reduced)
open PrivateCanonicalProduct (PairCode)
open PrivateWordProduct (Records)
open MainPrivateStoppedDriver (SlotReply)
open BitYPrivate (joinedInvariant captureSlotCharge captureSlotValue)
open BitPrivateInitializedSlot (raw)
open BitTape.Probe.Cache (Load)
open BitTape.Private.Capture.Boot (sampler meter)
open BitYBackend (Rate Cost)
set_option maxHeartbeats 1450000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 140000
set_option autoImplicit false
variable {k N h b W V S d B : ℕ} {ctx cfg : T} {G P : Draw.Block Pair.Port} {I : Reduced N}
  {cap : Caps} {c : Counts} {L : Books} {row : PrivateChronological.Row N}

open MainPrivateStoppedDriver (Halt)

def ordinary (W B S : ℕ) := augmentCost W + B + emitCost S + 8

theorem ordinary_rate {X : ℕ→Type} {w v s : Cost X} (hw : Rate 0 w) (hv : Rate 0 v) (hs : Rate 0 s) :
    Rate 0 (fun N x=>ordinary (w N x) (v N x) (s N x)) :=
  (((augment_rate hw).add hv).add (emit_rate hs)).add (Rate.c 8)

theorem resume_emit {key : PairCode} {next : Counts} {keep : Option Records} (L : Books)
    (fit : width (verified (model N ctx key cap (h+1) b c) row (nextReply next keep)) ≤ S) :
    emitRun.Exec (before ctx key (verified (model N ctx key cap (h+1) b c) row (nextReply next keep)) L)
      (live N ctx key cap h (b+1) next (L.add (bump b row keep))) [] (emitCost S) := by
  cases keep <;> exact emit_advanced L fit

theorem halt_emit {key : PairCode} (L : Books) {why : Halt N} (denied : why≠.rows)
    (fit : width (verified (model N ctx key cap h b c) row (.halted why)) ≤ S) :
    emitRun.Exec (before ctx key (verified (model N ctx key cap h b c) row (.halted why)) L)
      (terminal ctx key L (PrivateChronologicalLinear.prepend b (fun _=>none) row (.returned [] [] why [])))
      [] (emitCost S) := by
  cases why with
  | rows => exact (denied rfl).elim
  | exhaustion | invalidNorm => exact emit_interrupted (row:=row) (ctx:=ctx) (cap:=cap) (I:=key) (h:=h) (b:=b) (c:=c) L fit
  | factor d =>
    have pos : 0<d.val := Nat.lt_trans Nat.zero_lt_one d.property.1
    exact emit_reported (row:=row) (ctx:=ctx) (cap:=cap) (I:=key) (h:=h) (b:=b) (c:=c) L fit pos

theorem assemble {out : Store Port Cell} {v : List Bool} {cost : ℕ} {y : T}
    (geo : Geometry k N ctx cap W)
    (fuel : h+b≤ raw k N) (ok : joinedInvariant cap c) (rows : c.rows≤ cap.rows)
    (run : (logic cfg G P).Exec (state (model N ctx (.ofAccepted I) cap h b c) true) (state y true) v (B+cost))
    (write : emitRun.Exec (before ctx (.ofAccepted I) y L) out [] (emitCost S)) :
    (block cfg G P).Exec (live N ctx (.ofAccepted I) cap h b c L) out v (ordinary W B S+cost) := by
  have size := geo.model I h b c fuel ok rows
  rw [TreeIO.pair_width] at size
  have p := augment_paid (x:=packet N (.ofAccepted I) cap h b c) geo.context (by omega)
  exact (whole run write).mono (by unfold ordinary;omega)

end BitTape.Private.Capture.Slot
#print axioms BitTape.Private.Capture.Slot.assemble
