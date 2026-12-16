module

public import BitTapePrivateCaptureAccepted
public import BitTapePrivateCaptureSlotFront

@[expose] public section

/-! All branches of the reached private slot use the same block and
share one deterministic price and one packet-width envelope. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open BitYCost (Call)
open BitTape.Probe.Cache (Load)
open KalaiClassLaw (Reduced)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 130000

theorem actions {k N W V C d : ℕ} [NeZero N]
    {cfg : T} {G P : Draw.Block Pair.Port}
    (l : Load k N) (x : l.D.Probes) (u : List Bool) (I : Reduced N)
    (big : 4≤N) (odd : Odd N) (installed : BitYSlotControl.Installed)
    (geom : Geometry k N (Boot.ctx l x u) (Boot.cap l) W)
    (params : Call cfg (Boot.ctx l x u) (Config.value l) C)
    (qsize : l.D.z.val.1.1.size≤C) (rsize : l.D.z.val.1.2.size≤C)
    (pay : ScreenReport.PrivateSpec G d)
    (serve : Entry.Served P (Boot.ctx l x u) N V (BitYSparse.privateTrial l.D l.rh l.grh l.table)) :
    Actions l x u cfg G P d (base cfg k N W V C) (span k N W V) I := by
  have key : bootBand (Boot.ctx l x u)=num k := rfl
  refine ⟨?_,?_,accepted_logic l x u I big odd installed geom params qsize rsize pay serve⟩
  · exact idle_logic l x u I geom key
  · exact guard_logic l x u I geom key odd installed

end BitTape.Private.Capture.Slot
#print axioms BitTape.Private.Capture.Slot.actions
