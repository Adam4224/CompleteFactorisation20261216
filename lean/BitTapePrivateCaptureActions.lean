module

public import BitTapePrivateBootPolicy
public import BitTapePrivateCaptureSlot

@[expose] public section

/-! One reached transaction, before emitting its book entries.
The screen meter accounts only for the actual reply. -/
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
variable {k N : ℕ} [NeZero N] (l : Load k N) (x : l.D.Probes) (u : List Bool)

structure Actions (config : T) (G P : Draw.Block Pair.Port) (d B S : ℕ) (I : Reduced N) : Prop where
  idle : ∀ (h b : ℕ) (c : Counts), h+b≤ raw k N → joinedInvariant (Boot.cap l) c →
    c.rows≤(Boot.cap l).rows → ((Boot.cap l).rows≤c.rows ∨ h=0) →
    let old := model N (Boot.ctx l x u) (.ofAccepted I) (Boot.cap l) h b c
    let y := if (Boot.cap l).rows≤c.rows then depletedRows old else exhausted old
    width y≤ S ∧ (logic config G P).Exec (state old true) (state y true) [] B
  guard : ∀ (h b : ℕ) (c : Counts) (w t : List Bool) (J : Reduced N) (a : ℕ),
    h+1+b≤ raw k N → joinedInvariant (Boot.cap l) c → c.rows<(Boot.cap l).rows →
    BitXUncut.margin N≤ t.length → sampler l w=(some J,t) → Endpoint.result I J=.factor a →
    let old := model N (Boot.ctx l x u) (.ofAccepted I) (Boot.cap l) (h+1) b c
    let y := discovered old a
    0<a ∧ width y≤ S ∧ ∃ v, w=v++t ∧ (logic config G P).Exec (state old true) (state y true) v B
  accepted : ∀ (h b : ℕ) (c : Counts) (w s t : List Bool) (J : Reduced N) (row : PrivateChronological.Row N)
    (reply : SlotReply N Records), h+1+b≤ raw k N → joinedInvariant (Boot.cap l) c →
    c.rows<(Boot.cap l).rows → BitXUncut.margin N≤ t.length → sampler l w=(some J,s) →
    Endpoint.result I J=.accepted row → Boot.screen l b c row.endpoint.a s=some (reply,t) →
    let old := model N (Boot.ctx l x u) (.ofAccepted I) (Boot.cap l) (h+1) b c
    let y := verified old row reply
    reply≠.halted .rows ∧ width y≤ S ∧ ∃ v, w=v++t ∧ (logic config G P).Exec
      (state old true) (state y true) v (B+(meter l x d b c row.endpoint.a s).work)

end BitTape.Private.Capture.Slot
